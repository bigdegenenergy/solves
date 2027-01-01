import OMAReductions.R_tcs500_6547_collision_resistant_hashing_from_one_way_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_tcs500_6547_collision_resistant_hashing_from_one_way_R1_H3

open OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way

-- ============================================================
-- LAYER 0: Basic budget, runFor, and TypedMachine lemmas
-- ============================================================

lemma budget_mono {c d n1 n2 : Nat} (h : n1 ≤ n2) :
    budget c d n1 ≤ budget c d n2 :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d)

lemma budget_add_le (c1 d1 c2 d2 n : Nat) :
    budget c1 d1 n + budget c2 d2 n ≤ budget (c1 + c2) (max d1 d2) n := by
  unfold budget
  have h1 : (n + 1) ^ d1 ≤ (n + 1) ^ max d1 d2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d1 d2)
  have h2 : (n + 1) ^ d2 ≤ (n + 1) ^ max d1 d2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d1 d2)
  calc c1 * (n + 1) ^ d1 + c2 * (n + 1) ^ d2
      ≤ c1 * (n + 1) ^ max d1 d2 + c2 * (n + 1) ^ max d1 d2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c1 + c2) * (n + 1) ^ max d1 d2 := (Nat.add_mul _ _ _).symm

lemma budget_mul_le (c1 d1 c2 d2 n : Nat) :
    budget c1 d1 n * budget c2 d2 n ≤ budget (c1 * c2) (d1 + d2) n := by
  unfold budget
  rw [pow_add]
  have : c1 * (n + 1) ^ d1 * (c2 * (n + 1) ^ d2) = c1 * c2 * ((n + 1) ^ d1 * (n + 1) ^ d2) := by
    ring
  rw [this]

lemma budget_comp_le (c1 d1 c2 d2 n : Nat) :
    budget c1 d1 (budget c2 d2 n) ≤ budget (c1 * (c2 + 1) ^ d1) (d1 * d2) n := by
  unfold budget
  have h1 : c2 * (n + 1) ^ d2 + 1 ≤ (c2 + 1) * (n + 1) ^ d2 := by
    have hp : 1 ≤ (n + 1) ^ d2 := Nat.one_le_pow d2 (n + 1) (Nat.succ_pos n)
    nlinarith
  have h2 : (c2 * (n + 1) ^ d2 + 1) ^ d1 ≤ ((c2 + 1) * (n + 1) ^ d2) ^ d1 :=
    Nat.pow_le_pow_left h1 d1
  rw [mul_pow, ← pow_mul, Nat.mul_comm d2 d1] at h2
  calc c1 * (c2 * (n + 1) ^ d2 + 1) ^ d1
      ≤ c1 * ((c2 + 1) ^ d1 * (n + 1) ^ (d1 * d2)) := Nat.mul_le_mul_left _ h2
    _ = c1 * (c2 + 1) ^ d1 * (n + 1) ^ (d1 * d2) := by ring

lemma runFor_mono {m : Machine} {k k' : Nat} {s : Snapshot m} {y : Bits}
    (h : runFor m k s = some y) (hle : k ≤ k') :
    runFor m k' s = some y := by
  induction k generalizing k' s with
  | zero => simp [runFor] at h
  | succ k ih =>
    cases k' with
    | zero => omega
    | succ k' =>
      simp only [runFor] at h ⊢
      cases hstep : m.step s.control (fun i => s.tape i (s.position i)) with
      | none =>
        rw [hstep] at h
        exact h
      | some res =>
        rw [hstep] at h
        exact ih h (Nat.le_of_succ_le_succ hle)

lemma runFor_length_le {m : Machine} {k : Nat} {s : Snapshot m} {y : Bits}
    (h : runFor m k s = some y) :
    y.length ≤ s.emitted.length + k := by
  induction k generalizing s with
  | zero => simp [runFor] at h
  | succ k ih =>
    simp only [runFor] at h
    cases hstep : m.step s.control (fun i => s.tape i (s.position i)) with
    | none =>
      rw [hstep] at h
      cases h
      omega
    | some res =>
      rw [hstep] at h
      rcases res with ⟨q, w, d, bit⟩
      have h' := ih h
      simp only [List.length_append] at h'
      have hbit : bit.toList.length ≤ 1 := by cases bit <;> simp
      omega

-- Typed Machine (arbitrary finite State type)
structure TypedMachine (State : Type) (t b : Nat) where
  init : State
  step : State → (Fin (t + 1) → Fin (b + 3)) →
    Option (State × (Fin (t + 1) → Fin (b + 3)) × (Fin (t + 1) → Fin 3) × Option Bool)

structure TSnap (State : Type) (t b : Nat) where
  control : State
  position : Fin (t + 1) → Int
  tape : Fin (t + 1) → Int → Fin (b + 3)
  emitted : Bits

def tStart {State : Type} {t b : Nat} (tm : TypedMachine State t b) (x : Bits) :
    TSnap State t b where
  control := tm.init
  position := fun _ => 0
  tape := fun i j =>
    if i.val = 0 ∧ 0 ≤ j then
      match x[j.toNat]? with
      | some true => 2
      | some false => 1
      | none => 0
    else 0
  emitted := []

inductive TReaches {State : Type} {t b : Nat} (tm : TypedMachine State t b) :
    Nat → TSnap State t b → TSnap State t b → Prop where
  | refl (s : TSnap State t b) : TReaches tm 0 s s
  | step {k : Nat} {s s' : TSnap State t b}
      {q : State} {write : Fin (t + 1) → Fin (b + 3)}
      {dir : Fin (t + 1) → Fin 3} {bit : Option Bool} :
      tm.step s.control (fun i => s.tape i (s.position i)) = some (q, write, dir, bit) →
      TReaches tm k
        { control := q
          position := fun i => s.position i + ((dir i).val : Int) - 1
          tape := fun i j => if s.position i = j then write i else s.tape i j
          emitted := s.emitted ++ bit.toList } s' →
      TReaches tm (k + 1) s s'

lemma TReaches.trans {State : Type} {t b : Nat} {tm : TypedMachine State t b}
    {k1 k2 : Nat} {s1 s2 s3 : TSnap State t b}
    (h1 : TReaches tm k1 s1 s2) (h2 : TReaches tm k2 s2 s3) :
    TReaches tm (k1 + k2) s1 s3 := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact TReaches.step hs (ih h2)

lemma TReaches.single {State : Type} {t b : Nat} {tm : TypedMachine State t b}
    {s : TSnap State t b} {q : State} {write : Fin (t + 1) → Fin (b + 3)}
    {dir : Fin (t + 1) → Fin 3} {bit : Option Bool}
    (hs : tm.step s.control (fun i => s.tape i (s.position i)) = some (q, write, dir, bit)) :
    TReaches tm 1 s
      { control := q
        position := fun i => s.position i + ((dir i).val : Int) - 1
        tape := fun i j => if s.position i = j then write i else s.tape i j
        emitted := s.emitted ++ bit.toList } :=
  TReaches.step hs (TReaches.refl _)

lemma TReaches.congr_end {State : Type} {t b : Nat} {tm : TypedMachine State t b}
    {k : Nat} {s s1 s2 : TSnap State t b} (h : TReaches tm k s s1)
    (hc : s1.control = s2.control) (hp : s1.position = s2.position)
    (ht : s1.tape = s2.tape) (he : s1.emitted = s2.emitted) :
    TReaches tm k s s2 := by
  cases s1; cases s2; simp only at hc hp ht he; subst hc hp ht he; exact h

noncomputable def stateEquiv {State : Type} [Fintype State] [DecidableEq State]
    (init : State) : State ≃ Fin ((Fintype.card State - 1) + 1) :=
  have hpos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨init⟩
  let e0 : State ≃ Fin ((Fintype.card State - 1) + 1) :=
    (Fintype.equivFin State).trans (finCongr (by omega))
  e0.trans (Equiv.swap (e0 init) 0)

lemma stateEquiv_init {State : Type} [Fintype State] [DecidableEq State] (init : State) :
    stateEquiv init init = 0 := by
  simp [stateEquiv]

noncomputable def TypedMachine.toMachine {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) : Machine where
  q := Fintype.card State - 1
  t := t
  b := b
  step := fun q syms =>
    let e := stateEquiv tm.init
    (tm.step (e.symm q) syms).map fun (q', w, d, bit) => (e q', w, d, bit)

noncomputable def liftSnap {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) (s : TSnap State t b) :
    Snapshot tm.toMachine where
  control := stateEquiv tm.init s.control
  position := s.position
  tape := s.tape
  emitted := s.emitted

lemma liftSnap_tStart {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) (x : Bits) :
    liftSnap tm (tStart tm x) = startState tm.toMachine x := by
  dsimp [liftSnap, tStart, startState]
  rw [stateEquiv_init]
  rfl

lemma TypedMachine.runFor_of_reaches {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) {k : Nat} {s s' : TSnap State t b}
    (hr : TReaches tm k s s')
    (hhalt : tm.step s'.control (fun i => s'.tape i (s'.position i)) = none) :
    runFor tm.toMachine (k + 1) (liftSnap tm s) = some s'.emitted := by
  induction hr with
  | refl s =>
    rw [runFor]
    simp [TypedMachine.toMachine, liftSnap, hhalt]
  | step hs _ ih =>
    rw [runFor]
    simp only [TypedMachine.toMachine, liftSnap, Equiv.symm_apply_apply, hs, Option.map_some]
    exact ih hhalt

lemma TypedMachine.feasible_of_reaches {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) (f : Bits → Bits) (c d : Nat)
    (h : ∀ x : Bits, ∃ k ≤ budget c d x.length, ∃ s' : TSnap State t b,
      TReaches tm k (tStart tm x) s' ∧
      tm.step s'.control (fun i => s'.tape i (s'.position i)) = none ∧
      s'.emitted = f x) :
    feasible f := by
  refine ⟨tm.toMachine, c + 1, d, fun x => ?_⟩
  obtain ⟨k, hk, s', hr, hhalt, hout⟩ := h x
  have hrun := tm.runFor_of_reaches hr hhalt
  rw [liftSnap_tStart, hout] at hrun
  have hle : k + 1 ≤ budget (c + 1) d x.length := by
    unfold budget at hk ⊢
    have hp : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    nlinarith
  exact runFor_mono hrun hle

-- ============================================================
-- LAYER 1: StackMachine (K stk, 2 oracle Machines) -> TypedMachine
-- ============================================================

inductive StackOp (K : Nat) where
  | nop
  | push (i : Fin K) (b : Bool)
  | pop (i : Fin K)
  | emit (b : Bool)
  | call (o : Fin 2) (inp out : Fin K)
  deriving DecidableEq

structure StackMachine (Q : Type) (K : Nat) where
  init : Q
  step : Q → (Fin K → Option Bool) → Option (Q × StackOp K)

structure StackState (K : Nat) where
  stk : Fin K → Bits
  emitted : Bits

def initStackState (K : Nat) (hK : 2 ≤ K) (x : Bits) : StackState K where
  stk := fun i => if i.val = 0 then x else []
  emitted := []

def tops {K : Nat} (st : Fin K → Bits) : Fin K → Option Bool :=
  fun i => (st i).head?

def applyStackOp {K : Nat} (f : Fin 2 → Bits → Bits) (op : StackOp K) (s : StackState K) :
    StackState K :=
  match op with
  | .nop => s
  | .push i b => { s with stk := Function.update s.stk i (b :: s.stk i) }
  | .pop i => { s with stk := Function.update s.stk i (s.stk i).tail }
  | .emit b => { s with emitted := s.emitted ++ [b] }
  | .call o inp out =>
      let w := s.stk inp
      let s1 := Function.update s.stk inp []
      { s with stk := Function.update s1 out ((f o w).reverse ++ s1 out) }

def stackOpCost {K : Nat} (costFn : Fin 2 → Nat → Nat) (op : StackOp K) (s : StackState K) : Nat :=
  match op with
  | .nop => 1
  | .push _ _ => 2
  | .pop _ => 1
  | .emit _ => 1
  | .call o inp _ => costFn o (s.stk inp).length

inductive SMReaches {Q : Type} {K : Nat} (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (costFn : Fin 2 → Nat → Nat) :
    Nat → Q → StackState K → Q → StackState K → Prop where
  | refl (q : Q) (s : StackState K) : SMReaches sm f costFn 0 q s q s
  | step {k : Nat} {q q' qEnd : Q} {st stEnd : StackState K} {op : StackOp K} :
      sm.step q (tops st.stk) = some (q', op) →
      SMReaches sm f costFn k q' (applyStackOp f op st) qEnd stEnd →
      SMReaches sm f costFn (stackOpCost costFn op st + k) q st qEnd stEnd

lemma SMReaches.trans {Q : Type} {K : Nat} {sm : StackMachine Q K}
    {f : Fin 2 → Bits → Bits} {costFn : Fin 2 → Nat → Nat}
    {k1 k2 : Nat} {q1 q2 q3 : Q} {s1 s2 s3 : StackState K}
    (h1 : SMReaches sm f costFn k1 q1 s1 q2 s2) (h2 : SMReaches sm f costFn k2 q2 s2 q3 s3) :
    SMReaches sm f costFn (k1 + k2) q1 s1 q3 s3 := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_assoc]
    exact SMReaches.step hs (ih h2)

def numTapes (K : Nat) (oracles : Fin 2 → Machine) : Nat :=
  K + ((oracles 0).t + 1) + ((oracles 1).t + 1)

def totalT (K : Nat) (oracles : Fin 2 → Machine) : Nat :=
  numTapes K oracles - 1

lemma totalT_succ (K : Nat) (oracles : Fin 2 → Machine) :
    totalT K oracles + 1 = numTapes K oracles := by
  unfold totalT numTapes; omega

def totalB (oracles : Fin 2 → Machine) : Nat :=
  2 * (max (oracles 0).b (oracles 1).b + 3) + 1

def stackTape {K : Nat} (oracles : Fin 2 → Machine) (i : Fin K) : Fin (totalT K oracles + 1) :=
  ⟨i.val, by rw [totalT_succ]; unfold numTapes; omega⟩

def oracleOff (K : Nat) (oracles : Fin 2 → Machine) (o : Fin 2) : Nat :=
  if o.val = 0 then K else K + ((oracles 0).t + 1)

def oracleTape (K : Nat) (oracles : Fin 2 → Machine) (o : Fin 2) (j : Fin ((oracles o).t + 1)) : Fin (totalT K oracles + 1) :=
  ⟨oracleOff K oracles o + j.val, by
    have hj := j.isLt
    rw [totalT_succ]; unfold numTapes oracleOff
    fin_cases o <;> simp at hj ⊢ <;> omega⟩

lemma stackTape_ne_oracleTape {K : Nat} (oracles : Fin 2 → Machine) (i : Fin K) (o : Fin 2) (j : Fin ((oracles o).t + 1)) :
    stackTape oracles i ≠ oracleTape K oracles o j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [stackTape, oracleTape, oracleOff] at hv
  fin_cases o <;> simp at hv <;> omega

lemma oracleTape_inj {K : Nat} (oracles : Fin 2 → Machine) {o1 o2 : Fin 2} {j1 : Fin ((oracles o1).t + 1)}
    {j2 : Fin ((oracles o2).t + 1)}
    (h : oracleTape K oracles o1 j1 = oracleTape K oracles o2 j2) :
    o1 = o2 ∧ j1.val = j2.val := by
  have hv := congrArg Fin.val h
  have hj1 := j1.isLt; have hj2 := j2.isLt
  simp only [oracleTape, oracleOff] at hv
  fin_cases o1 <;> fin_cases o2 <;> simp at hv hj1 hj2 ⊢ <;> omega

lemma stackTape_inj {K : Nat} (oracles : Fin 2 → Machine) {i1 i2 : Fin K} (h : stackTape oracles i1 = stackTape oracles i2) :
    i1 = i2 := by
  ext; simpa [stackTape] using congrArg Fin.val h

-- Symbol encoding
def bitSym (oracles : Fin 2 → Machine) (b : Bool) : Fin (totalB oracles + 3) :=
  if b then ⟨2, by unfold totalB; omega⟩ else ⟨1, by unfold totalB; omega⟩

def markSym (oracles : Fin 2 → Machine) : Fin (totalB oracles + 3) :=
  ⟨3, by unfold totalB; omega⟩

def encO (oracles : Fin 2 → Machine) (o : Fin 2) (isOrig : Bool)
    (sym : Fin ((oracles o).b + 3)) : Fin (totalB oracles + 3) :=
  ⟨1 + (if isOrig then (oracles o).b + 3 else 0) + sym.val, by
    unfold totalB
    have hbo : (oracles o).b ≤ max (oracles 0).b (oracles 1).b := by
      fin_cases o
      · exact le_max_left _ _
      · exact le_max_right _ _
    cases isOrig <;> simp <;> omega⟩

def decO (oracles : Fin 2 → Machine) (o : Fin 2) (v : Fin (totalB oracles + 3)) :
    Option (Bool × Fin ((oracles o).b + 3)) :=
  if h0 : v.val = 0 then none
  else
    let u := v.val - 1
    if h1 : u < (oracles o).b + 3 then some (false, ⟨u, h1⟩)
    else
      let u2 := u - ((oracles o).b + 3)
      if h2 : u2 < (oracles o).b + 3 then some (true, ⟨u2, h2⟩)
      else none

lemma decO_zero (oracles : Fin 2 → Machine) (o : Fin 2) : decO oracles o 0 = none := by
  simp [decO]

lemma decO_encO (oracles : Fin 2 → Machine) (o : Fin 2) (isOrig : Bool) (sym : Fin ((oracles o).b + 3)) :
    decO oracles o (encO oracles o isOrig sym) = some (isOrig, sym) := by
  unfold decO encO
  cases isOrig with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have h1 : 1 + sym.val ≠ 0 := by omega
    have h2 : 1 + sym.val - 1 < (oracles o).b + 3 := by omega
    simp only [h1, ↓reduceDIte, h2, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    ext; simp
  | true =>
    simp only [↓reduceIte]
    have h1 : 1 + ((oracles o).b + 3) + sym.val ≠ 0 := by omega
    have h2 : ¬(1 + ((oracles o).b + 3) + sym.val - 1 < (oracles o).b + 3) := by omega
    have h3 : 1 + ((oracles o).b + 3) + sym.val - 1 - ((oracles o).b + 3) < (oracles o).b + 3 := by
      omega
    simp only [h1, ↓reduceDIte, h2, h3, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    ext; simp; omega

lemma encO_ne_zero (oracles : Fin 2 → Machine) (o : Fin 2) (isOrig : Bool) (sym : Fin ((oracles o).b + 3)) :
    encO oracles o isOrig sym ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [encO] at hv

section CompileSM

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {K : Nat} (hK : 2 ≤ K) (oracles : Fin 2 → Machine)

-- State space for compiled machine
inductive SMTag (Q : Type) (K : Nat) (oracles : Fin 2 → Machine) where
  | initStart
  | initWrite (b : Bool)
  | initRead
  | initRet
  | initRev
  | initRevW (b : Bool)
  | sm (q : Q)
  | pushW (q : Q) (i : Fin K) (b : Bool)
  | oLoad0 (o : Fin 2) (q : Q) (inp out : Fin K)
  | oLoadRest (o : Fin 2) (q : Q) (inp out : Fin K)
  | oLoadRet (o : Fin 2) (q : Q) (out : Fin K)
  | oRun (o : Fin 2) (q : Q) (out : Fin K) (sq : Fin ((oracles o).q + 1))
  | oEmitW (o : Fin 2) (q : Q) (out : Fin K) (sq : Fin ((oracles o).q + 1)) (b : Bool)
  | oCleanL (o : Fin 2) (q : Q) (j : Fin ((oracles o).t + 1))
  | oCleanR (o : Fin 2) (q : Q) (j : Fin ((oracles o).t + 1))
  | oCleanRet (o : Fin 2) (q : Q) (j : Fin ((oracles o).t + 1))
  deriving DecidableEq

-- Fintype instance for SMTag via explicit sum equivalence
private abbrev SMTagSum (Q : Type) (K : Nat) (oracles : Fin 2 → Machine) :=
  (Unit ⊕ Bool ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Bool) ⊕
  (Q ⊕ (Q × Fin K × Bool)) ⊕
  ((Fin 2 × Q × Fin K × Fin K) ⊕ (Fin 2 × Q × Fin K × Fin K) ⊕ (Fin 2 × Q × Fin K)) ⊕
  ((Σ o : Fin 2, Q × Fin K × Fin ((oracles o).q + 1)) ⊕
   (Σ o : Fin 2, Q × Fin K × Fin ((oracles o).q + 1) × Bool)) ⊕
  ((Σ o : Fin 2, Q × Fin ((oracles o).t + 1)) ⊕
   (Σ o : Fin 2, Q × Fin ((oracles o).t + 1)) ⊕
   (Σ o : Fin 2, Q × Fin ((oracles o).t + 1)))

def smTagEquiv (Q : Type) (K : Nat) (oracles : Fin 2 → Machine) :
    SMTag Q K oracles ≃ SMTagSum Q K oracles where
  toFun
    | .initStart => .inl (.inl ())
    | .initWrite b => .inl (.inr (.inl b))
    | .initRead => .inl (.inr (.inr (.inl ())))
    | .initRet => .inl (.inr (.inr (.inr (.inl ()))))
    | .initRev => .inl (.inr (.inr (.inr (.inr (.inl ())))))
    | .initRevW b => .inl (.inr (.inr (.inr (.inr (.inr b)))))
    | .sm q => .inr (.inl (.inl q))
    | .pushW q i b => .inr (.inl (.inr (q, i, b)))
    | .oLoad0 o q inp out => .inr (.inr (.inl (.inl (o, q, inp, out))))
    | .oLoadRest o q inp out => .inr (.inr (.inl (.inr (.inl (o, q, inp, out)))))
    | .oLoadRet o q out => .inr (.inr (.inl (.inr (.inr (o, q, out)))))
    | .oRun o q out sq => .inr (.inr (.inr (.inl (.inl ⟨o, q, out, sq⟩))))
    | .oEmitW o q out sq b => .inr (.inr (.inr (.inl (.inr ⟨o, q, out, sq, b⟩))))
    | .oCleanL o q j => .inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩))))
    | .oCleanR o q j => .inr (.inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩)))))
    | .oCleanRet o q j => .inr (.inr (.inr (.inr (.inr (.inr ⟨o, q, j⟩)))))
  invFun
    | .inl (.inl ()) => .initStart
    | .inl (.inr (.inl b)) => .initWrite b
    | .inl (.inr (.inr (.inl ()))) => .initRead
    | .inl (.inr (.inr (.inr (.inl ())))) => .initRet
    | .inl (.inr (.inr (.inr (.inr (.inl ()))))) => .initRev
    | .inl (.inr (.inr (.inr (.inr (.inr b))))) => .initRevW b
    | .inr (.inl (.inl q)) => .sm q
    | .inr (.inl (.inr (q, i, b))) => .pushW q i b
    | .inr (.inr (.inl (.inl (o, q, inp, out)))) => .oLoad0 o q inp out
    | .inr (.inr (.inl (.inr (.inl (o, q, inp, out))))) => .oLoadRest o q inp out
    | .inr (.inr (.inl (.inr (.inr (o, q, out))))) => .oLoadRet o q out
    | .inr (.inr (.inr (.inl (.inl ⟨o, q, out, sq⟩)))) => .oRun o q out sq
    | .inr (.inr (.inr (.inl (.inr ⟨o, q, out, sq, b⟩)))) => .oEmitW o q out sq b
    | .inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩)))) => .oCleanL o q j
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩))))) => .oCleanR o q j
    | .inr (.inr (.inr (.inr (.inr (.inr ⟨o, q, j⟩))))) => .oCleanRet o q j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (((⟨⟩ | b | ⟨⟩ | ⟨⟩ | ⟨⟩ | b)) |
      (q | ⟨q, i, b⟩) |
      (⟨o, q, inp, out⟩ | ⟨o, q, inp, out⟩ | ⟨o, q, out⟩) |
      (⟨o, q, out, sq⟩ | ⟨o, q, out, sq, b⟩) |
      (⟨o, q, j⟩ | ⟨o, q, j⟩ | ⟨o, q, j⟩)) <;> rfl

noncomputable instance instFintypeSMTag : Fintype (SMTag Q K oracles) :=
  Fintype.ofEquiv _ (smTagEquiv Q K oracles).symm

-- Helper to construct write/dir arrays updating one or two positions
def stayDir {n : Nat} : Fin n → Fin 3 := fun _ => 1

lemma int_add_fin3_zero (a : Int) : a + ((0 : Fin 3).val : Int) - 1 = a - 1 := by
  change a + 0 - 1 = a - 1; omega

lemma int_add_fin3_one (a : Int) : a + ((1 : Fin 3).val : Int) - 1 = a := by
  change a + 1 - 1 = a; omega

lemma int_add_fin3_two (a : Int) : a + ((2 : Fin 3).val : Int) - 1 = a + 1 := by
  change a + 2 - 1 = a + 1; omega

lemma ite_self_tape {α β : Type} [DecidableEq α] (f : α → β) (p x : α) :
    (if p = x then f p else f x) = f x := by
  by_cases h : p = x
  · subst h; simp
  · simp [h]

def symToBit {B : Nat} (v : Fin (B + 3)) : Option Bool :=
  if v.val = 1 then some false
  else if v.val = 2 then some true
  else none

def compileSMStep (sm : StackMachine Q K) :
    SMTag Q K oracles →
    (Fin (totalT K oracles + 1) → Fin (totalB oracles + 3)) →
    Option (SMTag Q K oracles ×
            (Fin (totalT K oracles + 1) → Fin (totalB oracles + 3)) ×
            (Fin (totalT K oracles + 1) → Fin 3) ×
            Option Bool)
  | .initStart, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      let t1 := stackTape oracles ⟨1, by omega⟩
      match symToBit (syms t0) with
      | none => some (.sm sm.init, syms, stayDir, none)
      | some b =>
          some (.initWrite b,
            Function.update syms t0 (markSym oracles),
            Function.update (Function.update stayDir t0 2) t1 2,
            none)
  | .initWrite b, syms =>
      let t1 := stackTape oracles ⟨1, by omega⟩
      some (.initRead, Function.update syms t1 (bitSym oracles b), stayDir, none)
  | .initRead, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      let t1 := stackTape oracles ⟨1, by omega⟩
      match symToBit (syms t0) with
      | some b =>
          some (.initWrite b,
            Function.update syms t0 0,
            Function.update (Function.update stayDir t0 2) t1 2,
            none)
      | none =>
          some (.initRet, syms, Function.update stayDir t0 0, none)
  | .initRet, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      if syms t0 = markSym oracles then
        some (.initRev, Function.update syms t0 0, stayDir, none)
      else
        some (.initRet, syms, Function.update stayDir t0 0, none)
  | .initRev, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      let t1 := stackTape oracles ⟨1, by omega⟩
      match symToBit (syms t1) with
      | some b =>
          some (.initRevW b,
            Function.update syms t1 0,
            Function.update (Function.update stayDir t1 0) t0 2,
            none)
      | none =>
          some (.sm sm.init, syms, stayDir, none)
  | .initRevW b, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      some (.initRev, Function.update syms t0 (bitSym oracles b), stayDir, none)
  | .sm q, syms =>
      let tps : Fin K → Option Bool := fun i => symToBit (syms (stackTape oracles i))
      match sm.step q tps with
      | none => none
      | some (q', .nop) => some (.sm q', syms, stayDir, none)
      | some (q', .emit b) => some (.sm q', syms, stayDir, some b)
      | some (q', .pop i) =>
          let ti := stackTape oracles i
          if (syms ti).val = 0 then
            some (.sm q', syms, stayDir, none)
          else
            some (.sm q', Function.update syms ti 0, Function.update stayDir ti 0, none)
      | some (q', .push i b) =>
          let ti := stackTape oracles i
          some (.pushW q' i b, syms, Function.update stayDir ti 2, none)
      | some (q', .call o inp out) =>
          some (.oLoad0 o q' inp out, syms, stayDir, none)
  | .pushW q' i b, syms =>
      let ti := stackTape oracles i
      some (.sm q', Function.update syms ti (bitSym oracles b), stayDir, none)
  | .oLoad0 o q' inp out, syms =>
      let ti := stackTape oracles inp
      let wBase : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
        if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          if idx.val = oracleOff K oracles o then
            match symToBit (syms ti) with
            | none => encO oracles o true 0
            | some b => encO oracles o true (if b then ⟨2, by omega⟩ else ⟨1, by omega⟩)
          else
            encO oracles o true 0
        else syms idx
      match symToBit (syms ti) with
      | none =>
          some (.oRun o q' out 0, wBase, stayDir, none)
      | some _ =>
          let t0o := oracleTape K oracles o 0
          some (.oLoadRest o q' inp out,
            Function.update wBase ti 0,
            Function.update (Function.update stayDir ti 0) t0o 2,
            none)
  | .oLoadRest o q' inp out, syms =>
      let ti := stackTape oracles inp
      let t0o := oracleTape K oracles o 0
      match symToBit (syms ti) with
      | none =>
          some (.oLoadRet o q' out, syms, Function.update stayDir t0o 0, none)
      | some b =>
          let sbit : Fin ((oracles o).b + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
          some (.oLoadRest o q' inp out,
            Function.update (Function.update syms ti 0) t0o (encO oracles o false sbit),
            Function.update (Function.update stayDir ti 0) t0o 2,
            none)
  | .oLoadRet o q' out, syms =>
      let t0o := oracleTape K oracles o 0
      match decO oracles o (syms t0o) with
      | some (true, _) => some (.oRun o q' out 0, syms, stayDir, none)
      | _ => some (.oLoadRet o q' out, syms, Function.update stayDir t0o 0, none)
  | .oRun o q' out sq, syms =>
      let subSyms : Fin ((oracles o).t + 1) → Fin ((oracles o).b + 3) := fun j =>
        match decO oracles o (syms (oracleTape K oracles o j)) with
        | some (_, sym) => sym
        | none => 0
      match (oracles o).step sq subSyms with
      | none =>
          let wMark : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
            if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              if (syms idx).val = 0 then encO oracles o false 0 else syms idx
            else syms idx
          some (.oCleanL o q' 0, wMark, stayDir, none)
      | some (sq', sw, sd, sbit) =>
          let wStep : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
            if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
              let isOrig := match decO oracles o (syms idx) with
                | some (orig, _) => orig
                | none => false
              encO oracles o isOrig (sw j)
            else syms idx
          let dStep : Fin (totalT K oracles + 1) → Fin 3 := fun idx =>
            if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
              sd j
            else 1
          match sbit with
          | none => some (.oRun o q' out sq', wStep, dStep, none)
          | some b =>
              let tout := stackTape oracles out
              some (.oEmitW o q' out sq' b, wStep, Function.update dStep tout 2, none)
  | .oEmitW o q' out sq' b, syms =>
      let tout := stackTape oracles out
      some (.oRun o q' out sq', Function.update syms tout (bitSym oracles b), stayDir, none)
  | .oCleanL o q' j, syms =>
      let tj := oracleTape K oracles o j
      if (syms tj).val ≠ 0 then
        some (.oCleanL o q' j, syms, Function.update stayDir tj 0, none)
      else
        some (.oCleanR o q' j, syms, Function.update stayDir tj 2, none)
  | .oCleanR o q' j, syms =>
      let tj := oracleTape K oracles o j
      match decO oracles o (syms tj) with
      | some (isOrig, _) =>
          let nv := if isOrig then encO oracles o true 0 else 0
          some (.oCleanR o q' j, Function.update syms tj nv, Function.update stayDir tj 2, none)
      | none =>
          some (.oCleanRet o q' j, syms, Function.update stayDir tj 0, none)
  | .oCleanRet o q' j, syms =>
      let tj := oracleTape K oracles o j
      match decO oracles o (syms tj) with
      | some (true, _) =>
          let nextTag :=
            if hj : j.val + 1 < (oracles o).t + 1 then
              SMTag.oCleanL o q' ⟨j.val + 1, hj⟩
            else
              SMTag.sm q'
          some (nextTag, Function.update syms tj 0, stayDir, none)
      | _ =>
          some (.oCleanRet o q' j, syms, Function.update stayDir tj 0, none)

def compileSM (sm : StackMachine Q K) :
    TypedMachine (SMTag Q K oracles) (totalT K oracles) (totalB oracles) where
  init := .initStart
  step := compileSMStep hK oracles sm

end CompileSM

-- ============================================================
-- Simulation invariants (outside section CompileSM to avoid capturing K/hK)
-- ============================================================

def StackTapeInv (oracles : Fin 2 → Machine) (w : Bits) (p : Int)
    (tp : Int → Fin (totalB oracles + 3)) : Prop :=
  p = (w.length : Int) ∧
  ∀ j : Int, tp j =
    if h : 1 ≤ j ∧ j ≤ (w.length : Int) then
      bitSym oracles (w.get ⟨w.length - j.toNat, by omega⟩)
    else 0

lemma symToBit_zero (B : Nat) : symToBit (0 : Fin (B + 3)) = none := by
  simp [symToBit]

lemma symToBit_bitSym (oracles : Fin 2 → Machine) (b : Bool) :
    symToBit (bitSym oracles b) = some b := by
  cases b <;> simp [symToBit, bitSym]

lemma bitSym_val_ne_zero (oracles : Fin 2 → Machine) (b : Bool) :
    (bitSym oracles b).val ≠ 0 := by
  cases b <;> simp [bitSym]

lemma StackTapeInv.empty (oracles : Fin 2 → Machine) :
    StackTapeInv oracles [] 0 (fun _ => 0) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [List.length_nil, Nat.cast_zero]
  split_ifs with h
  · omega
  · rfl

lemma StackTapeInv.head_sym {oracles : Fin 2 → Machine} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles w p tp) :
    symToBit (tp p) = w.head? := by
  rcases h with ⟨rfl, htp⟩
  cases w with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, List.head?_nil]
    rw [htp 0]
    simp [symToBit]
  | cons b rest =>
    rw [htp]
    have h1 : 1 ≤ ((b :: rest).length : Int) ∧ ((b :: rest).length : Int) ≤ ((b :: rest).length : Int) := by
      simp
    simp only [h1, and_self, ↓reduceDIte, List.head?_cons]
    have hget : (b :: rest).get ⟨(b :: rest).length - ((b :: rest).length : Int).toNat, by omega⟩ = b := by
      simp
    rw [hget, symToBit_bitSym]

lemma StackTapeInv.val_zero_iff {oracles : Fin 2 → Machine} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles w p tp) :
    (tp p).val = 0 ↔ w = [] := by
  rcases h with ⟨rfl, htp⟩
  cases w with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, iff_true]
    rw [htp 0]; simp
  | cons b rest =>
    rw [htp]
    have h1 : 1 ≤ ((b :: rest).length : Int) ∧ ((b :: rest).length : Int) ≤ ((b :: rest).length : Int) := by
      simp
    simp only [h1, and_self, ↓reduceDIte, List.cons_ne_nil, iff_false]
    exact bitSym_val_ne_zero oracles _

lemma StackTapeInv.push {oracles : Fin 2 → Machine} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles w p tp) (b : Bool) :
    StackTapeInv oracles (b :: w) (p + 1)
      (fun j => if p + 1 = j then bitSym oracles b else tp j) := by
  rcases h with ⟨rfl, htp⟩
  refine ⟨by simp, fun j => ?_⟩
  by_cases hj : (w.length : Int) + 1 = j
  · subst hj
    simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : 1 ≤ (w.length : Int) + 1 ∧ (w.length : Int) + 1 ≤ (w.length : Int) + 1 := by omega
    rw [dif_pos h1]
    have hget : (b :: w).get ⟨w.length + 1 - ((w.length : Int) + 1).toNat, by simp⟩ = b := by
      have : w.length + 1 - ((w.length : Int) + 1).toNat = 0 := by omega
      simp [this]
    rw [hget]
  · simp only [hj, ↓reduceIte, htp j, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases h1 : 1 ≤ j ∧ j ≤ (w.length : Int)
    · have h2 : 1 ≤ j ∧ j ≤ (w.length : Int) + 1 := by omega
      rw [dif_pos h1, dif_pos h2]
      have hidx : w.length + 1 - j.toNat = (w.length - j.toNat) + 1 := by omega
      congr 1
      have : (b :: w).get ⟨w.length + 1 - j.toNat, by simp; omega⟩ = w.get ⟨w.length - j.toNat, by omega⟩ := by
        simp [hidx]
      exact this.symm
    · have h2 : ¬(1 ≤ j ∧ j ≤ (w.length : Int) + 1) := by omega
      rw [dif_neg h1, dif_neg h2]

lemma StackTapeInv.pop {oracles : Fin 2 → Machine} {b : Bool} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles (b :: w) p tp) :
    StackTapeInv oracles w (p - 1) (fun j => if p = j then 0 else tp j) := by
  rcases h with ⟨rfl, htp⟩
  refine ⟨by simp, fun j => ?_⟩
  by_cases hj : ((b :: w).length : Int) = j
  · subst hj
    simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
    split_ifs with h1
    · omega
    · rfl
  · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, hj, ↓reduceIte, htp j]
    by_cases h1 : 1 ≤ j ∧ j ≤ (w.length : Int)
    · have h2 : 1 ≤ j ∧ j ≤ (w.length : Int) + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : w.length + 1 - j.toNat = (w.length - j.toNat) + 1 := by omega
      congr 1
      simp [hidx]
    · have h2 : ¬(1 ≤ j ∧ j ≤ (w.length : Int) + 1) := by omega
      simp only [h1, h2, ↓reduceDIte]

def OracleTapeInv (oracles : Fin 2 → Machine) (o : Fin 2)
    (L R : Int) (tp : Int → Fin (totalB oracles + 3))
    (orig : Int → Fin ((oracles o).b + 3)) : Prop :=
  L ≤ 0 ∧ 0 ≤ R ∧
  (∀ x : Int, ¬(L ≤ x ∧ x ≤ R) → orig x = 0) ∧
  (∀ x : Int, tp x =
    if L ≤ x ∧ x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0)

lemma OracleTapeInv.decO_eq {oracles : Fin 2 → Machine} {o : Fin 2} {L R : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig) (x : Int) :
    decO oracles o (tp x) =
      if L ≤ x ∧ x ≤ R then some (decide (x = 0), orig x) else none := by
  rw [h.2.2.2 x]
  split_ifs
  · exact decO_encO oracles o _ _
  · exact decO_zero oracles o

lemma OracleTapeInv.read_sym {oracles : Fin 2 → Machine} {o : Fin 2} {L R : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig) (x : Int) :
    (match decO oracles o (tp x) with | some (_, sym) => sym | none => 0) = orig x := by
  rw [h.decO_eq x]
  split_ifs with hx
  · rfl
  · exact (h.2.2.1 x hx).symm

lemma OracleTapeInv.write {oracles : Fin 2 → Machine} {o : Fin 2} {L R p : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig)
    (hp : L - 1 ≤ p ∧ p ≤ R + 1) (sym : Fin ((oracles o).b + 3)) :
    let isOrig := match decO oracles o (tp p) with | some (origB, _) => origB | none => false
    OracleTapeInv oracles o (min L p) (max R p)
      (fun x => if p = x then encO oracles o isOrig sym else tp x)
      (fun x => if p = x then sym else orig x) := by
  rcases h with ⟨hL, hR, hzero, htp⟩
  have hdec := OracleTapeInv.decO_eq ⟨hL, hR, hzero, htp⟩ p
  have hisOrig : (match decO oracles o (tp p) with | some (origB, _) => origB | none => false) =
      decide (p = 0) := by
    rw [hdec]
    split_ifs with h1
    · rfl
    · have : p ≠ 0 := by intro hp0; subst hp0; exact h1 ⟨hL, hR⟩
      simp [this]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro x hx
    have hpx : p ≠ x := by omega
    simp only [hpx, ↓reduceIte]
    exact hzero x (by omega)
  · intro x
    by_cases hpx : p = x
    · subst hpx
      simp only [↓reduceIte, hisOrig]
      have hmin : min L p ≤ p ∧ p ≤ max R p := ⟨min_le_right _ _, le_max_right _ _⟩
      simp [hmin]
    · simp only [hpx, ↓reduceIte, htp x]
      by_cases hx : L ≤ x ∧ x ≤ R
      · have hx' : min L p ≤ x ∧ x ≤ max R p := ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
        simp only [hx, hx', ↓reduceIte]
      · have hx' : ¬(min L p ≤ x ∧ x ≤ max R p) := by omega
        simp only [hx, hx', ↓reduceIte]

lemma OracleTapeInv.mark {oracles : Fin 2 → Machine} {o : Fin 2} {L R p : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig)
    (hp : L - 1 ≤ p ∧ p ≤ R + 1) :
    OracleTapeInv oracles o (min L p) (max R p)
      (fun x => if p = x then (if (tp p).val = 0 then encO oracles o false 0 else tp p) else tp x)
      orig := by
  rcases h with ⟨hL, hR, hzero, htp⟩
  refine ⟨by omega, by omega, fun x hx => hzero x (by omega), fun x => ?_⟩
  by_cases hpx : p = x
  · subst hpx
    simp only [↓reduceIte]
    have hmin : min L p ≤ p ∧ p ≤ max R p := ⟨min_le_right _ _, le_max_right _ _⟩
    simp only [hmin, and_self, ↓reduceIte]
    rw [htp p]
    by_cases hpLR : L ≤ p ∧ p ≤ R
    · simp only [hpLR, and_self, ↓reduceIte]
      have hne : (encO oracles o (decide (p = 0)) (orig p)).val ≠ 0 := by
        intro hz
        exact encO_ne_zero oracles o _ _ (Fin.ext hz)
      simp [hne]
    · simp only [hpLR, ↓reduceIte, Fin.val_zero]
      have hp0 : p ≠ 0 := by intro e; subst e; exact hpLR ⟨hL, hR⟩
      have h0 : orig p = 0 := hzero p hpLR
      simp [hp0, h0]
  · simp only [hpx, ↓reduceIte, htp x]
    by_cases hx : L ≤ x ∧ x ≤ R
    · have hx' : min L p ≤ x ∧ x ≤ max R p := ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
      simp only [hx, hx', ↓reduceIte]
    · have hx' : ¬(min L p ≤ x ∧ x ≤ max R p) := by omega
      simp only [hx, hx', ↓reduceIte]

section CompileSMProof

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {K : Nat} (hK : 2 ≤ K) (oracles : Fin 2 → Machine)

def CleanOracle (o : Fin 2)
    (pos : Fin (totalT K oracles + 1) → Int)
    (tape : Fin (totalT K oracles + 1) → Int → Fin (totalB oracles + 3)) : Prop :=
  ∀ j : Fin ((oracles o).t + 1),
    pos (oracleTape K oracles o j) = 0 ∧ ∀ x, tape (oracleTape K oracles o j) x = 0

def SMInv (q : Q) (st : StackState K)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles)) : Prop :=
  s.control = .sm q ∧
  s.emitted = st.emitted ∧
  (∀ i : Fin K, StackTapeInv oracles (st.stk i) (s.position (stackTape oracles i))
    (s.tape (stackTape oracles i))) ∧
  (∀ o : Fin 2, CleanOracle oracles o s.position s.tape)

-- Clean one oracle tape j from state oCleanL o q' j
lemma oCleanL_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (L R : Int) (orig : Int → Fin ((oracles o).b + 3))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanL o q' j)
    (hinv : OracleTapeInv oracles o L R (s.tape (oracleTape K oracles o j)) orig)
    (hpos : L ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R) :
    ∃ k ≤ (s.position (oracleTape K oracles o j) - L).toNat + 2,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oCleanR o q' j
        position := Function.update s.position (oracleTape K oracles o j) L } := by
  set n := (s.position (oracleTape K oracles o j) - L).toNat with hn
  have hpeq : s.position (oracleTape K oracles o j) = L + n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpL : s.position (oracleTape K oracles o j) = L := by omega
    have hne1 : (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))).val ≠ 0 := by
      rw [hinv.2.2.2, hpL]
      have : L ≤ L ∧ L ≤ R := ⟨le_rfl, by omega⟩
      simp only [this, and_self, ↓reduceIte]
      intro hz; exact encO_ne_zero oracles o _ _ (Fin.ext hz)
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanL o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hne1]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanL o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) (L - 1) := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp [hpL]
      · simp [hi, stayDir]
    have hzero2 : (s1.tape (oracleTape K oracles o j) (s1.position (oracleTape K oracles o j))).val = 0 := by
      rw [hs1_tape, hs1_pos, Function.update_self, hinv.2.2.2]
      have : ¬(L ≤ L - 1 ∧ L - 1 ≤ R) := by omega
      simp [this]
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.oCleanR o q' j, fun i => s1.tape i (s1.position i),
          Function.update stayDir (oracleTape K oracles o j) 2, none) := by
      have hs1c : s1.control = .oCleanL o q' j := rfl
      simp [compileSM, compileSMStep, hs1c, hzero2]
    have hr2 := TReaches.single hs2
    refine ⟨2, by omega, (hr1.trans hr2).congr_end rfl ?_ ?_ (by simp [s1])⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; dsimp only [stayDir]; simp only [hs1_pos, Function.update_self, int_add_fin3_two]; omega
      · dsimp only [stayDir]; rw [hs1_pos, Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]; exact int_add_fin3_one _
    · funext i x; dsimp only; rw [ite_self_tape, hs1_tape]
  | succ m ih =>
    have hne1 : (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))).val ≠ 0 := by
      rw [hinv.2.2.2]
      simp only [hpos, and_self, ↓reduceIte]
      intro hz; exact encO_ne_zero oracles o _ _ (Fin.ext hz)
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanL o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hne1]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanL o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) (L + m) := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp; omega
      · simp [hi, stayDir]
    have hs1_pos_at : s1.position (oracleTape K oracles o j) = L + m := by
      rw [hs1_pos, Function.update_self]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_tape]; exact hinv)
      (by rw [hs1_pos_at]; omega) hs1_pos_at
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ hs1_tape (by simp [s1])⟩
    funext i
    by_cases hi : i = oracleTape K oracles o j
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma oCleanR_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (L R : Int) (orig : Int → Fin ((oracles o).b + 3))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanR o q' j)
    (hL : L ≤ 0) (hR : 0 ≤ R)
    (hp : L ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R + 1)
    (htp : ∀ x : Int, s.tape (oracleTape K oracles o j) x =
      if x < s.position (oracleTape K oracles o j) then
        (if x = 0 then encO oracles o true 0 else 0)
      else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0) :
    ∃ k ≤ (R + 1 - s.position (oracleTape K oracles o j)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oCleanRet o q' j
        position := Function.update s.position (oracleTape K oracles o j) R
        tape := Function.update s.tape (oracleTape K oracles o j)
          (fun x => if x = 0 then encO oracles o true 0 else 0) } := by
  set n := (R + 1 - s.position (oracleTape K oracles o j)).toNat with hn
  have hpeq : s.position (oracleTape K oracles o j) = R + 1 - n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpR : s.position (oracleTape K oracles o j) = R + 1 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) = none := by
      rw [htp, hpR]
      have h1 : ¬(R + 1 < R + 1) := by omega
      have h2 : ¬(R + 1 ≤ R) := by omega
      simp [h1, h2, decO_zero]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanRet o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; dsimp only; rw [Function.update_self, Function.update_self, hpR, int_add_fin3_zero]; omega
      · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact int_add_fin3_one _
    · funext i x
      dsimp only
      rw [ite_self_tape]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi
        rw [Function.update_self, htp x, hpR]
        by_cases hlt : x < R + 1
        · simp [hlt]
        · have hnotR : ¬(x ≤ R) := by omega
          have hx0 : x ≠ 0 := by omega
          simp [hlt, hnotR, hx0]
      · rw [Function.update_of_ne hi]
  | succ m ih =>
    set p := s.position (oracleTape K oracles o j)
    have hpR : p ≤ R := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) p) =
        some (decide (p = 0), orig p) := by
      rw [htp p]
      have h1 : ¬(p < p) := lt_irrefl p
      simp [h1, hpR, decO_encO]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanR o q' j,
          Function.update (fun i => s.tape i (s.position i)) (oracleTape K oracles o j)
            (if decide (p = 0) then encO oracles o true 0 else 0),
          Function.update stayDir (oracleTape K oracles o j) 2, none) := by
      have hdec' : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) =
          some (decide (p = 0), orig p) := hdec
      dsimp only [compileSM, compileSMStep]; rw [hctrl]; dsimp only; rw [hdec']
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanR o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update (fun i => s.tape i (s.position i)) (oracleTape K oracles o j)
              (if decide (p = 0) then encO oracles o true 0 else 0) i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) (p + 1) := by
      funext i; dsimp only [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; rw [Function.update_self, Function.update_self]; exact int_add_fin3_two _
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact int_add_fin3_one _
    have hs1_tape_ne : ∀ i ≠ oracleTape K oracles o j, s1.tape i = s.tape i := by
      intro i hi; funext x; dsimp only [s1]
      rw [Function.update_of_ne hi, ite_self_tape]
    have hs1_tape_eq : ∀ x : Int, s1.tape (oracleTape K oracles o j) x =
        if x < p + 1 then (if x = 0 then encO oracles o true 0 else 0)
        else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0 := by
      intro x; dsimp only [s1]
      rw [Function.update_self]
      change (if p = x then (if decide (p = 0) then encO oracles o true 0 else 0)
        else s.tape (oracleTape K oracles o j) x) = _
      by_cases hpx : p = x
      · subst hpx
        simp only [↓reduceIte, lt_add_iff_pos_right, zero_lt_one, decide_eq_true_eq]
      · simp only [hpx, ↓reduceIte, htp x]
        change (if x < p then (if x = 0 then encO oracles o true 0 else 0)
          else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0) = _
        by_cases hlt : x < p
        · have hlt1 : x < p + 1 := by omega
          simp only [hlt, hlt1, ↓reduceIte]
        · have hlt1 : ¬(x < p + 1) := by omega
          simp only [hlt, hlt1, ↓reduceIte]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_pos, Function.update_self]; exact hs1_tape_eq)
      (by rw [hs1_pos, Function.update_self]; omega)
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ ?_ (by simp [s1])⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp [hs1_pos]
      · simp [hi, hs1_pos]
    · funext i x
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp
      · simp only [Function.update_of_ne hi]
        exact congrFun (hs1_tape_ne i hi) x

lemma oCleanRet_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanRet o q' j)
    (hp0 : 0 ≤ s.position (oracleTape K oracles o j))
    (htp : s.tape (oracleTape K oracles o j) = fun x => if x = 0 then encO oracles o true 0 else 0) :
    ∃ k ≤ (s.position (oracleTape K oracles o j)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := if hj : j.val + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨j.val + 1, hj⟩ else .sm q'
        position := Function.update s.position (oracleTape K oracles o j) 0
        tape := Function.update s.tape (oracleTape K oracles o j) (fun _ => 0) } := by
  set n := (s.position (oracleTape K oracles o j)).toNat with hn
  have hpeq : s.position (oracleTape K oracles o j) = n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpz : s.position (oracleTape K oracles o j) = 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) =
        some (true, 0) := by
      rw [htp, hpz]; simp [decO_encO]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (if hj : j.val + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨j.val + 1, hj⟩ else .sm q',
          Function.update (fun i => s.tape i (s.position i)) (oracleTape K oracles o j) 0,
          stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp [hpz, stayDir]
      · simp [hi, stayDir]
    · funext i x
      by_cases hi : i = oracleTape K oracles o j
      · subst hi
        simp only [Function.update_self, hpz]
        split_ifs with hx
        · rfl
        · rw [htp]; simp [Ne.symm hx]
      · simp only [Function.update_of_ne hi]
        split_ifs with hx <;> [subst hx; rfl]; rfl
  | succ m ih =>
    have hpne : s.position (oracleTape K oracles o j) ≠ 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) = none := by
      rw [htp]; simp [hpne, decO_zero]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanRet o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanRet o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) m := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp; omega
      · simp [hi, stayDir]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_tape]; exact htp) (by rw [hs1_pos, Function.update_self])
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ (by rw [hs1_tape]) (by simp [s1])⟩
    funext i
    by_cases hi : i = oracleTape K oracles o j
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma oCleanOne_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (L R : Int) (orig : Int → Fin ((oracles o).b + 3)) (B : Nat)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanL o q' j)
    (hinv : OracleTapeInv oracles o L R (s.tape (oracleTape K oracles o j)) orig)
    (hpos : L ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R)
    (hB : (R - L).toNat ≤ B) :
    ∃ k ≤ 3 * B + 5,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := if hj : j.val + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨j.val + 1, hj⟩ else .sm q'
        position := Function.update s.position (oracleTape K oracles o j) 0
        tape := Function.update s.tape (oracleTape K oracles o j) (fun _ => 0) } := by
  obtain ⟨k1, hk1, hr1⟩ := oCleanL_reaches hK oracles sm o q' j L R orig s hctrl hinv hpos
  set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
    { s with control := .oCleanR o q' j, position := Function.update s.position (oracleTape K oracles o j) L }
  have hs1_tp : ∀ x : Int, s1.tape (oracleTape K oracles o j) x =
      if x < s1.position (oracleTape K oracles o j) then
        (if x = 0 then encO oracles o true 0 else 0)
      else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0 := by
    intro x
    simp only [s1, Function.update_self, hinv.2.2.2 x]
    by_cases hlt : x < L
    · have h0 : x ≠ 0 := by have := hinv.1; omega
      have hnot : ¬(L ≤ x ∧ x ≤ R) := by omega
      simp [hlt, h0, hnot]
    · have hge : L ≤ x := by omega
      simp [hlt, hge]
  obtain ⟨k2, hk2, hr2⟩ := oCleanR_reaches hK oracles sm o q' j L R orig s1 rfl hinv.1 hinv.2.1
    (by simp [s1]; have := hinv.1; have := hinv.2.1; omega) hs1_tp
  set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
    { s1 with
      control := .oCleanRet o q' j
      position := Function.update s1.position (oracleTape K oracles o j) R
      tape := Function.update s1.tape (oracleTape K oracles o j)
        (fun x => if x = 0 then encO oracles o true 0 else 0) }
  obtain ⟨k3, hk3, hr3⟩ := oCleanRet_reaches hK oracles sm o q' j s2 rfl
    (by simp [s2, hinv.2.1]) (by simp [s2])
  have hL := hinv.1
  have hR := hinv.2.1
  have hk1' : k1 ≤ B + 2 := by omega
  have hk2' : k2 ≤ B + 2 := by simp [s1] at hk2; omega
  have hk3' : k3 ≤ B + 1 := by simp [s2] at hk3; omega
  refine ⟨k1 + k2 + k3, by omega, ?_⟩
  have hr := (hr1.trans hr2).trans hr3
  convert hr using 1
  cases s
  simp only [TSnap.mk.injEq, s1, s2, true_and, and_true]
  refine ⟨?_, ?_⟩
  · funext i
    by_cases hi : i = oracleTape K oracles o j <;> simp [hi]
  · funext i x
    by_cases hi : i = oracleTape K oracles o j <;> simp [hi]

lemma oCleanAll_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (B : Nat)
    (L R : Fin ((oracles o).t + 1) → Int)
    (orig : Fin ((oracles o).t + 1) → Int → Fin ((oracles o).b + 3))
    (idx : Nat) (hidx : idx < (oracles o).t + 1)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanL o q' ⟨idx, hidx⟩)
    (hclean : ∀ j : Fin ((oracles o).t + 1), j.val < idx →
      s.position (oracleTape K oracles o j) = 0 ∧ ∀ x, s.tape (oracleTape K oracles o j) x = 0)
    (hinv : ∀ j : Fin ((oracles o).t + 1), idx ≤ j.val →
      OracleTapeInv oracles o (L j) (R j) (s.tape (oracleTape K oracles o j)) (orig j) ∧
      L j ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R j ∧
      (R j - L j).toNat ≤ B) :
    ∃ k ≤ ((oracles o).t + 1 - idx) * (3 * B + 5),
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .sm q' ∧
      s'.emitted = s.emitted ∧
      CleanOracle oracles o s'.position s'.tape ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        (∀ j, tIdx ≠ oracleTape K oracles o j) →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) := by
  set rem := (oracles o).t + 1 - idx with hrem
  have hrem_eq : (oracles o).t + 1 - idx = rem := hrem.symm
  have hrem_pos : 1 ≤ rem := by omega
  clear_value rem
  clear hrem
  induction rem generalizing idx s with
  | zero => omega
  | succ m ih =>
    set j : Fin ((oracles o).t + 1) := ⟨idx, hidx⟩
    obtain ⟨hj_inv, hj_pL, hj_pR, hj_B⟩ := hinv j le_rfl
    obtain ⟨k1, hk1, hr1⟩ := oCleanOne_reaches hK oracles sm o q' j (L j) (R j) (orig j) B s
      hctrl hj_inv ⟨hj_pL, hj_pR⟩ hj_B
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s with
        control := if hj : idx + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨idx + 1, hj⟩ else .sm q'
        position := Function.update s.position (oracleTape K oracles o j) 0
        tape := Function.update s.tape (oracleTape K oracles o j) (fun _ => 0) }
    by_cases hnext : idx + 1 < (oracles o).t + 1
    · have hm_pos : 1 ≤ m := by omega
      have hctrl1 : s1.control = .oCleanL o q' ⟨idx + 1, hnext⟩ := by simp [s1, hnext]
      have hclean1 : ∀ j' : Fin ((oracles o).t + 1), j'.val < idx + 1 →
          s1.position (oracleTape K oracles o j') = 0 ∧ ∀ x, s1.tape (oracleTape K oracles o j') x = 0 := by
        intro j' hj'
        by_cases heq : j' = j
        · subst heq; simp [s1]
        · have hne : oracleTape K oracles o j' ≠ oracleTape K oracles o j := by
            intro e; exact heq (Fin.ext (oracleTape_inj (K := K) oracles e).2)
          simp only [s1, Function.update_of_ne hne]
          exact hclean j' (by have : j'.val ≠ idx := fun e => heq (Fin.ext e); omega)
      have hinv1 : ∀ j' : Fin ((oracles o).t + 1), idx + 1 ≤ j'.val →
          OracleTapeInv oracles o (L j') (R j') (s1.tape (oracleTape K oracles o j')) (orig j') ∧
          L j' ≤ s1.position (oracleTape K oracles o j') ∧ s1.position (oracleTape K oracles o j') ≤ R j' ∧
          (R j' - L j').toNat ≤ B := by
        intro j' hj'
        have hne : oracleTape K oracles o j' ≠ oracleTape K oracles o j := by
          intro e; have := (oracleTape_inj (K := K) oracles e).2; dsimp [j] at this; omega
        simp only [s1, Function.update_of_ne hne]
        exact hinv j' (by omega)
      obtain ⟨k2, hk2, s', hr2, hsc, hse, hsclean, hsother⟩ :=
        ih (idx + 1) hnext s1 hctrl1 hclean1 hinv1 (by omega) hm_pos
      refine ⟨k1 + k2, ?_, s', hr1.trans hr2, hsc, hse, hsclean, ?_⟩
      · calc k1 + k2 ≤ (3 * B + 5) + m * (3 * B + 5) := Nat.add_le_add hk1 hk2
          _ = (m + 1) * (3 * B + 5) := by ring
      · intro tIdx ht
        have h1 := hsother tIdx ht
        have hne : tIdx ≠ oracleTape K oracles o j := ht j
        simp only [s1, Function.update_of_ne hne] at h1
        exact h1
    · have hm0 : m = 0 := by omega
      refine ⟨k1, by rw [hm0]; simp [hk1], s1, hr1, by simp [s1, hnext], rfl, ?_, ?_⟩
      · intro j'
        by_cases heq : j' = j
        · subst heq; simp [s1]
        · have hne : oracleTape K oracles o j' ≠ oracleTape K oracles o j := by
            intro e; exact heq (Fin.ext (oracleTape_inj (K := K) oracles e).2)
          simp only [s1, Function.update_of_ne hne]
          exact hclean j' (by have : j'.val ≠ idx := fun e => heq (Fin.ext e); omega)
      · intro tIdx ht
        have hne : tIdx ≠ oracleTape K oracles o j := ht j
        simp [s1, Function.update_of_ne hne]

-- Oracle load phase: loads stack `inp` onto oracle `o` tape 0
lemma oLoadRet_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (out : Fin K)
    (R : Int) (orig0 : Int → Fin ((oracles o).b + 3))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oLoadRet o q' out)
    (hR : 0 ≤ R)
    (hp : 0 ≤ s.position (oracleTape K oracles o 0) ∧ s.position (oracleTape K oracles o 0) ≤ R)
    (hinv : OracleTapeInv oracles o 0 R (s.tape (oracleTape K oracles o 0)) orig0) :
    ∃ k ≤ (s.position (oracleTape K oracles o 0)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oRun o q' out 0
        position := Function.update s.position (oracleTape K oracles o 0) 0 } := by
  set n := (s.position (oracleTape K oracles o 0)).toNat with hn
  have hpeq : s.position (oracleTape K oracles o 0) = n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpz : s.position (oracleTape K oracles o 0) = 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o 0) (s.position (oracleTape K oracles o 0))) =
        some (true, orig0 0) := by
      rw [hinv.decO_eq, hpz]; simp [hR]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oRun o q' out 0, fun i => s.tape i (s.position i), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o 0
      · subst hi; simp [hpz, stayDir]
      · simp [hi, stayDir]
    · funext i x; dsimp only; rw [ite_self_tape]
  | succ m ih =>
    have hpne : s.position (oracleTape K oracles o 0) ≠ 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o 0) (s.position (oracleTape K oracles o 0))) =
        some (false, orig0 (s.position (oracleTape K oracles o 0))) := by
      rw [hinv.decO_eq]; simp [hp, hpne]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRet o q' out, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o 0) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoadRet o q' out
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o 0) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o 0) m := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o 0
      · subst hi; simp; omega
      · simp [hi, stayDir]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_tape]; exact hinv) (by rw [hs1_pos, Function.update_self])
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ hs1_tape (by simp [s1])⟩
    funext i
    by_cases hi : i = oracleTape K oracles o 0
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma oLoadRest_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (inp out : Fin K)
    (pref rem : Bits) (hpref : 1 ≤ pref.length)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oLoadRest o q' inp out)
    (hinp : StackTapeInv oracles rem (s.position (stackTape oracles inp)) (s.tape (stackTape oracles inp)))
    (hp0 : s.position (oracleTape K oracles o 0) = (pref.length : Int))
    (htp0 : OracleTapeInv oracles o 0 ((pref.length : Int) - 1) (s.tape (oracleTape K oracles o 0))
      ((startState (oracles o) pref).tape 0)) :
    ∃ k ≤ rem.length + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oLoadRet o q' out
        position := Function.update (Function.update s.position (stackTape oracles inp) 0)
          (oracleTape K oracles o 0) ((pref.length + rem.length : Int) - 1)
        tape := Function.update (Function.update s.tape (stackTape oracles inp) (fun _ => 0))
          (oracleTape K oracles o 0)
          (fun x => if 0 ≤ x ∧ x ≤ (pref.length + rem.length : Int) - 1 then
            encO oracles o (decide (x = 0)) ((startState (oracles o) (pref ++ rem)).tape 0 x)
          else 0) } := by
  induction rem generalizing pref s with
  | nil =>
    have hhead : symToBit (s.tape (stackTape oracles inp) (s.position (stackTape oracles inp))) = none :=
      hinp.head_sym
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRet o q' out, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o 0) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1; simp [hp0]
      · by_cases h2 : i = stackTape oracles inp
        · subst h2; simp [h1, stayDir, hinp.1]
        · simp [h1, h2, stayDir]
    · funext i x
      dsimp only
      rw [ite_self_tape]
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1
        simp only [Function.update_self, List.length_nil, Nat.cast_zero, add_zero, List.append_nil]
        exact htp0.2.2.2 x
      · by_cases h2 : i = stackTape oracles inp
        · subst h2
          simp only [Function.update_of_ne h1, Function.update_self, hinp.2 x, List.length_nil, Nat.cast_zero]
          split_ifs with h
          · omega
          · rfl
        · simp [h1, h2]
  | cons b rest ih =>
    have hhead : symToBit (s.tape (stackTape oracles inp) (s.position (stackTape oracles inp))) = some b :=
      hinp.head_sym
    let sbit : Fin ((oracles o).b + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRest o q' inp out,
          Function.update (Function.update (fun i => s.tape i (s.position i)) (stackTape oracles inp) 0)
            (oracleTape K oracles o 0) (encO oracles o false sbit),
          Function.update (Function.update stayDir (stackTape oracles inp) 0) (oracleTape K oracles o 0) 2,
          none) := by
      simp [compileSM, compileSMStep, hctrl, hhead, sbit]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoadRest o q' inp out
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles inp) 0)
            (oracleTape K oracles o 0) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update (Function.update (fun i => s.tape i (s.position i))
              (stackTape oracles inp) 0) (oracleTape K oracles o 0) (encO oracles o false sbit) i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hne : stackTape oracles inp ≠ oracleTape K oracles o 0 := stackTape_ne_oracleTape (K := K) oracles inp o 0
    have hs1_inp : StackTapeInv oracles rest (s1.position (stackTape oracles inp))
        (s1.tape (stackTape oracles inp)) := by
      have hpos : s1.position (stackTape oracles inp) = s.position (stackTape oracles inp) - 1 := by
        simp [s1, hne]
      have htp : s1.tape (stackTape oracles inp) =
          fun x => if s.position (stackTape oracles inp) = x then 0 else s.tape (stackTape oracles inp) x := by
        funext x; simp [s1, hne]
      rw [hpos, htp]
      exact hinp.pop
    have hs1_p0 : s1.position (oracleTape K oracles o 0) = ((pref ++ [b]).length : Int) := by
      dsimp only [s1]; rw [Function.update_self, hp0, int_add_fin3_two]; simp
    have hs1_tp0 : OracleTapeInv oracles o 0 (((pref ++ [b]).length : Int) - 1)
        (s1.tape (oracleTape K oracles o 0)) ((startState (oracles o) (pref ++ [b])).tape 0) := by
      refine ⟨by omega, by simp, ?_, ?_⟩
      · intro x hx
        simp only [startState, Fin.val_zero, true_and]
        split_ifs with h0
        · have hge : (pref ++ [b]).length ≤ x.toNat := by simp at hx ⊢; omega
          simp [List.getElem?_eq_none hge]
        · rfl
      · intro x
        simp only [s1, Function.update_self, hp0]
        by_cases hpx : (pref.length : Int) = x
        · subst hpx
          simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_right]
          have hrange : 0 ≤ (pref.length : Int) ∧ (pref.length : Int) ≤ (pref.length : Int) := ⟨by omega, le_rfl⟩
          have hne0 : (pref.length : Int) ≠ 0 := by omega
          simp only [hrange, and_self, ↓reduceIte, hne0, decide_false]
          congr 1
          simp only [startState, Fin.val_zero, true_and, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
          have hget : (pref ++ [b])[pref.length]? = some b := by simp
          rw [hget]
          cases b <;> rfl
        · simp only [hpx, ↓reduceIte, htp0.2.2.2 x, List.length_append, List.length_singleton,
            Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          by_cases h1 : 0 ≤ x ∧ x ≤ (pref.length : Int) - 1
          · have h2 : 0 ≤ x ∧ x ≤ (pref.length : Int) := by omega
            simp only [h1, h2, ↓reduceIte]
            congr 1
            simp only [startState, Fin.val_zero, true_and, h1.1, ↓reduceIte]
            have hlt : x.toNat < pref.length := by omega
            rw [List.getElem?_append_left hlt]
          · have h2 : ¬(0 ≤ x ∧ x ≤ (pref.length : Int)) := by omega
            simp only [h1, h2, ↓reduceIte]
    obtain ⟨k2, hk2, hr2⟩ := ih (pref ++ [b]) (by simp) s1 rfl hs1_inp hs1_p0 hs1_tp0
    refine ⟨1 + k2, by simp at hk2 ⊢; omega, (hr1.trans hr2).congr_end rfl ?_ ?_ (by simp [s1])⟩
    · funext i
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1; dsimp only; simp [Function.update_self]; omega
      · by_cases h2 : i = stackTape oracles inp
        · subst h2; dsimp only; simp [h1]
        · dsimp only; simp only [s1, Function.update_of_ne h1, Function.update_of_ne h2]; exact int_add_fin3_one _
    · funext i x
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1
        dsimp only; simp only [Function.update_self, List.length_append, List.length_singleton,
          List.length_cons, List.append_assoc, List.singleton_append]
        have hlen : ((pref.length : Int) + 1) + (rest.length : Int) - 1 =
            (pref.length : Int) + ((rest.length : Int) + 1) - 1 := by omega
        simp [hlen]
      · by_cases h2 : i = stackTape oracles inp
        · subst h2; dsimp only; simp [h1]
        · dsimp only; simp only [s1, Function.update_of_ne h1, Function.update_of_ne h2]; exact ite_self_tape _ _ _

lemma oLoad_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (inp out : Fin K)
    (w : Bits)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oLoad0 o q' inp out)
    (hinp : StackTapeInv oracles w (s.position (stackTape oracles inp)) (s.tape (stackTape oracles inp)))
    (hclean : CleanOracle oracles o s.position s.tape) :
    ∃ k ≤ 2 * w.length + 3,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .oRun o q' out 0 ∧
      s'.emitted = s.emitted ∧
      StackTapeInv oracles [] (s'.position (stackTape oracles inp)) (s'.tape (stackTape oracles inp)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles inp → (∀ j, tIdx ≠ oracleTape K oracles o j) →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) ∧
      (∀ j : Fin ((oracles o).t + 1),
        s'.position (oracleTape K oracles o j) = 0 ∧
        ∃ R : Int, 0 ≤ R ∧ R ≤ w.length ∧
          OracleTapeInv oracles o 0 R (s'.tape (oracleTape K oracles o j))
            ((startState (oracles o) w).tape j)) := by
  have hhead := hinp.head_sym
  cases w with
  | nil =>
    simp only [List.head?_nil] at hhead
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oRun o q' out 0,
          fun idx =>
            if oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              if idx.val = oracleOff K oracles o then encO oracles o true 0 else encO oracles o true 0
            else s.tape idx (s.position idx),
          stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    have hr1 := TReaches.single hs1
    refine ⟨1, by simp, _, hr1, rfl, by simp, ?_, ?_, ?_⟩
    · have hnot : ¬(oracleOff K oracles o ≤ (stackTape oracles inp).val ∧
          (stackTape oracles inp).val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        simp only [stackTape, oracleOff]
        fin_cases o <;> simp <;> omega
      dsimp only
      have hpos : s.position (stackTape oracles inp) + ((stayDir (stackTape oracles inp)).val : Int) - 1 = 0 := by
        simp [stayDir, hinp.1]
      have htp : (fun x => if s.position (stackTape oracles inp) = x then
          (if oracleOff K oracles o ≤ (stackTape oracles inp).val ∧
            (stackTape oracles inp).val < oracleOff K oracles o + ((oracles o).t + 1) then
            if (stackTape oracles inp).val = oracleOff K oracles o then encO oracles o true 0 else encO oracles o true 0
          else s.tape (stackTape oracles inp) (s.position (stackTape oracles inp)))
          else s.tape (stackTape oracles inp) x) = fun _ => 0 := by
        funext x; simp only [hnot, ↓reduceIte]; rw [ite_self_tape, hinp.2 x]
        simp only [List.length_nil, Nat.cast_zero]
        split_ifs with h
        · omega
        · rfl
      rw [hpos, htp]; exact StackTapeInv.empty oracles
    · intro tIdx hti hto
      have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        intro ⟨h1, h2⟩
        exact hto ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
      refine ⟨by simp [stayDir], ?_⟩
      funext x; dsimp only; simp only [hnot, ↓reduceIte]; exact ite_self_tape _ _ _
    · intro j
      have hc := hclean j
      have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
          (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
        simp [oracleTape]; omega
      refine ⟨by simp [stayDir, hc.1], 0, le_rfl, by simp, ?_⟩
      refine ⟨le_rfl, le_rfl, fun x _ => ?_, fun x => ?_⟩
      · simp [startState]
      · simp only [hc.1, hin, and_self, ↓reduceIte, ite_self, hc.2]
        by_cases hx : x = 0
        · subst hx; simp [startState]
        · have hnot : ¬(0 ≤ x ∧ x ≤ 0) := by omega
          simp [Ne.symm hx, hnot]
  | cons b rest =>
    simp only [List.head?_cons] at hhead
    let sbit : Fin ((oracles o).b + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
    let wBase : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
      if oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
        if idx.val = oracleOff K oracles o then encO oracles o true sbit
        else encO oracles o true 0
      else s.tape idx (s.position idx)
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRest o q' inp out,
          Function.update wBase (stackTape oracles inp) 0,
          Function.update (Function.update stayDir (stackTape oracles inp) 0) (oracleTape K oracles o 0) 2,
          none) := by
      simp [compileSM, compileSMStep, hctrl, hhead, wBase, sbit]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoadRest o q' inp out
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles inp) 0)
            (oracleTape K oracles o 0) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update wBase (stackTape oracles inp) 0 i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hne : stackTape oracles inp ≠ oracleTape K oracles o 0 := stackTape_ne_oracleTape (K := K) oracles inp o 0
    have hs1_inp : StackTapeInv oracles rest (s1.position (stackTape oracles inp))
        (s1.tape (stackTape oracles inp)) := by
      have hpos : s1.position (stackTape oracles inp) = s.position (stackTape oracles inp) - 1 := by
        simp [s1, hne]
      have htp : s1.tape (stackTape oracles inp) =
          fun x => if s.position (stackTape oracles inp) = x then 0 else s.tape (stackTape oracles inp) x := by
        funext x; simp [s1, hne]
      rw [hpos, htp]; exact hinp.pop
    have hs1_p0 : s1.position (oracleTape K oracles o 0) = (([b] : Bits).length : Int) := by
      simp [s1, (hclean 0).1]
    have hs1_tp0 : OracleTapeInv oracles o 0 ((([b] : Bits).length : Int) - 1)
        (s1.tape (oracleTape K oracles o 0)) ((startState (oracles o) [b]).tape 0) := by
      have hc0 := hclean 0
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.length_singleton, Nat.cast_one, sub_self] at hx
        simp only [startState, Fin.val_zero, true_and]
        split_ifs with h0
        · have hge : ([b] : Bits).length ≤ x.toNat := by simp; omega
          simp [List.getElem?_eq_none hge]
        · rfl
      · intro x
        dsimp only [s1]
        rw [hc0.1, Function.update_of_ne hne.symm]
        simp only [wBase, oracleTape, Fin.val_zero, Nat.add_zero, le_refl, true_and,
          lt_add_iff_pos_right, Nat.succ_pos, ↓reduceIte, hc0.2, List.length_singleton,
          Nat.cast_one, sub_self]
        by_cases hx : x = 0
        · subst hx
          simp only [↓reduceIte, le_refl, and_self, decide_true]
          congr 1
          simp only [startState, Fin.val_zero, true_and, le_refl, ↓reduceIte, Int.toNat_zero,
            List.getElem?_cons_zero]
          cases b <;> rfl
        · have hnot : ¬(0 ≤ x ∧ x ≤ 0) := by omega
          simp only [Ne.symm hx, hnot, ↓reduceIte]
          exact hc0.2 x
    obtain ⟨k2, hk2, hr2⟩ := oLoadRest_reaches hK oracles sm o q' inp out [b] rest (by simp)
      s1 rfl hs1_inp hs1_p0 hs1_tp0
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s1 with
        control := .oLoadRet o q' out
        position := Function.update (Function.update s1.position (stackTape oracles inp) 0)
          (oracleTape K oracles o 0) ((([b] : Bits).length + rest.length : Int) - 1)
        tape := Function.update (Function.update s1.tape (stackTape oracles inp) (fun _ => 0))
          (oracleTape K oracles o 0)
          (fun x => if 0 ≤ x ∧ x ≤ (([b] : Bits).length + rest.length : Int) - 1 then
            encO oracles o (decide (x = 0)) ((startState (oracles o) ([b] ++ rest)).tape 0 x)
          else 0) }
    have hs2_inv0 : OracleTapeInv oracles o 0 ((rest.length : Int))
        (s2.tape (oracleTape K oracles o 0)) ((startState (oracles o) (b :: rest)).tape 0) := by
      refine ⟨le_rfl, by omega, ?_, ?_⟩
      · intro x hx
        simp only [startState, Fin.val_zero, true_and, and_true]
        split_ifs with h0
        · have hge : (b :: rest).length ≤ x.toNat := by simp; omega
          simp [List.getElem?_eq_none hge]
        · rfl
      · intro x
        simp only [s2, Function.update_self, List.length_singleton, Nat.cast_one, List.singleton_append]
        have hlen : (1 : Int) + (rest.length : Int) - 1 = (rest.length : Int) := by omega
        rw [hlen]
    obtain ⟨k3, hk3, hr3⟩ := oLoadRet_reaches hK oracles sm o q' out (rest.length : Int)
      ((startState (oracles o) (b :: rest)).tape 0) s2 rfl (by omega)
      (by simp [s2]) hs2_inv0
    set s3 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s2 with
        control := .oRun o q' out 0
        position := Function.update s2.position (oracleTape K oracles o 0) 0 }
    have hk3' : k3 ≤ rest.length + 1 := by simp [s2] at hk3; omega
    refine ⟨1 + k2 + k3, by simp; omega, s3, (hr1.trans hr2).trans hr3, rfl, by simp [s3, s2, s1], ?_, ?_, ?_⟩
    · simp only [s3, s2, Function.update_of_ne hne, Function.update_self]
      exact StackTapeInv.empty oracles
    · intro tIdx hti hto
      have hne0 : tIdx ≠ oracleTape K oracles o 0 := hto 0
      have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        intro ⟨h1, h2⟩
        exact hto ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
      refine ⟨by simp [s3, s2, s1, hti, hne0, stayDir], ?_⟩
      funext x
      simp only [s3, s2, s1, Function.update_of_ne hne0, Function.update_of_ne hti, wBase, hnot, ↓reduceIte]
      exact ite_self_tape _ _ _
    · intro j
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        subst hj
        refine ⟨by simp [s3], (rest.length : Int), by omega, by simp, ?_⟩
        simpa [s3] using hs2_inv0
      · have hne0 : oracleTape K oracles o j ≠ oracleTape K oracles o 0 := by
          intro e; exact hj0 (oracleTape_inj (K := K) oracles e).2
        have hnei : oracleTape K oracles o j ≠ stackTape oracles inp :=
          (stackTape_ne_oracleTape (K := K) oracles inp o j).symm
        have hcj := hclean j
        have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
            (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
          simp [oracleTape]; omega
        have hjne : j ≠ 0 := fun e => hj0 (by simp [e])
        have hneoff : (oracleTape K oracles o j).val ≠ oracleOff K oracles o := by
          simp [oracleTape]; exact hjne
        refine ⟨by simp [s3, s2, s1, hne0, hnei, stayDir, hcj.1], 0, le_rfl, by omega, ?_⟩
        refine ⟨le_rfl, le_rfl, fun x _ => by simp [startState, hjne], fun x => ?_⟩
        simp only [s3, s2, s1, Function.update_of_ne hne0, Function.update_of_ne hnei, wBase,
          hin, and_self, ↓reduceIte, hneoff, hcj.1, hcj.2]
        by_cases hx : x = 0
        · subst hx; simp [startState, hjne]
        · have hnot : ¬(0 ≤ x ∧ x ≤ 0) := by omega
          simp [Ne.symm hx, hnot]

-- Oracle execution phase: simulates `runFor (oracles o) fuel subSnap = some res`
lemma oRun_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (out : Fin K)
    (fuel B : Nat) (origOut res : Bits)
    (subSnap : Snapshot (oracles o))
    (L R : Fin ((oracles o).t + 1) → Int)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hrun : runFor (oracles o) fuel subSnap = some res)
    (hctrl : s.control = .oRun o q' out subSnap.control)
    (hout : StackTapeInv oracles (subSnap.emitted.reverse ++ origOut)
      (s.position (stackTape oracles out)) (s.tape (stackTape oracles out)))
    (hinv : ∀ j : Fin ((oracles o).t + 1),
      s.position (oracleTape K oracles o j) = subSnap.position j ∧
      OracleTapeInv oracles o (L j) (R j) (s.tape (oracleTape K oracles o j)) (subSnap.tape j) ∧
      L j - 1 ≤ subSnap.position j ∧ subSnap.position j ≤ R j + 1 ∧
      (R j - L j).toNat ≤ B) :
    ∃ k ≤ 2 * fuel + 1,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .oCleanL o q' 0 ∧
      s'.emitted = s.emitted ∧
      StackTapeInv oracles (res.reverse ++ origOut)
        (s'.position (stackTape oracles out)) (s'.tape (stackTape oracles out)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles out → (∀ j, tIdx ≠ oracleTape K oracles o j) →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) ∧
      (∃ L' R' : Fin ((oracles o).t + 1) → Int,
        ∃ orig' : Fin ((oracles o).t + 1) → Int → Fin ((oracles o).b + 3),
        ∀ j : Fin ((oracles o).t + 1),
          OracleTapeInv oracles o (L' j) (R' j) (s'.tape (oracleTape K oracles o j)) (orig' j) ∧
          L' j ≤ s'.position (oracleTape K oracles o j) ∧
          s'.position (oracleTape K oracles o j) ≤ R' j ∧
          (R' j - L' j).toNat ≤ B + fuel) := by
  induction fuel generalizing B subSnap L R s with
  | zero => simp [runFor] at hrun
  | succ f ih =>
    simp only [runFor] at hrun
    have hread : (fun j : Fin ((oracles o).t + 1) =>
        match decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) with
        | some (_, sym) => sym
        | none => 0) = fun j => subSnap.tape j (subSnap.position j) := by
      funext j
      obtain ⟨hp, hi, _⟩ := hinv j
      rw [hp]
      exact hi.read_sym (subSnap.position j)
    cases hstep : (oracles o).step subSnap.control (fun j => subSnap.tape j (subSnap.position j)) with
    | none =>
      rw [hstep] at hrun
      injection hrun with hres
      subst hres
      let wMark : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
        if oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          if (s.tape idx (s.position idx)).val = 0 then encO oracles o false 0 else s.tape idx (s.position idx)
        else s.tape idx (s.position idx)
      have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
          some (.oCleanL o q' 0, wMark, stayDir, none) := by
        simp [compileSM, compileSMStep, hctrl, hread, hstep, wMark]
      have hr1 := TReaches.single hs1
      refine ⟨1, by omega, _, hr1, rfl, by simp, ?_, ?_, ?_⟩
      · have hnot : ¬(oracleOff K oracles o ≤ (stackTape oracles out).val ∧
            (stackTape oracles out).val < oracleOff K oracles o + ((oracles o).t + 1)) := by
          simp only [stackTape, oracleOff]; fin_cases o <;> simp <;> omega
        dsimp only
        have hpos : s.position (stackTape oracles out) + ((stayDir (stackTape oracles out)).val : Int) - 1 =
            s.position (stackTape oracles out) := by simp [stayDir]
        have htp : (fun x => if s.position (stackTape oracles out) = x then wMark (stackTape oracles out)
            else s.tape (stackTape oracles out) x) = s.tape (stackTape oracles out) := by
          funext x; simp only [wMark, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
        rw [hpos, htp]; exact hout
      · intro tIdx _ hto
        have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
          intro ⟨h1, h2⟩
          exact hto ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
        refine ⟨by simp [stayDir], ?_⟩
        funext x; dsimp only; simp only [wMark, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
      · refine ⟨fun j => min (L j) (subSnap.position j), fun j => max (R j) (subSnap.position j),
          subSnap.tape, fun j => ?_⟩
        obtain ⟨hp, hi, hpL, hpR, hB⟩ := hinv j
        have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
            (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
          simp [oracleTape]; omega
        dsimp only
        have hpos : s.position (oracleTape K oracles o j) + ((stayDir (oracleTape K oracles o j)).val : Int) - 1 =
            subSnap.position j := by simp [stayDir, hp]
        rw [hpos]
        refine ⟨?_, min_le_right _ _, le_max_right _ _, by omega⟩
        simpa [wMark, hin, hp] using hi.mark ⟨hpL, hpR⟩
    | some val =>
      rw [hstep] at hrun
      rcases val with ⟨sq', sw, sd, sbit⟩
      let nextSub : Snapshot (oracles o) :=
        { control := sq'
          position := fun j => subSnap.position j + ((sd j).val : Int) - 1
          tape := fun j x => if subSnap.position j = x then sw j else subSnap.tape j x
          emitted := subSnap.emitted ++ sbit.toList }
      let wStep : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
        if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
          let isOrig := match decO oracles o (s.tape idx (s.position idx)) with
            | some (orig, _) => orig
            | none => false
          encO oracles o isOrig (sw j)
        else s.tape idx (s.position idx)
      let dStep : Fin (totalT K oracles + 1) → Fin 3 := fun idx =>
        if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
          sd j
        else 1
      have hnot_out : ¬(oracleOff K oracles o ≤ (stackTape oracles out).val ∧
          (stackTape oracles out).val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        simp only [stackTape, oracleOff]; fin_cases o <;> simp <;> omega
      cases sbit with
      | none =>
        have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
            some (.oRun o q' out sq', wStep, dStep, none) := by
          simp [compileSM, compileSMStep, hctrl, hread, hstep, wStep, dStep]
        have hr1 := TReaches.single hs1
        set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
          { control := .oRun o q' out sq'
            position := fun i => s.position i + ((dStep i).val : Int) - 1
            tape := fun i x => if s.position i = x then wStep i else s.tape i x
            emitted := s.emitted ++ Option.toList none }
        have hs1_out : StackTapeInv oracles (nextSub.emitted.reverse ++ origOut)
            (s1.position (stackTape oracles out)) (s1.tape (stackTape oracles out)) := by
          have hpos : s1.position (stackTape oracles out) = s.position (stackTape oracles out) := by
            simp [s1, dStep, hnot_out]
          have htp : s1.tape (stackTape oracles out) = s.tape (stackTape oracles out) := by
            funext x; dsimp only [s1]; simp only [wStep, hnot_out, ↓reduceIte]; exact ite_self_tape _ _ _
          rw [hpos, htp]; simpa [nextSub] using hout
        have hs1_inv : ∀ j : Fin ((oracles o).t + 1),
            s1.position (oracleTape K oracles o j) = nextSub.position j ∧
            OracleTapeInv oracles o (min (L j) (subSnap.position j)) (max (R j) (subSnap.position j))
              (s1.tape (oracleTape K oracles o j)) (nextSub.tape j) ∧
            min (L j) (subSnap.position j) - 1 ≤ nextSub.position j ∧
            nextSub.position j ≤ max (R j) (subSnap.position j) + 1 ∧
            (max (R j) (subSnap.position j) - min (L j) (subSnap.position j)).toNat ≤ B + 1 := by
          intro j
          obtain ⟨hp, hi, hpL, hpR, hB⟩ := hinv j
          have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
              (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
            simp [oracleTape]; omega
          have hj_eq : (⟨(oracleTape K oracles o j).val - oracleOff K oracles o, by omega⟩ : Fin ((oracles o).t + 1)) = j := by
            ext; simp [oracleTape]
          have hsd : ((sd j).val : Int) ≤ 2 := by have := (sd j).isLt; omega
          have hsd0 : (0 : Int) ≤ ((sd j).val : Int) := by omega
          refine ⟨?_, ?_, ?_, ?_, by omega⟩
          · simp [s1, dStep, hin, hj_eq, hp, nextSub]
          · have htp : s1.tape (oracleTape K oracles o j) =
                fun x => if subSnap.position j = x then
                  encO oracles o (match decO oracles o (s.tape (oracleTape K oracles o j) (subSnap.position j)) with
                    | some (orig, _) => orig | none => false) (sw j)
                else s.tape (oracleTape K oracles o j) x := by
              funext x; simp [s1, wStep, hin, hj_eq, hp]
            rw [htp]
            exact hi.write ⟨hpL, hpR⟩ (sw j)
          · dsimp [nextSub]; omega
          · dsimp [nextSub]; omega
        obtain ⟨k2, hk2, s', hr2, hsc, hse, hsout, hsother, hL', hR', horig', hinv'⟩ :=
          ih (B + 1) nextSub (fun j => min (L j) (subSnap.position j))
            (fun j => max (R j) (subSnap.position j)) s1 hrun rfl hs1_out hs1_inv
        refine ⟨1 + k2, by omega, s', hr1.trans hr2, hsc, by simpa [s1] using hse, hsout, ?_,
          hL', hR', horig', fun j => ?_⟩
        · intro tIdx hto1 hto2
          have h1 := hsother tIdx hto1 hto2
          have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
            intro ⟨h1, h2⟩
            exact hto2 ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
          have hps : s1.position tIdx = s.position tIdx := by simp [s1, dStep, hnot]
          have hts : s1.tape tIdx = s.tape tIdx := by
            funext x; dsimp only [s1]; simp only [wStep, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
          rw [hps, hts] at h1; exact h1
        · obtain ⟨a, b, c, d⟩ := hinv' j
          exact ⟨a, b, c, by omega⟩
      | some b =>
        have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
            some (.oEmitW o q' out sq' b, wStep, Function.update dStep (stackTape oracles out) 2, none) := by
          simp [compileSM, compileSMStep, hctrl, hread, hstep, wStep, dStep]
        have hr1 := TReaches.single hs1
        set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
          { control := .oEmitW o q' out sq' b
            position := fun i => s.position i + ((Function.update dStep (stackTape oracles out) 2 i).val : Int) - 1
            tape := fun i x => if s.position i = x then wStep i else s.tape i x
            emitted := s.emitted ++ Option.toList none }
        have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
            some (.oRun o q' out sq',
              Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles out) (bitSym oracles b),
              stayDir, none) := by
          simp [compileSM, compileSMStep, s1]
        have hr2 := TReaches.single hs2
        set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
          { control := .oRun o q' out sq'
            position := fun i => s1.position i + ((stayDir i).val : Int) - 1
            tape := fun i x => if s1.position i = x then
                Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles out) (bitSym oracles b) i
              else s1.tape i x
            emitted := s1.emitted ++ Option.toList none }
        have hs2_out : StackTapeInv oracles (nextSub.emitted.reverse ++ origOut)
            (s2.position (stackTape oracles out)) (s2.tape (stackTape oracles out)) := by
          have hpos : s2.position (stackTape oracles out) = s.position (stackTape oracles out) + 1 := by
            dsimp only [s2, s1]; rw [Function.update_self, int_add_fin3_two]; exact int_add_fin3_one _
          have htp1 : s1.tape (stackTape oracles out) = s.tape (stackTape oracles out) := by
            funext x; dsimp only [s1]; simp only [wStep, hnot_out, ↓reduceIte]; exact ite_self_tape _ _ _
          have htp : s2.tape (stackTape oracles out) =
              fun x => if s.position (stackTape oracles out) + 1 = x then bitSym oracles b
                else s.tape (stackTape oracles out) x := by
            funext x
            have hpos1 : s1.position (stackTape oracles out) = s.position (stackTape oracles out) + 1 := by
              dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
            simp [s2, hpos1, htp1]
          rw [hpos, htp]
          have hrev : nextSub.emitted.reverse ++ origOut = b :: (subSnap.emitted.reverse ++ origOut) := by
            simp [nextSub]
          rw [hrev]
          exact hout.push b
        have hs2_inv : ∀ j : Fin ((oracles o).t + 1),
            s2.position (oracleTape K oracles o j) = nextSub.position j ∧
            OracleTapeInv oracles o (min (L j) (subSnap.position j)) (max (R j) (subSnap.position j))
              (s2.tape (oracleTape K oracles o j)) (nextSub.tape j) ∧
            min (L j) (subSnap.position j) - 1 ≤ nextSub.position j ∧
            nextSub.position j ≤ max (R j) (subSnap.position j) + 1 ∧
            (max (R j) (subSnap.position j) - min (L j) (subSnap.position j)).toNat ≤ B + 1 := by
          intro j
          obtain ⟨hp, hi, hpL, hpR, hB⟩ := hinv j
          have hne : oracleTape K oracles o j ≠ stackTape oracles out :=
            (stackTape_ne_oracleTape (K := K) oracles out o j).symm
          have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
              (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
            simp [oracleTape]; omega
          have hj_eq : (⟨(oracleTape K oracles o j).val - oracleOff K oracles o, by omega⟩ : Fin ((oracles o).t + 1)) = j := by
            ext; simp [oracleTape]
          have hsd : ((sd j).val : Int) ≤ 2 := by have := (sd j).isLt; omega
          have hsd0 : (0 : Int) ≤ ((sd j).val : Int) := by omega
          refine ⟨?_, ?_, ?_, ?_, by omega⟩
          · simp [s2, s1, stayDir, Function.update_of_ne hne, dStep, hin, hj_eq, hp, nextSub]
          · have htp : s2.tape (oracleTape K oracles o j) =
                fun x => if subSnap.position j = x then
                  encO oracles o (match decO oracles o (s.tape (oracleTape K oracles o j) (subSnap.position j)) with
                    | some (orig, _) => orig | none => false) (sw j)
                else s.tape (oracleTape K oracles o j) x := by
              funext x
              simp only [s2, Function.update_of_ne hne]
              have : (if s1.position (oracleTape K oracles o j) = x then
                  s1.tape (oracleTape K oracles o j) (s1.position (oracleTape K oracles o j))
                else s1.tape (oracleTape K oracles o j) x) = s1.tape (oracleTape K oracles o j) x := by
                split_ifs with h <;> [subst h; rfl]; rfl
              rw [this]
              simp [s1, wStep, hin, hj_eq, hp]
            rw [htp]
            exact hi.write ⟨hpL, hpR⟩ (sw j)
          · dsimp [nextSub]; omega
          · dsimp [nextSub]; omega
        obtain ⟨k3, hk3, s', hr3, hsc, hse, hsout, hsother, hL', hR', horig', hinv'⟩ :=
          ih (B + 1) nextSub (fun j => min (L j) (subSnap.position j))
            (fun j => max (R j) (subSnap.position j)) s2 hrun rfl hs2_out hs2_inv
        refine ⟨2 + k3, by omega, s', (hr1.trans hr2).trans hr3, hsc, by simpa [s2, s1] using hse, hsout, ?_,
          hL', hR', horig', fun j => ?_⟩
        · intro tIdx hto1 hto2
          have h1 := hsother tIdx hto1 hto2
          have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
            intro ⟨h1, h2⟩
            exact hto2 ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
          have hps : s2.position tIdx = s.position tIdx := by
            simp [s2, s1, stayDir, Function.update_of_ne hto1, dStep, hnot]
          have hts : s2.tape tIdx = s.tape tIdx := by
            funext x
            simp only [s2, Function.update_of_ne hto1]
            rw [ite_self_tape]
            dsimp only [s1]; simp only [wStep, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
          rw [hps, hts] at h1; exact h1
        · obtain ⟨a, b, c, d⟩ := hinv' j
          exact ⟨a, b, c, by omega⟩

-- Cost of one oracle call
def callCost (oracles : Fin 2 → Machine) (co do_ : Fin 2 → Nat) (o : Fin 2) (len : Nat) : Nat :=
  1 + (2 * len + 3) + (2 * budget (co o) (do_ o) len + 1) +
    ((oracles o).t + 1) * (3 * (len + budget (co o) (do_ o) len) + 5)

-- Simulate one StackMachine step
lemma smStep_reaches (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    (q q' : Q) (op : StackOp K) (st : StackState K)
    (hstep : sm.step q (tops st.stk) = some (q', op))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hinv : SMInv oracles q st s) :
    ∃ k ≤ stackOpCost (callCost oracles co do_) op st,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      SMInv oracles q' (applyStackOp f op st) s' := by
  rcases hinv with ⟨hctrl, hemit, hstacks, hclean⟩
  have htops : (fun i : Fin K => symToBit (s.tape (stackTape oracles i) (s.position (stackTape oracles i)))) =
      tops st.stk := by
    funext i; exact (hstacks i).head_sym
  cases op with
  | nop =>
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.sm q', fun i => s.tape i (s.position i), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
    · intro i
      dsimp only
      have hpos : s.position (stackTape oracles i) + ((stayDir (stackTape oracles i)).val : Int) - 1 =
          s.position (stackTape oracles i) := by simp [stayDir]
      have htp : (fun x => if s.position (stackTape oracles i) = x then
          s.tape (stackTape oracles i) (s.position (stackTape oracles i)) else s.tape (stackTape oracles i) x) =
          s.tape (stackTape oracles i) := by funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; exact hstacks i
    · intro o j
      refine ⟨by simp [stayDir, (hclean o j).1], fun x => ?_⟩
      dsimp only; rw [ite_self_tape]; exact (hclean o j).2 x
  | emit b =>
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.sm q', fun i => s.tape i (s.position i), stayDir, some b) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
    · intro i
      dsimp only
      have hpos : s.position (stackTape oracles i) + ((stayDir (stackTape oracles i)).val : Int) - 1 =
          s.position (stackTape oracles i) := by simp [stayDir]
      have htp : (fun x => if s.position (stackTape oracles i) = x then
          s.tape (stackTape oracles i) (s.position (stackTape oracles i)) else s.tape (stackTape oracles i) x) =
          s.tape (stackTape oracles i) := by funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; exact hstacks i
    · intro o j
      refine ⟨by simp [stayDir, (hclean o j).1], fun x => ?_⟩
      dsimp only; rw [ite_self_tape]; exact (hclean o j).2 x
  | push i b =>
    have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
        some (.pushW q' i b, fun j => s.tape j (s.position j),
          Function.update stayDir (stackTape oracles i) 2, none) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .pushW q' i b
        position := fun j => s.position j + ((Function.update stayDir (stackTape oracles i) 2 j).val : Int) - 1
        tape := fun j x => if s.position j = x then s.tape j (s.position j) else s.tape j x
        emitted := s.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun j => s1.tape j (s1.position j)) =
        some (.sm q',
          Function.update (fun j => s1.tape j (s1.position j)) (stackTape oracles i) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    refine ⟨2, le_rfl, _, hr1.trans hr2, rfl, by simp [s1, hemit, applyStackOp], ?_, ?_⟩
    · intro i'
      by_cases hi : i' = i
      · subst hi
        have hpos : s1.position (stackTape oracles i') + ((stayDir (stackTape oracles i')).val : Int) - 1 =
            s.position (stackTape oracles i') + 1 := by
          dsimp only [s1]; rw [Function.update_self, int_add_fin3_two]; exact int_add_fin3_one _
        have htp1 : s1.tape (stackTape oracles i') = s.tape (stackTape oracles i') := by
          funext x; dsimp only [s1]; exact ite_self_tape _ _ _
        have htp : (fun x => if s1.position (stackTape oracles i') = x then bitSym oracles b
            else s1.tape (stackTape oracles i') x) =
            fun x => if s.position (stackTape oracles i') + 1 = x then bitSym oracles b
              else s.tape (stackTape oracles i') x := by
          funext x
          have hp1 : s1.position (stackTape oracles i') = s.position (stackTape oracles i') + 1 := by
            dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
          rw [hp1, htp1]
        dsimp only
        simp only [applyStackOp, Function.update_self, hpos, htp]
        exact (hstacks i').push b
      · have hne : stackTape oracles i' ≠ stackTape oracles i := fun e => hi (stackTape_inj oracles e)
        have hpos : s1.position (stackTape oracles i') + ((stayDir (stackTape oracles i')).val : Int) - 1 =
            s.position (stackTape oracles i') := by simp [s1, stayDir, hne]
        have htp : (fun x => if s1.position (stackTape oracles i') = x then
            Function.update (fun j => s1.tape j (s1.position j)) (stackTape oracles i) (bitSym oracles b)
              (stackTape oracles i')
            else s1.tape (stackTape oracles i') x) = s.tape (stackTape oracles i') := by
          funext x; simp only [Function.update_of_ne hne]
          have : (if s1.position (stackTape oracles i') = x then
              s1.tape (stackTape oracles i') (s1.position (stackTape oracles i'))
            else s1.tape (stackTape oracles i') x) = s1.tape (stackTape oracles i') x := by
            split_ifs with h <;> [subst h; rfl]; rfl
          rw [this]; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
        simp only [applyStackOp, Function.update_of_ne hi, hpos, htp]
        exact hstacks i'
    · intro o j
      have hne : oracleTape K oracles o j ≠ stackTape oracles i :=
        (stackTape_ne_oracleTape (K := K) oracles i o j).symm
      refine ⟨by simp [s1, stayDir, hne, (hclean o j).1], fun x => ?_⟩
      simp only [Function.update_of_ne hne]
      have : (if s1.position (oracleTape K oracles o j) = x then
          s1.tape (oracleTape K oracles o j) (s1.position (oracleTape K oracles o j))
        else s1.tape (oracleTape K oracles o j) x) = s1.tape (oracleTape K oracles o j) x := by
        split_ifs with h <;> [subst h; rfl]; rfl
      rw [this]; dsimp [s1]; split_ifs <;> simp [(hclean o j).2]
  | pop i =>
    cases hw : st.stk i with
    | nil =>
      have hz : (s.tape (stackTape oracles i) (s.position (stackTape oracles i))).val = 0 :=
        (hstacks i).val_zero_iff.mpr hw
      have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
          some (.sm q', fun j => s.tape j (s.position j), stayDir, none) := by
        simp [compileSM, compileSMStep, hctrl, htops, hstep, hz]
      refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
      · intro i'
        dsimp only
        have hpos : s.position (stackTape oracles i') + ((stayDir (stackTape oracles i')).val : Int) - 1 =
            s.position (stackTape oracles i') := by simp [stayDir]
        have htp : (fun x => if s.position (stackTape oracles i') = x then
            s.tape (stackTape oracles i') (s.position (stackTape oracles i'))
            else s.tape (stackTape oracles i') x) = s.tape (stackTape oracles i') := by
          funext x; exact ite_self_tape _ _ _
        rw [hpos, htp]
        by_cases hi : i' = i
        · subst hi; simp [applyStackOp, hw]; exact hw ▸ hstacks i'
        · simp [applyStackOp, hi]; exact hstacks i'
      · intro o j
        refine ⟨by simp [stayDir, (hclean o j).1], fun x => ?_⟩
        dsimp only; rw [ite_self_tape]; exact (hclean o j).2 x
    | cons b rest =>
      have hnz : (s.tape (stackTape oracles i) (s.position (stackTape oracles i))).val ≠ 0 := by
        intro hz; exact List.cons_ne_nil b rest (hw ▸ (hstacks i).val_zero_iff.mp hz)
      have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
          some (.sm q',
            Function.update (fun j => s.tape j (s.position j)) (stackTape oracles i) 0,
            Function.update stayDir (stackTape oracles i) 0, none) := by
        simp [compileSM, compileSMStep, hctrl, htops, hstep, hnz]
      refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
      · intro i'
        dsimp only
        by_cases hi : i' = i
        · subst hi
          simp only [applyStackOp, Function.update_self, hw, List.tail_cons]
          rw [int_add_fin3_zero]
          exact (hw ▸ hstacks i').pop
        · have hne : stackTape oracles i' ≠ stackTape oracles i := fun e => hi (stackTape_inj oracles e)
          have hpos : s.position (stackTape oracles i') +
              ((Function.update stayDir (stackTape oracles i) 0 (stackTape oracles i')).val : Int) - 1 =
              s.position (stackTape oracles i') := by simp [hne, stayDir]
          have htp : (fun x => if s.position (stackTape oracles i') = x then
              Function.update (fun j => s.tape j (s.position j)) (stackTape oracles i) 0 (stackTape oracles i')
              else s.tape (stackTape oracles i') x) = s.tape (stackTape oracles i') := by
            funext x; simp only [Function.update_of_ne hne]; split_ifs with h <;> [subst h; rfl]; rfl
          simp only [applyStackOp, Function.update_of_ne hi, hpos, htp]
          exact hstacks i'
      · intro o j
        have hne : oracleTape K oracles o j ≠ stackTape oracles i :=
          (stackTape_ne_oracleTape (K := K) oracles i o j).symm
        refine ⟨by simp [stayDir, hne, (hclean o j).1], fun x => ?_⟩
        simp only [Function.update_of_ne hne]; split_ifs <;> simp [(hclean o j).2]
  | call o inp out =>
    -- Step 1: enter oLoad0
    have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
        some (.oLoad0 o q' inp out, fun j => s.tape j (s.position j), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoad0 o q' inp out
        position := fun j => s.position j + ((stayDir j).val : Int) - 1
        tape := fun j x => if s.position j = x then s.tape j (s.position j) else s.tape j x
        emitted := s.emitted ++ Option.toList none }
    have hs1_pos : s1.position = s.position := by funext j; simp [s1, stayDir]
    have hs1_tape : s1.tape = s.tape := by funext j x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    -- Step 2: oLoad
    obtain ⟨k2, hk2, s2, hr2, hs2c, hs2e, hs2inp, hs2other, hs2o⟩ :=
      oLoad_reaches hK oracles sm o q' inp out (st.stk inp) s1 rfl
        (by rw [hs1_pos, hs1_tape]; exact hstacks inp)
        (by rw [hs1_pos, hs1_tape]; exact hclean o)
    -- Step 3: oRun
    let st1 := Function.update st.stk inp []
    have hs2_out : StackTapeInv oracles ((startState (oracles o) (st.stk inp)).emitted.reverse ++ st1 out)
        (s2.position (stackTape oracles out)) (s2.tape (stackTape oracles out)) := by
      simp only [startState, List.reverse_nil, List.nil_append, st1]
      by_cases hoi : out = inp
      · subst hoi; simp [hs2inp]
      · simp only [Function.update_of_ne hoi]
        have h := hs2other (stackTape oracles out) (fun e => hoi (stackTape_inj oracles e))
          (stackTape_ne_oracleTape (K := K) oracles out o)
        rw [h.1, h.2, hs1_pos, hs1_tape]
        exact hstacks out
    choose R0 hR0 using fun j => (hs2o j).2
    have hs2_oinv : ∀ j : Fin ((oracles o).t + 1),
        s2.position (oracleTape K oracles o j) = (startState (oracles o) (st.stk inp)).position j ∧
        OracleTapeInv oracles o 0 (R0 j) (s2.tape (oracleTape K oracles o j))
          ((startState (oracles o) (st.stk inp)).tape j) ∧
        (0 : Int) - 1 ≤ (startState (oracles o) (st.stk inp)).position j ∧
        (startState (oracles o) (st.stk inp)).position j ≤ R0 j + 1 ∧
        (R0 j - 0).toNat ≤ (st.stk inp).length := by
      intro j
      obtain ⟨h0, hle, hinvj⟩ := hR0 j
      refine ⟨(hs2o j).1, hinvj, by simp [startState], by simp [startState]; omega, by omega⟩
    obtain ⟨k3, hk3, s3, hr3, hs3c, hs3e, hs3out, hs3other, L', R', orig', hs3o⟩ :=
      oRun_reaches hK oracles sm o q' out (budget (co o) (do_ o) (st.stk inp).length)
        (st.stk inp).length (st1 out) (f o (st.stk inp))
        (startState (oracles o) (st.stk inp)) (fun _ => 0) R0 s2
        (horacles o (st.stk inp)) hs2c hs2_out hs2_oinv
    -- Step 4: oCleanAll
    obtain ⟨k4, hk4, s4, hr4, hs4c, hs4e, hs4clean, hs4other⟩ :=
      oCleanAll_reaches hK oracles sm o q' ((st.stk inp).length + budget (co o) (do_ o) (st.stk inp).length)
        L' R' orig' 0 (Nat.succ_pos _) s3 hs3c (fun j hj => by omega) (fun j _ => hs3o j)
    refine ⟨1 + k2 + k3 + k4, ?_, s4, ((hr1.trans hr2).trans hr3).trans hr4, hs4c, ?_, ?_, ?_⟩
    · simp only [stackOpCost, callCost]; simp only [Nat.sub_zero] at hk4; omega
    · simp [applyStackOp, hs4e, hs3e, hs2e, s1, hemit]
    · intro i
      have h4 := hs4other (stackTape oracles i) (stackTape_ne_oracleTape (K := K) oracles i o)
      rw [h4.1, h4.2]
      by_cases hi_out : i = out
      · subst hi_out
        simpa [applyStackOp, st1] using hs3out
      · have h3 := hs3other (stackTape oracles i) (fun e => hi_out (stackTape_inj oracles e))
          (stackTape_ne_oracleTape (K := K) oracles i o)
        rw [h3.1, h3.2]
        by_cases hi_inp : i = inp
        · subst hi_inp
          simpa [applyStackOp, st1, Function.update_of_ne hi_out] using hs2inp
        · have h2 := hs2other (stackTape oracles i) (fun e => hi_inp (stackTape_inj oracles e))
            (stackTape_ne_oracleTape (K := K) oracles i o)
          rw [h2.1, h2.2, hs1_pos, hs1_tape]
          simpa [applyStackOp, st1, Function.update_of_ne hi_out, Function.update_of_ne hi_inp] using hstacks i
    · intro o'
      by_cases ho' : o' = o
      · subst ho'; exact hs4clean
      · intro j
        have hneo : ∀ j', oracleTape K oracles o' j ≠ oracleTape K oracles o j' := by
          intro j' e; exact ho' (oracleTape_inj (K := K) oracles e).1
        have h4 := hs4other (oracleTape K oracles o' j) hneo
        have h3 := hs3other (oracleTape K oracles o' j) (stackTape_ne_oracleTape (K := K) oracles out o' j).symm hneo
        have h2 := hs2other (oracleTape K oracles o' j) (stackTape_ne_oracleTape (K := K) oracles inp o' j).symm hneo
        rw [h4.1, h4.2, h3.1, h3.2, h2.1, h2.2, hs1_pos, hs1_tape]
        exact hclean o' j

-- Init phase: moves input x from tape 0 (cells 0..n-1) to stack 0 (cells 1..n, head at n)
lemma initRev_reaches (sm : StackMachine Q K) (u v : Bits)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .initRev)
    (ht0 : StackTapeInv oracles v (s.position (stackTape oracles ⟨0, by omega⟩))
      (s.tape (stackTape oracles ⟨0, by omega⟩)))
    (ht1 : StackTapeInv oracles u (s.position (stackTape oracles ⟨1, by omega⟩))
      (s.tape (stackTape oracles ⟨1, by omega⟩))) :
    ∃ k ≤ 2 * u.length + 1,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .sm sm.init ∧
      s'.emitted = s.emitted ∧
      StackTapeInv oracles (u.reverse ++ v) (s'.position (stackTape oracles ⟨0, by omega⟩))
        (s'.tape (stackTape oracles ⟨0, by omega⟩)) ∧
      StackTapeInv oracles [] (s'.position (stackTape oracles ⟨1, by omega⟩))
        (s'.tape (stackTape oracles ⟨1, by omega⟩)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles ⟨0, by omega⟩ → tIdx ≠ stackTape oracles ⟨1, by omega⟩ →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) := by
  have h01 : stackTape oracles (⟨0, by omega⟩ : Fin K) ≠ stackTape oracles ⟨1, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp [stackTape] at this
  induction u generalizing v s with
  | nil =>
    have hhead : symToBit (s.tape (stackTape oracles ⟨1, by omega⟩)
        (s.position (stackTape oracles ⟨1, by omega⟩))) = none := ht1.head_sym
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.sm sm.init, fun i => s.tape i (s.position i), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    refine ⟨1, by simp, _, TReaches.single hs1, rfl, by simp, ?_, ?_, ?_⟩
    · dsimp only
      have hpos : s.position (stackTape oracles ⟨0, by omega⟩) +
          ((stayDir (stackTape oracles (⟨0, by omega⟩ : Fin K))).val : Int) - 1 =
          s.position (stackTape oracles ⟨0, by omega⟩) := int_add_fin3_one _
      have htp : (fun x => if s.position (stackTape oracles ⟨0, by omega⟩) = x then
          s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩))
          else s.tape (stackTape oracles ⟨0, by omega⟩) x) = s.tape (stackTape oracles ⟨0, by omega⟩) := by
        funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; simpa using ht0
    · dsimp only
      have hpos : s.position (stackTape oracles ⟨1, by omega⟩) +
          ((stayDir (stackTape oracles (⟨1, by omega⟩ : Fin K))).val : Int) - 1 =
          s.position (stackTape oracles ⟨1, by omega⟩) := int_add_fin3_one _
      have htp : (fun x => if s.position (stackTape oracles ⟨1, by omega⟩) = x then
          s.tape (stackTape oracles ⟨1, by omega⟩) (s.position (stackTape oracles ⟨1, by omega⟩))
          else s.tape (stackTape oracles ⟨1, by omega⟩) x) = s.tape (stackTape oracles ⟨1, by omega⟩) := by
        funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; exact ht1
    · intro tIdx _ _
      refine ⟨by simp [stayDir], ?_⟩
      funext x; dsimp only; exact ite_self_tape _ _ _
  | cons b rest ih =>
    have hhead : symToBit (s.tape (stackTape oracles ⟨1, by omega⟩)
        (s.position (stackTape oracles ⟨1, by omega⟩))) = some b := ht1.head_sym
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRevW b,
          Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨1, by omega⟩) 0,
          Function.update (Function.update stayDir (stackTape oracles ⟨1, by omega⟩) 0)
            (stackTape oracles ⟨0, by omega⟩) 2, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRevW b
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles ⟨1, by omega⟩) 0)
            (stackTape oracles ⟨0, by omega⟩) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨1, by omega⟩) 0 i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.initRev,
          Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨0, by omega⟩) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRev
        position := fun i => s1.position i + ((stayDir i).val : Int) - 1
        tape := fun i x => if s1.position i = x then
            Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨0, by omega⟩) (bitSym oracles b) i
          else s1.tape i x
        emitted := s1.emitted ++ Option.toList none }
    have hs2_t0 : StackTapeInv oracles (b :: v) (s2.position (stackTape oracles ⟨0, by omega⟩))
        (s2.tape (stackTape oracles ⟨0, by omega⟩)) := by
      have hp1 : s1.position (stackTape oracles ⟨0, by omega⟩) = s.position (stackTape oracles ⟨0, by omega⟩) + 1 := by
        dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
      have hpos : s2.position (stackTape oracles ⟨0, by omega⟩) = s.position (stackTape oracles ⟨0, by omega⟩) + 1 := by
        dsimp only [s2]; rw [hp1]; exact int_add_fin3_one _
      have htp1 : s1.tape (stackTape oracles ⟨0, by omega⟩) = s.tape (stackTape oracles ⟨0, by omega⟩) := by
        funext x; dsimp only [s1]; rw [Function.update_of_ne h01]; exact ite_self_tape _ _ _
      have htp : s2.tape (stackTape oracles ⟨0, by omega⟩) =
          fun x => if s.position (stackTape oracles ⟨0, by omega⟩) + 1 = x then bitSym oracles b
            else s.tape (stackTape oracles ⟨0, by omega⟩) x := by
        funext x; simp [s2, hp1, htp1]
      rw [hpos, htp]; exact ht0.push b
    have hs2_t1 : StackTapeInv oracles rest (s2.position (stackTape oracles ⟨1, by omega⟩))
        (s2.tape (stackTape oracles ⟨1, by omega⟩)) := by
      have hpos : s2.position (stackTape oracles ⟨1, by omega⟩) = s.position (stackTape oracles ⟨1, by omega⟩) - 1 := by
        dsimp only [s2, s1]; rw [Function.update_of_ne h01.symm, Function.update_self, int_add_fin3_zero]; exact int_add_fin3_one _
      have htp : s2.tape (stackTape oracles ⟨1, by omega⟩) =
          fun x => if s.position (stackTape oracles ⟨1, by omega⟩) = x then 0
            else s.tape (stackTape oracles ⟨1, by omega⟩) x := by
        funext x; simp only [s2, Function.update_of_ne h01.symm]
        have : (if s1.position (stackTape oracles ⟨1, by omega⟩) = x then
            s1.tape (stackTape oracles ⟨1, by omega⟩) (s1.position (stackTape oracles ⟨1, by omega⟩))
          else s1.tape (stackTape oracles ⟨1, by omega⟩) x) = s1.tape (stackTape oracles ⟨1, by omega⟩) x := by
          split_ifs with h <;> [subst h; rfl]; rfl
        rw [this]; simp [s1]
      rw [hpos, htp]; exact ht1.pop
    obtain ⟨k3, hk3, s', hr3, hsc, hse, hst0, hst1, hsother⟩ := ih (b :: v) s2 rfl hs2_t0 hs2_t1
    refine ⟨2 + k3, by simp; omega, s', (hr1.trans hr2).trans hr3, hsc, by simpa [s2, s1] using hse,
      by simpa [List.reverse_cons, List.append_assoc] using hst0, hst1, ?_⟩
    intro tIdx hne0 hne1
    have h := hsother tIdx hne0 hne1
    have hps : s2.position tIdx = s.position tIdx := by simp [s2, s1, stayDir, hne0, hne1]
    have hts : s2.tape tIdx = s.tape tIdx := by
      funext x; simp only [s2, Function.update_of_ne hne0]
      have : (if s1.position tIdx = x then s1.tape tIdx (s1.position tIdx) else s1.tape tIdx x) =
          s1.tape tIdx x := by split_ifs with h <;> [subst h; rfl]; rfl
      rw [this]; simp only [s1, Function.update_of_ne hne1]; split_ifs with h <;> [subst h; rfl]; rfl
    rw [hps, hts] at h; exact h

lemma initRet_reaches (sm : StackMachine Q K)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .initRet)
    (hp0 : 0 ≤ s.position (stackTape oracles ⟨0, by omega⟩))
    (htp0 : s.tape (stackTape oracles ⟨0, by omega⟩) = fun x => if x = 0 then markSym oracles else 0) :
    ∃ k ≤ (s.position (stackTape oracles ⟨0, by omega⟩)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .initRev
        position := Function.update s.position (stackTape oracles ⟨0, by omega⟩) 0
        tape := Function.update s.tape (stackTape oracles ⟨0, by omega⟩) (fun _ => 0) } := by
  set n := (s.position (stackTape oracles ⟨0, by omega⟩)).toNat with hn
  have hpeq : s.position (stackTape oracles ⟨0, by omega⟩) = n := by omega
  clear_value n; clear hn
  induction n generalizing s with
  | zero =>
    have hpz : s.position (stackTape oracles ⟨0, by omega⟩) = 0 := by omega
    have hmk : s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩)) =
        markSym oracles := by rw [htp0, hpz]; simp
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRev,
          Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨0, by omega⟩) 0,
          stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hmk]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = stackTape oracles ⟨0, by omega⟩
      · subst hi; simp [hpz, stayDir]
      · simp [hi, stayDir]
    · funext i x
      by_cases hi : i = stackTape oracles ⟨0, by omega⟩
      · subst hi; simp only [Function.update_self, hpz]
        split_ifs with hx
        · rfl
        · rw [htp0]; simp [Ne.symm hx]
      · simp only [Function.update_of_ne hi]; split_ifs with h <;> [subst h; rfl]; rfl
  | succ m ih =>
    have hpne : s.position (stackTape oracles ⟨0, by omega⟩) ≠ 0 := by omega
    have hmk : s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩)) ≠
        markSym oracles := by
      rw [htp0]; simp only [hpne, ↓reduceIte]
      intro e; have := congrArg Fin.val e; simp [markSym] at this
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRet, fun i => s.tape i (s.position i),
          Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hmk]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRet
        position := fun i => s.position i +
          ((Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (stackTape oracles ⟨0, by omega⟩) m := by
      funext i; dsimp [s1]
      by_cases hi : i = stackTape oracles ⟨0, by omega⟩
      · subst hi; simp; omega
      · simp [hi, stayDir]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_tape]; exact htp0) (by rw [hs1_pos, Function.update_self])
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ (by rw [hs1_tape]) (by simp [s1])⟩
    funext i
    by_cases hi : i = stackTape oracles ⟨0, by omega⟩
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma initRead_reaches (sm : StackMachine Q K) (x : Bits) (idx : Nat)
    (hidx : 1 ≤ idx) (hle : idx ≤ x.length)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .initRead)
    (hp0 : s.position (stackTape oracles ⟨0, by omega⟩) = (idx : Int))
    (htp0 : ∀ j : Int, s.tape (stackTape oracles ⟨0, by omega⟩) j =
      if j = 0 then markSym oracles
      else if (idx : Int) ≤ j then
        match x[j.toNat]? with | some b => bitSym oracles b | none => 0
      else 0)
    (ht1 : StackTapeInv oracles (x.take idx).reverse
      (s.position (stackTape oracles ⟨1, by omega⟩))
      (s.tape (stackTape oracles ⟨1, by omega⟩))) :
    ∃ k ≤ 2 * (x.length - idx) + 1,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .initRet ∧
      s'.emitted = s.emitted ∧
      s'.position (stackTape oracles ⟨0, by omega⟩) = (x.length : Int) - 1 ∧
      s'.tape (stackTape oracles ⟨0, by omega⟩) = (fun j => if j = 0 then markSym oracles else 0) ∧
      StackTapeInv oracles x.reverse
        (s'.position (stackTape oracles ⟨1, by omega⟩))
        (s'.tape (stackTape oracles ⟨1, by omega⟩)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles ⟨0, by omega⟩ → tIdx ≠ stackTape oracles ⟨1, by omega⟩ →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) := by
  have h01 : stackTape oracles (⟨0, by omega⟩ : Fin K) ≠ stackTape oracles ⟨1, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp [stackTape] at this
  set rem := x.length - idx with hrem
  have hrem_eq : x.length - idx = rem := hrem.symm
  clear_value rem; clear hrem
  induction rem generalizing idx s with
  | zero =>
    have heq : idx = x.length := by omega
    subst heq
    have hnone : x[x.length]? = none := List.getElem?_eq_none le_rfl
    have hsym : symToBit (s.tape (stackTape oracles ⟨0, by omega⟩)
        (s.position (stackTape oracles ⟨0, by omega⟩))) = none := by
      rw [htp0, hp0]
      have hne0 : (x.length : Int) ≠ 0 := by omega
      have hne_nil : x ≠ [] := by intro h; simp [h] at hidx
      simp [hne0, hnone, hne_nil, symToBit]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRet, fun i => s.tape i (s.position i),
          Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hsym]
    refine ⟨1, by simp, _, TReaches.single hs1, rfl, by simp, by simp [hp0], ?_, ?_, ?_⟩
    · dsimp only
      funext j
      have : (if s.position (stackTape oracles ⟨0, by omega⟩) = j then
          s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩))
        else s.tape (stackTape oracles ⟨0, by omega⟩) j) = s.tape (stackTape oracles ⟨0, by omega⟩) j := by
        split_ifs with h <;> [subst h; rfl]; rfl
      rw [this, htp0 j]
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte]
        split_ifs with hge
        · have hge' : x.length ≤ j.toNat := by omega
          simp [List.getElem?_eq_none hge']
        · rfl
    · dsimp only
      have hpos : s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)) +
          ((Function.update stayDir (stackTape oracles (⟨0, by omega⟩ : Fin K)) 0
            (stackTape oracles (⟨1, by omega⟩ : Fin K))).val : Int) - 1 =
          s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)) := by
        rw [Function.update_of_ne h01.symm]; simp [stayDir, int_add_fin3_one]
      have htp : (fun j => if s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)) = j then
          s.tape (stackTape oracles (⟨1, by omega⟩ : Fin K)) (s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)))
          else s.tape (stackTape oracles (⟨1, by omega⟩ : Fin K)) j) =
          s.tape (stackTape oracles (⟨1, by omega⟩ : Fin K)) := by
        funext j; split_ifs with h <;> [subst h; rfl]; rfl
      rw [hpos, htp]; simpa using ht1
    · intro tIdx hne0 _
      dsimp only
      refine ⟨by rw [Function.update_of_ne hne0]; simp [stayDir, int_add_fin3_one], ?_⟩
      funext j; split_ifs with h <;> [subst h; rfl]; rfl
  | succ m ih =>
    have hlt : idx < x.length := by omega
    set b := x[idx]
    have hsome : x[idx]? = some b := List.getElem?_eq_getElem hlt
    have hsym : symToBit (s.tape (stackTape oracles ⟨0, by omega⟩)
        (s.position (stackTape oracles ⟨0, by omega⟩))) = some b := by
      rw [htp0, hp0]
      have hne0 : idx ≠ 0 := by omega
      simp [hne0, hsome, symToBit_bitSym]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initWrite b,
          Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨0, by omega⟩) 0,
          Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2, none) := by
      simp [compileSM, compileSMStep, hctrl, hsym]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initWrite b
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2 i).val : Int) - 1
        tape := fun i j => if s.position i = j then
            Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨0, by omega⟩) 0 i
          else s.tape i j
        emitted := s.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.initRead,
          Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRead
        position := fun i => s1.position i + ((stayDir i).val : Int) - 1
        tape := fun i j => if s1.position i = j then
            Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b) i
          else s1.tape i j
        emitted := s1.emitted ++ Option.toList none }
    have hs2_p0 : s2.position (stackTape oracles ⟨0, by omega⟩) = ((idx + 1 : Nat) : Int) := by
      dsimp only [s2, s1, stayDir]; rw [Function.update_of_ne h01, Function.update_self, hp0, int_add_fin3_two, int_add_fin3_one]; omega
    have hs2_tp0 : ∀ j : Int, s2.tape (stackTape oracles ⟨0, by omega⟩) j =
        if j = 0 then markSym oracles
        else if ((idx + 1 : Nat) : Int) ≤ j then
          match x[j.toNat]? with | some b => bitSym oracles b | none => 0
        else 0 := by
      intro j
      simp only [s2, Function.update_of_ne h01]
      rw [ite_self_tape]
      simp only [s1, Function.update_self, hp0]
      by_cases hj : (idx : Int) = j
      · subst hj
        have hne0 : idx ≠ 0 := by omega
        have hnot : ¬(((idx + 1 : Nat) : Int) ≤ (idx : Int)) := by omega
        simp [hne0, hnot]
      · simp only [hj, ↓reduceIte, htp0 j]
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]
          by_cases h1 : (idx : Int) ≤ j
          · have h2 : ((idx + 1 : Nat) : Int) ≤ j := by omega
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬(((idx + 1 : Nat) : Int) ≤ j) := by omega
            simp only [h1, h2, ↓reduceIte]
    have hs2_t1 : StackTapeInv oracles (x.take (idx + 1)).reverse
        (s2.position (stackTape oracles ⟨1, by omega⟩))
        (s2.tape (stackTape oracles ⟨1, by omega⟩)) := by
      have hp1 : s1.position (stackTape oracles ⟨1, by omega⟩) = s.position (stackTape oracles ⟨1, by omega⟩) + 1 := by
        dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
      have hpos : s2.position (stackTape oracles ⟨1, by omega⟩) = s.position (stackTape oracles ⟨1, by omega⟩) + 1 := by
        dsimp only [s2]; rw [hp1]; exact int_add_fin3_one _
      have htp1 : s1.tape (stackTape oracles ⟨1, by omega⟩) = s.tape (stackTape oracles ⟨1, by omega⟩) := by
        funext j; dsimp only [s1]; rw [Function.update_of_ne h01.symm]; exact ite_self_tape _ _ _
      have htp : s2.tape (stackTape oracles ⟨1, by omega⟩) =
          fun j => if s.position (stackTape oracles ⟨1, by omega⟩) + 1 = j then bitSym oracles b
            else s.tape (stackTape oracles ⟨1, by omega⟩) j := by
        funext j; simp [s2, hp1, htp1]
      rw [hpos, htp]
      have htake : (x.take (idx + 1)).reverse = b :: (x.take idx).reverse := by
        rw [List.take_succ, hsome]; simp
      rw [htake]
      exact ht1.push b
    obtain ⟨k3, hk3, s', hr3, hsc, hse, hsp0, hstp0, hst1, hsother⟩ :=
      ih (idx + 1) (by omega) (by omega) s2 rfl hs2_p0 hs2_tp0 hs2_t1 (by omega) (by omega)
    refine ⟨2 + k3, by omega, s', (hr1.trans hr2).trans hr3, hsc, by simpa [s2, s1] using hse,
      hsp0, hstp0, hst1, ?_⟩
    intro tIdx hne0 hne1
    have h := hsother tIdx hne0 hne1
    have hps : s2.position tIdx = s.position tIdx := by
      have hp1 : s1.position tIdx = s.position tIdx := by
        dsimp only [s1]; rw [Function.update_of_ne hne1, Function.update_of_ne hne0]; exact int_add_fin3_one _
      dsimp only [s2]; rw [hp1]; exact int_add_fin3_one _
    have hts : s2.tape tIdx = s.tape tIdx := by
      funext j; dsimp only [s2]; rw [Function.update_of_ne hne1, ite_self_tape]
      dsimp only [s1]; rw [Function.update_of_ne hne0]; exact ite_self_tape _ _ _
    rw [hps, hts] at h; exact h

lemma init_reaches (sm : StackMachine Q K) (x : Bits) :
    ∃ k ≤ 5 * x.length + 4,
    ∃ s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k (tStart (compileSM hK oracles sm) x) s ∧
      SMInv oracles sm.init (initStackState K hK x) s := by
  have h01 : stackTape oracles (⟨0, by omega⟩ : Fin K) ≠ stackTape oracles ⟨1, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp [stackTape] at this
  cases x with
  | nil =>
    have hsym : symToBit ((tStart (compileSM hK oracles sm) []).tape (stackTape oracles ⟨0, by omega⟩)
        ((tStart (compileSM hK oracles sm) []).position (stackTape oracles ⟨0, by omega⟩))) = none := by
      simp [tStart, stackTape, symToBit]
    have hs1 : (compileSM hK oracles sm).step (tStart (compileSM hK oracles sm) []).control
        (fun i => (tStart (compileSM hK oracles sm) []).tape i ((tStart (compileSM hK oracles sm) []).position i)) =
        some (.sm sm.init, fun i => (tStart (compileSM hK oracles sm) []).tape i
          ((tStart (compileSM hK oracles sm) []).position i), stayDir, none) := by
      dsimp only [compileSM, compileSMStep, tStart]; simp [stackTape, symToBit]
    refine ⟨1, by simp, _, TReaches.single hs1, rfl, by simp [tStart, initStackState], ?_, ?_⟩
    · intro i
      dsimp only
      have hpos : (tStart (compileSM hK oracles sm) []).position (stackTape oracles i) +
          ((stayDir (stackTape oracles i)).val : Int) - 1 = 0 := by simp [tStart, stayDir]
      have htp : (fun j => if (tStart (compileSM hK oracles sm) []).position (stackTape oracles i) = j then
          (tStart (compileSM hK oracles sm) []).tape (stackTape oracles i)
            ((tStart (compileSM hK oracles sm) []).position (stackTape oracles i))
          else (tStart (compileSM hK oracles sm) []).tape (stackTape oracles i) j) = fun _ => 0 := by
        funext j; simp [tStart]
      rw [hpos, htp]; simp only [initStackState, ite_self]; exact StackTapeInv.empty oracles
    · intro o j
      refine ⟨by simp [tStart, stayDir], fun y => ?_⟩
      have hnz : (oracleTape K oracles o j).val ≠ 0 := by
        simp only [oracleTape, oracleOff]; fin_cases o <;> simp <;> omega
      simp [tStart, hnz]
  | cons b rest =>
    have hsym : symToBit ((tStart (compileSM hK oracles sm) (b :: rest)).tape (stackTape oracles ⟨0, by omega⟩)
        ((tStart (compileSM hK oracles sm) (b :: rest)).position (stackTape oracles ⟨0, by omega⟩))) = some b := by
      simp only [tStart, stackTape, le_refl, and_self, ↓reduceIte, Int.toNat_zero, List.getElem?_cons_zero]
      cases b
      · simp [symToBit]
      · have h2 : ((2 : Fin (totalB oracles + 3)).val) = 2 := by
          change 2 % (totalB oracles + 3) = 2
          exact Nat.mod_eq_of_lt (by unfold totalB; omega)
        simp only [symToBit]; rw [h2]; simp
    have hs1 : (compileSM hK oracles sm).step (tStart (compileSM hK oracles sm) (b :: rest)).control
        (fun i => (tStart (compileSM hK oracles sm) (b :: rest)).tape i
          ((tStart (compileSM hK oracles sm) (b :: rest)).position i)) =
        some (.initWrite b,
          Function.update (fun i => (tStart (compileSM hK oracles sm) (b :: rest)).tape i
            ((tStart (compileSM hK oracles sm) (b :: rest)).position i))
            (stackTape oracles ⟨0, by omega⟩) (markSym oracles),
          Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2, none) := by
      dsimp only [compileSM, compileSMStep]
      change (match symToBit ((tStart (compileSM hK oracles sm) (b :: rest)).tape (stackTape oracles ⟨0, by omega⟩)
          ((tStart (compileSM hK oracles sm) (b :: rest)).position (stackTape oracles ⟨0, by omega⟩))) with
        | none => _ | some b => _) = _
      rw [hsym]
    have hr1 := TReaches.single hs1
    set s0 := tStart (compileSM hK oracles sm) (b :: rest)
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initWrite b
        position := fun i => s0.position i +
          ((Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2 i).val : Int) - 1
        tape := fun i j => if s0.position i = j then
            Function.update (fun i => s0.tape i (s0.position i))
              (stackTape oracles ⟨0, by omega⟩) (markSym oracles) i
          else s0.tape i j
        emitted := s0.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.initRead,
          Function.update (fun i => s1.tape i (s1.position i))
            (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRead
        position := fun i => s1.position i + ((stayDir i).val : Int) - 1
        tape := fun i j => if s1.position i = j then
            Function.update (fun i => s1.tape i (s1.position i))
              (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b) i
          else s1.tape i j
        emitted := s1.emitted ++ Option.toList none }
    have hs2_p0 : s2.position (stackTape oracles ⟨0, by omega⟩) = ((1 : Nat) : Int) := by
      dsimp only [s2, s1, s0, tStart, stayDir]; rw [Function.update_of_ne h01, Function.update_self, int_add_fin3_two, int_add_fin3_one]; rfl
    have hs2_tp0 : ∀ j : Int, s2.tape (stackTape oracles ⟨0, by omega⟩) j =
        if j = 0 then markSym oracles
        else if ((1 : Nat) : Int) ≤ j then
          match (b :: rest)[j.toNat]? with | some bit => bitSym oracles bit | none => 0
        else 0 := by
      intro j
      simp only [s2, Function.update_of_ne h01]
      rw [ite_self_tape]
      simp only [s1, s0, tStart, stackTape, Function.update_self]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp only [hj0, Ne.symm hj0, ↓reduceIte, true_and, Nat.cast_one]
        by_cases h1 : (1 : Int) ≤ j
        · have h0 : 0 ≤ j := by omega
          simp only [h1, h0, ↓reduceIte]
          cases (b :: rest)[j.toNat]? with
          | none => rfl
          | some bit => cases bit <;> rfl
        · have h0 : ¬(0 ≤ j) := by omega
          simp only [h1, h0, ↓reduceIte]
    have hs2_t1 : StackTapeInv oracles ((b :: rest).take 1).reverse
        (s2.position (stackTape oracles ⟨1, by omega⟩))
        (s2.tape (stackTape oracles ⟨1, by omega⟩)) := by
      have hp1 : s1.position (stackTape oracles ⟨1, by omega⟩) = 1 := by
        dsimp only [s1, s0, tStart]; rw [Function.update_self]; exact int_add_fin3_two 0
      have hpos : s2.position (stackTape oracles ⟨1, by omega⟩) = 1 := by
        dsimp only [s2]; rw [hp1]; exact int_add_fin3_one 1
      have htp1 : s1.tape (stackTape oracles ⟨1, by omega⟩) = fun _ => 0 := by
        funext j; simp [s1, s0, tStart, stackTape, h01.symm]
      have htp : s2.tape (stackTape oracles ⟨1, by omega⟩) =
          fun j => if (0 : Int) + 1 = j then bitSym oracles b else 0 := by
        funext j; simp [s2, hp1, htp1]
      rw [hpos, htp]
      simpa using (StackTapeInv.empty oracles).push b
    obtain ⟨k3, hk3, s3, hr3, hs3c, hs3e, hs3p0, hs3tp0, hs3t1, hs3other⟩ :=
      initRead_reaches hK oracles sm (b :: rest) 1 le_rfl (by simp) s2 rfl hs2_p0 hs2_tp0 hs2_t1
    obtain ⟨k4, hk4, hr4⟩ := initRet_reaches hK oracles sm s3 hs3c (by simp [hs3p0]) hs3tp0
    set s4 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s3 with
        control := .initRev
        position := Function.update s3.position (stackTape oracles ⟨0, by omega⟩) 0
        tape := Function.update s3.tape (stackTape oracles ⟨0, by omega⟩) (fun _ => 0) }
    obtain ⟨k5, hk5, s5, hr5, hs5c, hs5e, hs5t0, hs5t1, hs5other⟩ :=
      initRev_reaches hK oracles sm (b :: rest).reverse [] s4 rfl
        (by simp [s4]; exact StackTapeInv.empty oracles)
        (by simp only [s4, Function.update_of_ne h01.symm]; exact hs3t1)
    have hk4' : k4 ≤ rest.length + 1 := by simp [hs3p0] at hk4; omega
    have hk5' : k5 ≤ 2 * (rest.length + 1) + 1 := by simpa using hk5
    refine ⟨2 + k3 + k4 + k5, by simp at hk3 ⊢; omega, s5,
      (((hr1.trans hr2).trans hr3).trans hr4).trans hr5, hs5c,
      by simp [hs5e, s4, hs3e, s2, s1, s0, tStart, initStackState], ?_, ?_⟩
    · intro i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]; simpa [initStackState] using hs5t0
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi]; simpa [initStackState, hi0] using hs5t1
        · have hne0 : stackTape oracles i ≠ stackTape oracles ⟨0, by omega⟩ := by
            intro e; exact hi0 (congrArg Fin.val e)
          have hne1 : stackTape oracles i ≠ stackTape oracles ⟨1, by omega⟩ := by
            intro e; exact hi1 (congrArg Fin.val e)
          have h5 := hs5other (stackTape oracles i) hne0 hne1
          have h3 := hs3other (stackTape oracles i) hne0 hne1
          have hs2_o : s2.position (stackTape oracles i) = 0 ∧ s2.tape (stackTape oracles i) = fun _ => 0 := by
            have hp1 : s1.position (stackTape oracles i) = 0 := by
              dsimp only [s1, s0, tStart]; rw [Function.update_of_ne hne1, Function.update_of_ne hne0]; exact int_add_fin3_one 0
            refine ⟨by dsimp only [s2]; rw [hp1]; exact int_add_fin3_one 0, ?_⟩
            funext j; dsimp only [s2]; rw [Function.update_of_ne hne1, ite_self_tape]
            dsimp only [s1]; rw [Function.update_of_ne hne0, ite_self_tape]
            simp [s0, tStart, stackTape, hi0]
          rw [h5.1, h5.2]
          simp only [s4, Function.update_of_ne hne0]
          rw [h3.1, h3.2, hs2_o.1, hs2_o.2]
          simpa [initStackState, hi0] using StackTapeInv.empty oracles
    · intro o j
      have hne0 : oracleTape K oracles o j ≠ stackTape oracles ⟨0, by omega⟩ :=
        (stackTape_ne_oracleTape (K := K) oracles ⟨0, by omega⟩ o j).symm
      have hne1 : oracleTape K oracles o j ≠ stackTape oracles ⟨1, by omega⟩ :=
        (stackTape_ne_oracleTape (K := K) oracles ⟨1, by omega⟩ o j).symm
      have hnz : (oracleTape K oracles o j).val ≠ 0 := by
        simp only [oracleTape, oracleOff]; fin_cases o <;> simp <;> omega
      have h5 := hs5other (oracleTape K oracles o j) hne0 hne1
      have h3 := hs3other (oracleTape K oracles o j) hne0 hne1
      have hs2_o : s2.position (oracleTape K oracles o j) = 0 ∧
          s2.tape (oracleTape K oracles o j) = fun _ => 0 := by
        have hp1 : s1.position (oracleTape K oracles o j) = 0 := by
          dsimp only [s1, s0, tStart]; rw [Function.update_of_ne hne1, Function.update_of_ne hne0]; exact int_add_fin3_one 0
        refine ⟨by dsimp only [s2]; rw [hp1]; exact int_add_fin3_one 0, ?_⟩
        funext y; dsimp only [s2]; rw [Function.update_of_ne hne1, ite_self_tape]
        dsimp only [s1]; rw [Function.update_of_ne hne0, ite_self_tape]
        have hnz' : oracleTape K oracles o j ≠ 0 := fun e => hnz (by simp [e])
        simp [s0, tStart, hnz']
      rw [h5.1, h5.2]
      simp only [s4, Function.update_of_ne hne0]
      rw [h3.1, h3.2, hs2_o.1, hs2_o.2]
      exact ⟨rfl, fun _ => rfl⟩

lemma compileSM_reaches (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    {k : Nat} {q1 q2 : Q} {st1 st2 : StackState K}
    (hr : SMReaches sm f (callCost oracles co do_) k q1 st1 q2 st2)
    (s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hinv1 : SMInv oracles q1 st1 s1) :
    ∃ k' ≤ k, ∃ s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k' s1 s2 ∧
      SMInv oracles q2 st2 s2 := by
  induction hr generalizing s1 with
  | refl => exact ⟨0, le_rfl, s1, TReaches.refl s1, hinv1⟩
  | step hs _ ih =>
    obtain ⟨k1, hk1, sMid, hr1, hinvMid⟩ := smStep_reaches hK oracles sm f co do_ horacles _ _ _ _ hs s1 hinv1
    obtain ⟨k2, hk2, s2, hr2, hinv2⟩ := ih sMid hinvMid
    exact ⟨k1 + k2, Nat.add_le_add hk1 hk2, s2, hr1.trans hr2, hinv2⟩

lemma compileSM_feasible (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    (P : Bits → Bits) (C D : Nat)
    (hP : ∀ x : Bits, ∃ k ≤ budget C D x.length, ∃ qEnd stEnd,
      SMReaches sm f (callCost oracles co do_) k sm.init (initStackState K hK x) qEnd stEnd ∧
      sm.step qEnd (tops stEnd.stk) = none ∧
      stEnd.emitted = P x) :
    feasible P := by
  refine (compileSM hK oracles sm).feasible_of_reaches P (C + 5) (max D 1) fun x => ?_
  obtain ⟨k1, hk1, s1, hr1, hinv1⟩ := init_reaches hK oracles sm x
  obtain ⟨k2, hk2, qEnd, stEnd, hsm, hhalt, hout⟩ := hP x
  obtain ⟨k3, hk3, s2, hr2, hinv2⟩ := compileSM_reaches hK oracles sm f co do_ horacles hsm s1 hinv1
  have hstep_none : (compileSM hK oracles sm).step s2.control (fun i => s2.tape i (s2.position i)) = none := by
    have htops : (fun i : Fin K => symToBit (s2.tape (stackTape oracles i) (s2.position (stackTape oracles i)))) =
        tops stEnd.stk := by
      funext i; exact (hinv2.2.2.1 i).head_sym
    simp [compileSM, compileSMStep, hinv2.1, htops, hhalt]
  have hbound : k1 + k3 ≤ budget (C + 5) (max D 1) x.length := by
    have hb1 : 5 * x.length + 4 ≤ budget 5 1 x.length := by unfold budget; simp; omega
    have hb2 : budget C D x.length + budget 5 1 x.length ≤ budget (C + 5) (max D 1) x.length :=
      budget_add_le C D 5 1 x.length
    omega
  exact ⟨k1 + k3, hbound, s2, hr1.trans hr2, hstep_none, hinv2.2.1.trans hout⟩

end CompileSMProof

-- ============================================================
-- LAYER 2: Structured Cmd DSL -> StackMachine
-- ============================================================

inductive Cmd (K : Nat) where
  | skip
  | op (o : StackOp K)
  | seq (c1 c2 : Cmd K)
  | branch (i : Fin K) (onEmpty onFalse onTrue : Cmd K)
  | whileNE (i : Fin K) (body : Cmd K)

inductive CmdRuns {K : Nat} (f : Fin 2 → Bits → Bits) (costFn : Fin 2 → Nat → Nat) :
    Cmd K → StackState K → StackState K → Nat → Prop where
  | skip (s : StackState K) : CmdRuns f costFn .skip s s 0
  | op (o : StackOp K) (s : StackState K) :
      CmdRuns f costFn (.op o) s (applyStackOp f o s) (stackOpCost costFn o s)
  | seq {c1 c2 : Cmd K} {s1 s2 s3 : StackState K} {k1 k2 : Nat} :
      CmdRuns f costFn c1 s1 s2 k1 →
      CmdRuns f costFn c2 s2 s3 k2 →
      CmdRuns f costFn (.seq c1 c2) s1 s3 (k1 + 1 + k2)
  | branchEmpty {i : Fin K} {ce cf ct : Cmd K} {s1 s2 : StackState K} {k : Nat} :
      s1.stk i = [] →
      CmdRuns f costFn ce s1 s2 k →
      CmdRuns f costFn (.branch i ce cf ct) s1 s2 (1 + k + 1)
  | branchFalse {i : Fin K} {ce cf ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {k : Nat} :
      s1.stk i = false :: rest →
      CmdRuns f costFn cf s1 s2 k →
      CmdRuns f costFn (.branch i ce cf ct) s1 s2 (1 + k + 1)
  | branchTrue {i : Fin K} {ce cf ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {k : Nat} :
      s1.stk i = true :: rest →
      CmdRuns f costFn ct s1 s2 k →
      CmdRuns f costFn (.branch i ce cf ct) s1 s2 (1 + k + 1)
  | whileEmpty {i : Fin K} {body : Cmd K} {s : StackState K} :
      s.stk i = [] →
      CmdRuns f costFn (.whileNE i body) s s 1
  | whileStep {i : Fin K} {body : Cmd K} {s1 s2 s3 : StackState K} {k1 k2 : Nat} :
      s1.stk i ≠ [] →
      CmdRuns f costFn body s1 s2 k1 →
      CmdRuns f costFn (.whileNE i body) s2 s3 k2 →
      CmdRuns f costFn (.whileNE i body) s1 s3 (1 + k1 + 1 + k2)

def CmdState {K : Nat} : Cmd K → Type
  | .skip => Unit
  | .op _ => Bool
  | .seq c1 c2 => CmdState c1 ⊕ CmdState c2
  | .branch _ ce cf ct => Unit ⊕ CmdState ce ⊕ CmdState cf ⊕ CmdState ct ⊕ Unit
  | .whileNE _ body => Unit ⊕ CmdState body ⊕ Unit

noncomputable def cmdStateFintype {K : Nat} : (c : Cmd K) → Fintype (CmdState c)
  | .skip => inferInstanceAs (Fintype Unit)
  | .op _ => inferInstanceAs (Fintype Bool)
  | .seq c1 c2 => @instFintypeSum _ _ (cmdStateFintype c1) (cmdStateFintype c2)
  | .branch _ ce cf ct =>
      let _ := cmdStateFintype ce
      let _ := cmdStateFintype cf
      let _ := cmdStateFintype ct
      inferInstanceAs (Fintype (Unit ⊕ CmdState ce ⊕ CmdState cf ⊕ CmdState ct ⊕ Unit))
  | .whileNE _ body =>
      let _ := cmdStateFintype body
      inferInstanceAs (Fintype (Unit ⊕ CmdState body ⊕ Unit))

def cmdStateDecEq {K : Nat} : (c : Cmd K) → DecidableEq (CmdState c)
  | .skip => inferInstanceAs (DecidableEq Unit)
  | .op _ => inferInstanceAs (DecidableEq Bool)
  | .seq c1 c2 => @instDecidableEqSum _ _ (cmdStateDecEq c1) (cmdStateDecEq c2)
  | .branch _ ce cf ct =>
      let _ := cmdStateDecEq ce
      let _ := cmdStateDecEq cf
      let _ := cmdStateDecEq ct
      inferInstanceAs (DecidableEq (Unit ⊕ CmdState ce ⊕ CmdState cf ⊕ CmdState ct ⊕ Unit))
  | .whileNE _ body =>
      let _ := cmdStateDecEq body
      inferInstanceAs (DecidableEq (Unit ⊕ CmdState body ⊕ Unit))

def cmdEntry {K : Nat} : (c : Cmd K) → CmdState c
  | .skip => ()
  | .op _ => false
  | .seq c1 _ => .inl (cmdEntry c1)
  | .branch _ _ _ _ => .inl ()
  | .whileNE _ _ => .inl ()

def cmdExit {K : Nat} : (c : Cmd K) → CmdState c
  | .skip => ()
  | .op _ => true
  | .seq _ c2 => .inr (cmdExit c2)
  | .branch _ _ _ _ => .inr (.inr (.inr (.inr ())))
  | .whileNE _ _ => .inr (.inr ())

def cmdStep {K : Nat} : (c : Cmd K) → CmdState c → (Fin K → Option Bool) →
    Option (CmdState c × StackOp K)
  | .skip, (), _ => none
  | .op o, false, _ => some (true, o)
  | .op _, true, _ => none
  | .seq c1 c2, .inl q, tps =>
      match cmdStep c1 q tps with
      | some (q', o) => some (.inl q', o)
      | none => some (.inr (cmdEntry c2), .nop)
  | .seq _ c2, .inr q, tps =>
      (cmdStep c2 q tps).map fun (q', o) => (.inr q', o)
  | .branch i ce cf ct, .inl (), tps =>
      match tps i with
      | none => some (.inr (.inl (cmdEntry ce)), .nop)
      | some false => some (.inr (.inr (.inl (cmdEntry cf))), .nop)
      | some true => some (.inr (.inr (.inr (.inl (cmdEntry ct)))), .nop)
  | .branch _ ce _ _, .inr (.inl q), tps =>
      match cmdStep ce q tps with
      | some (q', o) => some (.inr (.inl q'), o)
      | none => some (.inr (.inr (.inr (.inr ()))), .nop)
  | .branch _ _ cf _, .inr (.inr (.inl q)), tps =>
      match cmdStep cf q tps with
      | some (q', o) => some (.inr (.inr (.inl q')), o)
      | none => some (.inr (.inr (.inr (.inr ()))), .nop)
  | .branch _ _ _ ct, .inr (.inr (.inr (.inl q))), tps =>
      match cmdStep ct q tps with
      | some (q', o) => some (.inr (.inr (.inr (.inl q'))), o)
      | none => some (.inr (.inr (.inr (.inr ()))), .nop)
  | .branch _ _ _ _, .inr (.inr (.inr (.inr ()))), _ => none
  | .whileNE i body, .inl (), tps =>
      match tps i with
      | none => some (.inr (.inr ()), .nop)
      | some _ => some (.inr (.inl (cmdEntry body)), .nop)
  | .whileNE _ body, .inr (.inl q), tps =>
      match cmdStep body q tps with
      | some (q', o) => some (.inr (.inl q'), o)
      | none => some (.inl (), .nop)
  | .whileNE _ _, .inr (.inr ()), _ => none

def compileCmd {K : Nat} (c : Cmd K) : StackMachine (CmdState c) K where
  init := cmdEntry c
  step := cmdStep c

lemma cmdStep_exit {K : Nat} (c : Cmd K) (tps : Fin K → Option Bool) :
    cmdStep c (cmdExit c) tps = none := by
  induction c with
  | skip => rfl
  | op _ => rfl
  | seq c1 c2 _ ih2 => simp [cmdExit, cmdStep, ih2]
  | branch _ _ _ _ => rfl
  | whileNE _ _ => rfl

lemma SMReaches.map {Q1 Q2 : Type} {K : Nat}
    {sm1 : StackMachine Q1 K} {sm2 : StackMachine Q2 K}
    {f : Fin 2 → Bits → Bits} {costFn : Fin 2 → Nat → Nat}
    (emb : Q1 → Q2)
    (hemb : ∀ q tps q' op, sm1.step q tps = some (q', op) → sm2.step (emb q) tps = some (emb q', op))
    {k : Nat} {q1 q2 : Q1} {s1 s2 : StackState K}
    (hr : SMReaches sm1 f costFn k q1 s1 q2 s2) :
    SMReaches sm2 f costFn k (emb q1) s1 (emb q2) s2 := by
  induction hr with
  | refl => exact SMReaches.refl _ _
  | step hs _ ih => exact SMReaches.step (hemb _ _ _ _ hs) ih

lemma compileCmd_sound {K : Nat} {f : Fin 2 → Bits → Bits} {costFn : Fin 2 → Nat → Nat}
    {c : Cmd K} {s1 s2 : StackState K} {k : Nat}
    (h : CmdRuns f costFn c s1 s2 k) :
    SMReaches (compileCmd c) f costFn k (cmdEntry c) s1 (cmdExit c) s2 := by
  induction h with
  | skip s => exact SMReaches.refl _ _
  | op o s =>
    have h1 := SMReaches.step (sm := compileCmd (.op o)) (f := f) (costFn := costFn)
      (by rfl : (compileCmd (.op o)).step false (tops s.stk) = some (true, o))
      (SMReaches.refl _ _)
    simpa [cmdEntry, cmdExit] using h1
  | @seq c1 c2 s1 s2 s3 k1 k2 _ _ ih1 ih2 =>
    have r1 : SMReaches (compileCmd (.seq c1 c2)) f costFn k1
        (.inl (cmdEntry c1)) s1 (.inl (cmdExit c1)) s2 :=
      ih1.map Sum.inl fun q tps q' op hs => by
        dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]; rfl
    have rMid : SMReaches (compileCmd (.seq c1 c2)) f costFn 1
        (.inl (cmdExit c1)) s2 (.inr (cmdEntry c2)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    have r2 : SMReaches (compileCmd (.seq c1 c2)) f costFn k2
        (.inr (cmdEntry c2)) s2 (.inr (cmdExit c2)) s3 :=
      ih2.map Sum.inr fun q tps q' op hs => by
        dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]; rfl
    exact (r1.trans rMid).trans r2
  | @branchEmpty i ce cf ct s1 s2 k hi _ ih =>
    have r0 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inl ()) s1 (.inr (.inl (cmdEntry ce))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hi]; rfl) (SMReaches.refl _ _)
    have r1 := ih.map (sm2 := compileCmd (.branch i ce cf ct)) (fun q => Sum.inr (Sum.inl q)) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have r2 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inr (.inl (cmdExit ce))) s2 (cmdExit (.branch i ce cf ct)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, cmdExit]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact (r0.trans r1).trans r2
  | @branchFalse i ce cf ct rest s1 s2 k hi _ ih =>
    have r0 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inl ()) s1 (.inr (.inr (.inl (cmdEntry cf)))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hi]; rfl) (SMReaches.refl _ _)
    have r1 := ih.map (sm2 := compileCmd (.branch i ce cf ct)) (fun q => Sum.inr (Sum.inr (Sum.inl q))) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have r2 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inr (.inr (.inl (cmdExit cf)))) s2 (cmdExit (.branch i ce cf ct)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, cmdExit]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact (r0.trans r1).trans r2
  | @branchTrue i ce cf ct rest s1 s2 k hi _ ih =>
    have r0 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inl ()) s1 (.inr (.inr (.inr (.inl (cmdEntry ct))))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hi]; rfl) (SMReaches.refl _ _)
    have r1 := ih.map (sm2 := compileCmd (.branch i ce cf ct)) (fun q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have r2 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inr (.inr (.inr (.inl (cmdExit ct))))) s2 (cmdExit (.branch i ce cf ct)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, cmdExit]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact (r0.trans r1).trans r2
  | @whileEmpty i body s hi =>
    exact SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops, cmdEntry, cmdExit]; rw [hi]; rfl) (SMReaches.refl _ _)
  | @whileStep i body s1 s2 s3 k1 k2 hi _ _ ih1 ih2 =>
    obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil hi
    have r0 : SMReaches (compileCmd (.whileNE i body)) f costFn 1
        (.inl ()) s1 (.inr (.inl (cmdEntry body))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hb]; rfl) (SMReaches.refl _ _)
    have r1 := ih1.map (sm2 := compileCmd (.whileNE i body)) (fun q => Sum.inr (Sum.inl q)) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have rBack : SMReaches (compileCmd (.whileNE i body)) f costFn 1
        (.inr (.inl (cmdExit body))) s2 (.inl ()) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact ((r0.trans r1).trans rBack).trans ih2

lemma Cmd.feasible_of_runs {K : Nat} (hK : 2 ≤ K) (c : Cmd K)
    (oracles : Fin 2 → Machine) (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    (P : Bits → Bits) (C D : Nat)
    (hP : ∀ x : Bits, ∃ k ≤ budget C D x.length, ∃ stEnd,
      CmdRuns f (callCost oracles co do_) c (initStackState K hK x) stEnd k ∧
      stEnd.emitted = P x) :
    feasible P := by
  letI : Fintype (CmdState c) := cmdStateFintype c
  letI : DecidableEq (CmdState c) := cmdStateDecEq c
  refine compileSM_feasible hK oracles (compileCmd c) f co do_ horacles P C D fun x => ?_
  obtain ⟨k, hk, stEnd, hruns, hout⟩ := hP x
  exact ⟨k, hk, cmdExit c, stEnd, compileCmd_sound hruns, cmdStep_exit c _, hout⟩

-- ============================================================
-- LAYER 3: Cmd Macros and Hoare-Style Frame Specifications
-- ============================================================

def CmdExec {K : Nat} (f : Fin 2 → Bits → Bits) (costFn : Fin 2 → Nat → Nat)
    (c : Cmd K) (s1 s2 : StackState K) (bound : Nat) : Prop :=
  ∃ k ≤ bound, CmdRuns f costFn c s1 s2 k

lemma CmdExec.mono {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {c : Cmd K} {s1 s2 : StackState K} {b1 b2 : Nat}
    (h : CmdExec f cf c s1 s2 b1) (hle : b1 ≤ b2) : CmdExec f cf c s1 s2 b2 :=
  let ⟨k, hk, hr⟩ := h; ⟨k, hk.trans hle, hr⟩

lemma CmdExec.skip {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    (s : StackState K) : CmdExec f cf .skip s s 0 :=
  ⟨0, le_rfl, CmdRuns.skip s⟩

lemma CmdExec.op {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    (o : StackOp K) (s : StackState K) :
    CmdExec f cf (.op o) s (applyStackOp f o s) (stackOpCost cf o s) :=
  ⟨stackOpCost cf o s, le_rfl, CmdRuns.op o s⟩

lemma CmdExec.seq {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {c1 c2 : Cmd K} {s1 s2 s3 : StackState K} {b1 b2 : Nat}
    (h1 : CmdExec f cf c1 s1 s2 b1) (h2 : CmdExec f cf c2 s2 s3 b2) :
    CmdExec f cf (.seq c1 c2) s1 s3 (b1 + 1 + b2) := by
  obtain ⟨k1, hk1, hr1⟩ := h1
  obtain ⟨k2, hk2, hr2⟩ := h2
  exact ⟨k1 + 1 + k2, by omega, CmdRuns.seq hr1 hr2⟩

lemma CmdExec.branchEmpty {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {ce cf' ct : Cmd K} {s1 s2 : StackState K} {b : Nat}
    (hi : s1.stk i = []) (h : CmdExec f cf ce s1 s2 b) :
    CmdExec f cf (.branch i ce cf' ct) s1 s2 (b + 2) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨1 + k + 1, by omega, CmdRuns.branchEmpty hi hr⟩

lemma CmdExec.branchFalse {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {ce cf' ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {b : Nat}
    (hi : s1.stk i = false :: rest) (h : CmdExec f cf cf' s1 s2 b) :
    CmdExec f cf (.branch i ce cf' ct) s1 s2 (b + 2) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨1 + k + 1, by omega, CmdRuns.branchFalse hi hr⟩

lemma CmdExec.branchTrue {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {ce cf' ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {b : Nat}
    (hi : s1.stk i = true :: rest) (h : CmdExec f cf ct s1 s2 b) :
    CmdExec f cf (.branch i ce cf' ct) s1 s2 (b + 2) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨1 + k + 1, by omega, CmdRuns.branchTrue hi hr⟩

lemma CmdExec.whileEmpty {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {body : Cmd K} {s : StackState K} (hi : s.stk i = []) :
    CmdExec f cf (.whileNE i body) s s 1 :=
  ⟨1, le_rfl, CmdRuns.whileEmpty hi⟩

lemma CmdExec.whileStep {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {body : Cmd K} {s1 s2 s3 : StackState K} {b1 b2 : Nat}
    (hi : s1.stk i ≠ []) (h1 : CmdExec f cf body s1 s2 b1)
    (h2 : CmdExec f cf (.whileNE i body) s2 s3 b2) :
    CmdExec f cf (.whileNE i body) s1 s3 (b1 + b2 + 2) := by
  obtain ⟨k1, hk1, hr1⟩ := h1
  obtain ⟨k2, hk2, hr2⟩ := h2
  exact ⟨1 + k1 + 1 + k2, by omega, CmdRuns.whileStep hi hr1 hr2⟩

-- Macro definitions
def cSeqs {K : Nat} : List (Cmd K) → Cmd K
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (cSeqs cs)

def cPush {K : Nat} (i : Fin K) (b : Bool) : Cmd K := .op (.push i b)
def cPop {K : Nat} (i : Fin K) : Cmd K := .op (.pop i)
def cEmit {K : Nat} (b : Bool) : Cmd K := .op (.emit b)
def cCall {K : Nat} (o : Fin 2) (inp out : Fin K) : Cmd K := .op (.call o inp out)

def cClear {K : Nat} (i : Fin K) : Cmd K := .whileNE i (cPop i)

def cIfFlag {K : Nat} (fl : Fin K) (body : Cmd K) : Cmd K :=
  .branch fl .skip .skip body

def cRevMove {K : Nat} (src dst : Fin K) : Cmd K :=
  .whileNE src (.branch src .skip
    (.seq (cPop src) (cPush dst false))
    (.seq (cPop src) (cPush dst true)))

def cCopyRev {K : Nat} (src dst tmp : Fin K) : Cmd K :=
  .seq
    (.whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush dst false, cPush tmp false])
      (cSeqs [cPop src, cPush dst true, cPush tmp true])))
    (cRevMove tmp src)

def cPrependCopy {K : Nat} (src dst t1 t2 : Fin K) : Cmd K :=
  .seq (cCopyRev src t1 t2) (cRevMove t1 dst)

def cCopyTo {K : Nat} (src dst t1 t2 : Fin K) : Cmd K :=
  .seq (cClear dst) (cPrependCopy src dst t1 t2)

def cEmitStack {K : Nat} (src : Fin K) : Cmd K :=
  .whileNE src (.branch src .skip
    (.seq (cPop src) (cEmit false))
    (.seq (cPop src) (cEmit true)))

def cPrependPack {K : Nat} (src dst t1 t2 : Fin K) : Cmd K :=
  cSeqs [
    cPrependCopy src dst t1 t2,
    cPush dst false,
    .whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush t1 false, cPush dst true])
      (cSeqs [cPop src, cPush t1 true, cPush dst true])),
    cRevMove t1 src
  ]

def cCheckAllOnes {K : Nat} (src flag t1 : Fin K) : Cmd K :=
  cSeqs [
    cClear flag, cPush flag true, cClear t1,
    .whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush t1 false, cClear flag])
      (cSeqs [cPop src, cPush t1 true])),
    cRevMove t1 src
  ]

def cEqStacks {K : Nat} (s1 s2 flag t1 t2 lf : Fin K) : Cmd K :=
  cSeqs [
    cClear flag, cPush flag true, cClear t1, cClear t2, cClear lf, cPush lf true,
    .whileNE lf (.branch s1
      (.branch s2 (cClear lf) (.seq (cClear flag) (cClear lf)) (.seq (cClear flag) (cClear lf)))
      (.branch s2 (.seq (cClear flag) (cClear lf))
        (cSeqs [cPop s1, cPop s2, cPush t1 false, cPush t2 false])
        (.seq (cClear flag) (cClear lf)))
      (.branch s2 (.seq (cClear flag) (cClear lf))
        (.seq (cClear flag) (cClear lf))
        (cSeqs [cPop s1, cPop s2, cPush t1 true, cPush t2 true]))),
    cRevMove t1 s1,
    cRevMove t2 s2
  ]

def cUnpackOne {K : Nat} (src dst flag t1 t2 lf : Fin K) : Cmd K :=
  cSeqs [
    cClear dst, cClear flag, cClear t1, cClear t2, cClear lf, cPush lf true,
    .whileNE lf (.branch src (cClear lf) (cClear lf) (.seq (cPop src) (cPush t1 true))),
    .branch src
      (cClear t1)
      (cSeqs [
        cPop src, cPush flag true,
        .whileNE t1 (.seq (cPop t1) (.branch src
          (.seq (cClear flag) (cClear t1))
          (.seq (cPop src) (cPush t2 false))
          (.seq (cPop src) (cPush t2 true)))),
        .branch flag (cClear t2) (cClear t2) (cRevMove t2 dst)
      ])
      (cClear t1)
  ]

def cPowLoop {K : Nat} (base acc dst t1 t2 : Fin K) : Nat → Cmd K
  | 0 => .skip
  | e + 1 => cSeqs [
      cPowLoop base acc dst t1 t2 e,
      .whileNE acc (.seq (cPop acc) (cPrependCopy base dst t1 t2)),
      cRevMove dst acc
    ]

def cRepeatCopy {K : Nat} (src dst t1 t2 : Fin K) : Nat → Cmd K
  | 0 => .skip
  | c + 1 => .seq (cRepeatCopy src dst t1 t2 c) (cPrependCopy src dst t1 t2)

def cComputeBudget {K : Nat} (coeff exp : Nat) (src dst base acc t1 t2 : Fin K) : Cmd K :=
  cSeqs [
    cClear dst, cClear base, cClear acc, cClear t1, cClear t2,
    .whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush t1 false, cPush base true])
      (cSeqs [cPop src, cPush t1 true, cPush base true])),
    cRevMove t1 src,
    cPush base true,
    cPush acc true,
    cPowLoop base acc dst t1 t2 exp,
    cRepeatCopy acc dst t1 t2 coeff,
    cClear base, cClear acc
  ]

def cTakePrefix {K : Nat} (src cnt dst flag t1 : Fin K) : Cmd K :=
  cSeqs [
    cClear dst, cClear flag, cPush flag true, cClear t1,
    .whileNE cnt (.seq (cPop cnt) (.branch src
      (.seq (cClear flag) (cClear cnt))
      (.seq (cPop src) (cPush t1 false))
      (.seq (cPop src) (cPush t1 true)))),
    .branch flag (cClear t1) (cClear t1) (cRevMove t1 dst)
  ]

def cCallFwd {K : Nat} (o : Fin 2) (inp out t1 : Fin K) : Cmd K :=
  cSeqs [cClear out, cClear t1, cCall o inp t1, cRevMove t1 out]

-- Pure specs for unpackOne
def splitOnes : Bits → Nat × Bits
  | true :: rest => let p := splitOnes rest; (p.1 + 1, p.2)
  | bs => (0, bs)

def unpackOneSpec (bs : Bits) : Option (Bits × Bits) :=
  let (len, rest) := splitOnes bs
  match rest with
  | false :: tail =>
      if len ≤ tail.length then some (tail.take len, tail.drop len) else none
  | _ => none

lemma splitOnes_length (bs : Bits) :
    (splitOnes bs).1 + (splitOnes bs).2.length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp [splitOnes]
    · simp [splitOnes]; omega

lemma splitOnes_ones_false (n : Nat) (rest : Bits) :
    splitOnes (ones n ++ false :: rest) = (n, false :: rest) := by
  induction n with
  | zero => simp [ones, splitOnes]
  | succ n ih =>
    have h1 : ones (n + 1) ++ false :: rest = true :: (ones n ++ false :: rest) := by
      simp [ones, List.replicate_succ]
    rw [h1, splitOnes, ih]

lemma unpackOneSpec_pack_cons (w : Bits) (rest : Bits) :
    unpackOneSpec (pack [w] ++ rest) = some (w, rest) := by
  have hp : pack [w] ++ rest = ones w.length ++ false :: (w ++ rest) := by
    simp [pack, List.append_assoc]
  rw [hp, unpackOneSpec, splitOnes_ones_false]
  simp

lemma unpackOneSpec_pack_append (w : Bits) (ws : List Bits) :
    unpackOneSpec (pack (w :: ws)) = some (w, pack ws) := by
  have hp : pack (w :: ws) = pack [w] ++ pack ws := by simp [pack]
  rw [hp]
  exact unpackOneSpec_pack_cons w (pack ws)

lemma unpackOneSpec_some_length {bs w rest : Bits} (h : unpackOneSpec bs = some (w, rest)) :
    2 * w.length + 1 + rest.length = bs.length := by
  unfold unpackOneSpec at h
  have hlen := splitOnes_length bs
  rcases hsp : splitOnes bs with ⟨n, r⟩
  rw [hsp] at h hlen
  cases r with
  | nil => simp at h
  | cons b tail =>
    cases b with
    | true => simp at h
    | false =>
      simp only [List.length_cons] at hlen
      simp only at h
      split_ifs at h with hle
      injection h with hpair
      injection hpair with hw hr
      subst hw hr
      simp [List.length_take, List.length_drop]; omega

-- ============================================================
-- Macro Hoare specifications (all polymorphic in K, f, cf)
-- ============================================================

section MacroSpecs

variable {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}

lemma cClear_exec (i : Fin K) (s : StackState K) :
    ∃ s', CmdExec f cf (cClear i) s s' (3 * (s.stk i).length + 1) ∧
      s'.emitted = s.emitted ∧
      s'.stk i = [] ∧
      (∀ idx, idx ≠ i → s'.stk idx = s.stk idx) := by
  set w := s.stk i with hw
  clear_value w
  induction w generalizing s with
  | nil =>
    exact ⟨s, CmdExec.whileEmpty hw.symm, rfl, hw.symm, fun _ _ => rfl⟩
  | cons b rest ih =>
    have hne : s.stk i ≠ [] := by rw [← hw]; simp
    have hstep := CmdExec.op (f := f) (cf := cf) (.pop i) s
    set s1 := applyStackOp f (.pop i) s
    have hs1i : s1.stk i = rest := by simp [s1, applyStackOp, ← hw]
    obtain ⟨s', hex, hem, hsi, hfr⟩ := ih s1 hs1i.symm
    refine ⟨s', (CmdExec.whileStep hne hstep hex).mono (by simp [stackOpCost]; omega),
      hem, hsi, fun idx hidx => ?_⟩
    rw [hfr idx hidx]
    simp [s1, applyStackOp, hidx]

lemma cRevMove_exec {src dst : Fin K} (hne : src ≠ dst) (s : StackState K) :
    ∃ s', CmdExec f cf (cRevMove src dst) s s' (10 * (s.stk src).length + 1) ∧
      s'.emitted = s.emitted ∧
      s'.stk src = [] ∧
      s'.stk dst = (s.stk src).reverse ++ s.stk dst ∧
      (∀ idx, idx ≠ src → idx ≠ dst → s'.stk idx = s.stk idx) := by
  set w := s.stk src with hw
  clear_value w
  induction w generalizing s with
  | nil =>
    exact ⟨s, CmdExec.whileEmpty hw.symm, rfl, hw.symm, by simp [← hw], fun _ _ _ => rfl⟩
  | cons b rest ih =>
    have hnes : s.stk src ≠ [] := by rw [← hw]; simp
    have hbody : CmdExec f cf (.branch src .skip
        (.seq (cPop src) (cPush dst false))
        (.seq (cPop src) (cPush dst true))) s
        { s with stk := Function.update (Function.update s.stk src rest) dst (b :: s.stk dst) } 6 := by
      cases b
      · have h1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.push dst false) _)
        have heq : applyStackOp f (.push dst false) (applyStackOp f (.pop src) s) =
            { s with stk := Function.update (Function.update s.stk src rest) dst (false :: s.stk dst) } := by
          simp [applyStackOp, ← hw, Function.update_of_ne hne.symm]
        rw [heq] at h1
        exact (CmdExec.branchFalse hw.symm h1).mono (by simp [stackOpCost])
      · have h1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.push dst true) _)
        have heq : applyStackOp f (.push dst true) (applyStackOp f (.pop src) s) =
            { s with stk := Function.update (Function.update s.stk src rest) dst (true :: s.stk dst) } := by
          simp [applyStackOp, ← hw, Function.update_of_ne hne.symm]
        rw [heq] at h1
        exact (CmdExec.branchTrue hw.symm h1).mono (by simp [stackOpCost])
    set s1 : StackState K := { s with stk := Function.update (Function.update s.stk src rest) dst (b :: s.stk dst) }
    have hs1src : s1.stk src = rest := by simp [s1, hne]
    obtain ⟨s', hex, hem, hss, hsd, hfr⟩ := ih s1 hs1src.symm
    refine ⟨s', (CmdExec.whileStep hnes hbody hex).mono (by simp; omega), hem, hss, ?_, ?_⟩
    · rw [hsd]; simp [s1]
    · intro idx h1 h2; rw [hfr idx h1 h2]; simp [s1, h1, h2]

lemma cCopyRev_exec {src dst tmp : Fin K}
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (s : StackState K) (htmp : s.stk tmp = []) :
    ∃ s', CmdExec f cf (cCopyRev src dst tmp) s s' (25 * (s.stk src).length + 5) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = (s.stk src).reverse ++ s.stk dst ∧
      s'.stk tmp = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ tmp → s'.stk idx = s.stk idx) := by
  -- First prove the loop moves src reversed into both dst and tmp
  have hloop : ∀ (w : Bits) (st : StackState K), st.stk src = w →
      ∃ st1, CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush dst false, cPush tmp false])
        (cSeqs [cPop src, cPush dst true, cPush tmp true]))) st st1 (13 * w.length + 1) ∧
        st1.emitted = st.emitted ∧
        st1.stk src = [] ∧
        st1.stk dst = w.reverse ++ st.stk dst ∧
        st1.stk tmp = w.reverse ++ st.stk tmp ∧
        (∀ idx, idx ≠ src → idx ≠ dst → idx ≠ tmp → st1.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st hst
      exact ⟨st, CmdExec.whileEmpty hst, rfl, hst, by simp, by simp, fun _ _ _ _ => rfl⟩
    | cons b rest ih =>
      intro st hst
      have hne : st.stk src ≠ [] := by rw [hst]; simp
      set st1 : StackState K :=
        { st with stk := Function.update (Function.update (Function.update st.stk src rest)
            dst (b :: st.stk dst)) tmp (b :: st.stk tmp) }
      have hbody : CmdExec f cf (.branch src .skip
          (cSeqs [cPop src, cPush dst false, cPush tmp false])
          (cSeqs [cPop src, cPush dst true, cPush tmp true])) st st1 10 := by
        cases b
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push dst false) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push tmp false) _))
          have heq : applyStackOp f (.push tmp false)
              (applyStackOp f (.push dst false) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
              Function.update_of_ne h3.symm]
          rw [heq] at e1
          exact (CmdExec.branchFalse hst e1).mono (by simp [stackOpCost])
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push dst true) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push tmp true) _))
          have heq : applyStackOp f (.push tmp true)
              (applyStackOp f (.push dst true) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
              Function.update_of_ne h3.symm]
          rw [heq] at e1
          exact (CmdExec.branchTrue hst e1).mono (by simp [stackOpCost])
      have hst1s : st1.stk src = rest := by simp [st1, h1, h2]
      obtain ⟨st2, hex2, hem2, hs2, hd2, ht2, hfr2⟩ := ih st1 hst1s
      refine ⟨st2, (CmdExec.whileStep hne hbody hex2).mono (by simp; omega), hem2, hs2, ?_, ?_, ?_⟩
      · rw [hd2]; simp [st1, h3]
      · rw [ht2]; simp [st1]
      · intro idx i1 i2 i3; rw [hfr2 idx i1 i2 i3]; simp [st1, i1, i2, i3]
  obtain ⟨s1, hex1, hem1, hs1s, hs1d, hs1t, hfr1⟩ := hloop (s.stk src) s rfl
  obtain ⟨s2, hex2, hem2, hs2t, hs2s, hfr2⟩ := cRevMove_exec (f := f) (cf := cf) h2.symm s1
  have hlen1 : (s1.stk tmp).length = (s.stk src).length := by rw [hs1t, htmp]; simp
  refine ⟨s2, (hex1.seq hex2).mono (by rw [hlen1]; omega), hem2.trans hem1, ?_, hs2t, ?_⟩
  · rw [hfr2 dst h3 h1.symm, hs1d]
  · intro idx id1 id2
    by_cases his : idx = src
    · subst his; rw [hs2s, hs1t, htmp, hs1s]; simp
    · rw [hfr2 idx id2 his, hfr1 idx his id1 id2]

lemma cPrependCopy_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (s : StackState K) (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = []) :
    ∃ s', CmdExec f cf (cPrependCopy src dst t1 t2) s s' (40 * (s.stk src).length + 10) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = s.stk src ++ s.stk dst ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  obtain ⟨s1, hex1, hem1, hs1t1, hs1t2, hfr1⟩ := cCopyRev_exec (f := f) (cf := cf) h13 h14 h34 s ht2
  obtain ⟨s2, hex2, hem2, hs2t1, hs2d, hfr2⟩ := cRevMove_exec (f := f) (cf := cf) h23.symm s1
  have hlen : (s1.stk t1).length = (s.stk src).length := by rw [hs1t1, ht1]; simp
  refine ⟨s2, (hex1.seq hex2).mono (by rw [hlen]; omega), hem2.trans hem1, ?_, hs2t1, ?_, ?_⟩
  · rw [hs2d, hs1t1, ht1, hfr1 dst h23 h24]; simp
  · rw [hfr2 t2 h34.symm h24.symm, hs1t2]
  · intro idx i1 i2 i3
    rw [hfr2 idx i2 i1, hfr1 idx i2 i3]

lemma cCopyTo_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (s : StackState K) (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = []) :
    ∃ s', CmdExec f cf (cCopyTo src dst t1 t2) s s' (3 * (s.stk dst).length + 40 * (s.stk src).length + 15) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = s.stk src ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  obtain ⟨s1, hex1, hem1, hs1d, hfr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨s2, hex2, hem2, hs2d, hs2t1, hs2t2, hfr2⟩ := cPrependCopy_exec (f := f) (cf := cf)
    h12 h13 h14 h23 h24 h34 s1 (by rw [hfr1 t1 h23.symm, ht1]) (by rw [hfr1 t2 h24.symm, ht2])
  have hs1s : s1.stk src = s.stk src := hfr1 src h12
  refine ⟨s2, (hex1.seq hex2).mono (by rw [hs1s]; omega), hem2.trans hem1, ?_, hs2t1, hs2t2, ?_⟩
  · rw [hs2d, hs1s, hs1d]; simp
  · intro idx i1 i2 i3; rw [hfr2 idx i1 i2 i3, hfr1 idx i1]

lemma cEmitStack_exec (src : Fin K) (s : StackState K) :
    ∃ s', CmdExec f cf (cEmitStack src) s s' (10 * (s.stk src).length + 1) ∧
      s'.emitted = s.emitted ++ s.stk src ∧
      s'.stk src = [] ∧
      (∀ idx, idx ≠ src → s'.stk idx = s.stk idx) := by
  set w := s.stk src with hw
  clear_value w
  induction w generalizing s with
  | nil =>
    exact ⟨s, CmdExec.whileEmpty hw.symm, by simp [← hw], hw.symm, fun _ _ => rfl⟩
  | cons b rest ih =>
    have hnes : s.stk src ≠ [] := by rw [← hw]; simp
    set s1 : StackState K := { stk := Function.update s.stk src rest, emitted := s.emitted ++ [b] }
    have hbody : CmdExec f cf (.branch src .skip
        (.seq (cPop src) (cEmit false)) (.seq (cPop src) (cEmit true))) s s1 5 := by
      cases b
      · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.emit false) _)
        have heq : applyStackOp f (.emit false) (applyStackOp f (.pop src) s) = s1 := by
          simp [s1, applyStackOp, ← hw]
        rw [heq] at e1
        exact (CmdExec.branchFalse hw.symm e1).mono (by simp [stackOpCost])
      · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.emit true) _)
        have heq : applyStackOp f (.emit true) (applyStackOp f (.pop src) s) = s1 := by
          simp [s1, applyStackOp, ← hw]
        rw [heq] at e1
        exact (CmdExec.branchTrue hw.symm e1).mono (by simp [stackOpCost])
    have hs1s : s1.stk src = rest := by simp [s1]
    obtain ⟨s', hex, hem, hss, hfr⟩ := ih s1 hs1s.symm
    refine ⟨s', (CmdExec.whileStep hnes hbody hex).mono (by simp; omega), ?_, hss, ?_⟩
    · rw [hem]; simp [s1, ← hw]
    · intro idx hidx; rw [hfr idx hidx]; simp [s1, hidx]

lemma cPrependPack_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (s : StackState K) (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = []) :
    ∃ s', CmdExec f cf (cPrependPack src dst t1 t2) s s' (70 * (s.stk src).length + 25) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = pack [s.stk src] ++ s.stk dst ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  -- Step 1: prependCopy src dst t1 t2
  obtain ⟨s1, hex1, hem1, hs1d, hs1t1, hs1t2, hfr1⟩ :=
    cPrependCopy_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2
  -- Step 2: push dst false
  have hex2 := CmdExec.op (f := f) (cf := cf) (.push dst false) s1
  set s2 := applyStackOp f (.push dst false) s1
  -- Step 3: while loop pushing src.length trues onto dst and moving src reversed to t1
  have hloop : ∀ (w : Bits) (st : StackState K), st.stk src = w →
      ∃ st1, CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush t1 false, cPush dst true])
        (cSeqs [cPop src, cPush t1 true, cPush dst true]))) st st1 (13 * w.length + 1) ∧
        st1.emitted = st.emitted ∧
        st1.stk src = [] ∧
        st1.stk t1 = w.reverse ++ st.stk t1 ∧
        st1.stk dst = ones w.length ++ st.stk dst ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ dst → st1.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st hst
      exact ⟨st, CmdExec.whileEmpty hst, rfl, hst, by simp, by simp [ones], fun _ _ _ _ => rfl⟩
    | cons b rest ih =>
      intro st hst
      have hne : st.stk src ≠ [] := by rw [hst]; simp
      set st1 : StackState K :=
        { st with stk := Function.update (Function.update (Function.update st.stk src rest)
            t1 (b :: st.stk t1)) dst (true :: st.stk dst) }
      have hbody : CmdExec f cf (.branch src .skip
          (cSeqs [cPop src, cPush t1 false, cPush dst true])
          (cSeqs [cPop src, cPush t1 true, cPush dst true])) st st1 10 := by
        cases b
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push t1 false) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push dst true) _))
          have heq : applyStackOp f (.push dst true)
              (applyStackOp f (.push t1 false) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h13.symm, Function.update_of_ne h12.symm,
              Function.update_of_ne h23]
          rw [heq] at e1
          exact (CmdExec.branchFalse hst e1).mono (by simp [stackOpCost])
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push t1 true) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push dst true) _))
          have heq : applyStackOp f (.push dst true)
              (applyStackOp f (.push t1 true) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h13.symm, Function.update_of_ne h12.symm,
              Function.update_of_ne h23]
          rw [heq] at e1
          exact (CmdExec.branchTrue hst e1).mono (by simp [stackOpCost])
      have hst1s : st1.stk src = rest := by simp [st1, h13, h12]
      obtain ⟨st2, hex, hem, hs2, ht2', hd2, hfr⟩ := ih st1 hst1s
      refine ⟨st2, (CmdExec.whileStep hne hbody hex).mono (by simp; omega), hem, hs2, ?_, ?_, ?_⟩
      · rw [ht2']; simp [st1, h23.symm]
      · rw [hd2]; simp only [st1, Function.update_self, ones, List.length_cons, List.replicate_succ, List.cons_append]
        rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append]
      · intro idx i1 i2 i3; rw [hfr idx i1 i2 i3]; simp [st1, i1, i2, i3]
  have hs2s : s2.stk src = s.stk src := by simp [s2, applyStackOp, h12, hfr1 src h12 h13 h14]
  have hs2t1 : s2.stk t1 = [] := by simp [s2, applyStackOp, h23.symm, hs1t1]
  have hs2d : s2.stk dst = false :: (s.stk src ++ s.stk dst) := by simp [s2, applyStackOp, hs1d]
  obtain ⟨s3, hex3, hem3, hs3s, hs3t1, hs3d, hfr3⟩ := hloop (s.stk src) s2 hs2s
  -- Step 4: revMove t1 src
  obtain ⟨s4, hex4, hem4, hs4t1, hs4s, hfr4⟩ := cRevMove_exec (f := f) (cf := cf) h13.symm s3
  have hlen3 : (s3.stk t1).length = (s.stk src).length := by rw [hs3t1, hs2t1]; simp
  refine ⟨s4, (hex1.seq (hex2.seq (hex3.seq hex4))).mono (by rw [hlen3]; simp [stackOpCost]; omega),
    by simp [hem4, hem3, s2, applyStackOp, hem1], ?_, hs4t1, ?_, ?_⟩
  · rw [hfr4 dst h23 h12.symm, hs3d, hs2d]
    simp [pack, List.append_assoc]
  · rw [hfr4 t2 h34.symm h14.symm, hfr3 t2 h14.symm h34.symm h24.symm]
    simp [s2, applyStackOp, h24.symm, hs1t2]
  · intro idx i1 i2 i3
    by_cases his : idx = src
    · subst his; rw [hs4s, hs3t1, hs2t1, hs3s]; simp
    · rw [hfr4 idx i2 his, hfr3 idx his i2 i1]
      simp [s2, applyStackOp, i1, hfr1 idx i1 i2 i3]

lemma cCheckAllOnes_exec {src flag t1 : Fin K}
    (h12 : src ≠ flag) (h13 : src ≠ t1) (h23 : flag ≠ t1) (s : StackState K) :
    ∃ s', CmdExec f cf (cCheckAllOnes src flag t1) s s'
        (30 * (s.stk src).length + 3 * (s.stk flag).length + 3 * (s.stk t1).length + 25) ∧
      s'.emitted = s.emitted ∧
      s'.stk flag = (if s.stk src = ones (s.stk src).length then [true] else []) ∧
      s'.stk t1 = [] ∧
      (∀ idx, idx ≠ flag → idx ≠ t1 → s'.stk idx = s.stk idx) := by
  obtain ⟨s1, hex1, hem1, hs1f, hfr1⟩ := cClear_exec (f := f) (cf := cf) flag s
  have hex2 := CmdExec.op (f := f) (cf := cf) (.push flag true) s1
  set s2 := applyStackOp f (.push flag true) s1
  obtain ⟨s3, hex3, hem3, hs3t1, hfr3⟩ := cClear_exec (f := f) (cf := cf) t1 s2
  -- Loop over src
  have hloop : ∀ (w : Bits) (st : StackState K) (ok : Bool),
      st.stk src = w → st.stk flag = (if ok then [true] else []) →
      ∃ st', CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush t1 false, cClear flag])
        (cSeqs [cPop src, cPush t1 true]))) st st' (15 * w.length + 1) ∧
        st'.emitted = st.emitted ∧
        st'.stk src = [] ∧
        st'.stk t1 = w.reverse ++ st.stk t1 ∧
        st'.stk flag = (if ok && decide (w = ones w.length) then [true] else []) ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ flag → st'.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st ok hst hfl
      exact ⟨st, CmdExec.whileEmpty hst, rfl, hst, by simp, by simp [hfl, ones], fun _ _ _ _ => rfl⟩
    | cons b rest ih =>
      intro st ok hst hfl
      have hne : st.stk src ≠ [] := by rw [hst]; simp
      cases b with
      | false =>
        have e1 := CmdExec.op (f := f) (cf := cf) (.pop src) st
        set st1 := applyStackOp f (.pop src) st
        have e2 := CmdExec.op (f := f) (cf := cf) (.push t1 false) st1
        set st2 := applyStackOp f (.push t1 false) st1
        obtain ⟨st3, e3, hem3', hst3f, hfr3'⟩ := cClear_exec (f := f) (cf := cf) flag st2
        have hfl2 : (st2.stk flag).length ≤ 1 := by
          simp only [st2, st1, applyStackOp, Function.update_of_ne h23, Function.update_of_ne h12.symm, hfl]
          cases ok <;> simp
        have hbody : CmdExec f cf (.branch src .skip
            (cSeqs [cPop src, cPush t1 false, cClear flag])
            (cSeqs [cPop src, cPush t1 true])) st st3 11 :=
          (CmdExec.branchFalse hst (e1.seq (e2.seq e3))).mono (by simp [stackOpCost]; omega)
        have hst3s : st3.stk src = rest := by
          rw [hfr3' src h12]; simp [st2, st1, applyStackOp, h13, hst]
        obtain ⟨st', hex', hem', hs', ht', hf', hfr'⟩ := ih st3 false hst3s (by simp [hst3f])
        refine ⟨st', (CmdExec.whileStep hne hbody hex').mono (by simp; omega),
          by simp [hem', hem3', st2, st1, applyStackOp], hs', ?_, ?_, ?_⟩
        · rw [ht', hfr3' t1 h23.symm]; simp [st2, st1, applyStackOp, h13.symm]
        · rw [hf']; simp [ones, List.replicate_succ]
        · intro idx i1 i2 i3; rw [hfr' idx i1 i2 i3, hfr3' idx i3]; simp [st2, st1, applyStackOp, i1, i2]
      | true =>
        have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
          (CmdExec.op (f := f) (cf := cf) (.push t1 true) _)
        set st2 := applyStackOp f (.push t1 true) (applyStackOp f (.pop src) st)
        have hbody : CmdExec f cf (.branch src .skip
            (cSeqs [cPop src, cPush t1 false, cClear flag])
            (cSeqs [cPop src, cPush t1 true])) st st2 6 :=
          (CmdExec.branchTrue hst e1).mono (by simp [stackOpCost])
        have hst2s : st2.stk src = rest := by simp [st2, applyStackOp, h13, hst]
        have hst2f : st2.stk flag = if ok then [true] else [] := by
          simp [st2, applyStackOp, h23, h12.symm, hfl]
        obtain ⟨st', hex', hem', hs', ht', hf', hfr'⟩ := ih st2 ok hst2s hst2f
        refine ⟨st', (CmdExec.whileStep hne hbody hex').mono (by simp; omega),
          by simp [hem', st2, applyStackOp], hs', ?_, ?_, ?_⟩
        · rw [ht']; simp [st2, applyStackOp, h13.symm]
        · rw [hf']
          have hiff : (true :: rest = ones (rest.length + 1)) ↔ (rest = ones rest.length) := by
            simp [ones, List.replicate_succ]
          simp [hiff]
        · intro idx i1 i2 i3; rw [hfr' idx i1 i2 i3]; simp [st2, applyStackOp, i1, i2]
  have hs3s : s3.stk src = s.stk src := by
    rw [hfr3 src h13]; simp [s2, applyStackOp, h12, hfr1 src h12]
  have hs3f : s3.stk flag = [true] := by
    rw [hfr3 flag h23]; simp [s2, applyStackOp, hs1f]
  have hs2t1_len : (s2.stk t1).length = (s.stk t1).length := by
    simp [s2, applyStackOp, h23.symm, hfr1 t1 h23.symm]
  obtain ⟨s4, hex4, hem4, hs4s, hs4t1, hs4f, hfr4⟩ := hloop (s.stk src) s3 true hs3s (by simpa using hs3f)
  obtain ⟨s5, hex5, hem5, hs5t1, hs5s, hfr5⟩ := cRevMove_exec (f := f) (cf := cf) h13.symm s4
  have hlen4 : (s4.stk t1).length = (s.stk src).length := by rw [hs4t1, hs3t1]; simp
  refine ⟨s5, (hex1.seq (hex2.seq (hex3.seq (hex4.seq hex5)))).mono
    (by rw [hs2t1_len, hlen4]; simp [stackOpCost]; omega),
    by simp [hem5, hem4, hem3, s2, applyStackOp, hem1], ?_, hs5t1, ?_⟩
  · rw [hfr5 flag h23 h12.symm, hs4f]; simp
  · intro idx i1 i2
    by_cases his : idx = src
    · subst his; rw [hs5s, hs4t1, hs3t1, hs4s]; simp
    · rw [hfr5 idx i2 his, hfr4 idx his i2 i1, hfr3 idx i2]
      simp [s2, applyStackOp, i1, hfr1 idx i1]

lemma cEqStacks_exec {s1 s2 flag t1 t2 lf : Fin K}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ flag) (h14 : s1 ≠ t1) (h15 : s1 ≠ t2) (h16 : s1 ≠ lf)
    (h23 : s2 ≠ flag) (h24 : s2 ≠ t1) (h25 : s2 ≠ t2) (h26 : s2 ≠ lf)
    (h34 : flag ≠ t1) (h35 : flag ≠ t2) (h36 : flag ≠ lf)
    (h45 : t1 ≠ t2) (h46 : t1 ≠ lf) (h56 : t2 ≠ lf)
    (s : StackState K) :
    ∃ s', CmdExec f cf (cEqStacks s1 s2 flag t1 t2 lf) s s'
        (40 * ((s.stk s1).length + (s.stk s2).length) +
          3 * ((s.stk flag).length + (s.stk t1).length + (s.stk t2).length + (s.stk lf).length) + 45) ∧
      s'.emitted = s.emitted ∧
      s'.stk flag = (if s.stk s1 = s.stk s2 then [true] else []) ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧ s'.stk lf = [] ∧
      (∀ idx, idx ≠ flag → idx ≠ t1 → idx ≠ t2 → idx ≠ lf → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1f, fr1⟩ := cClear_exec (f := f) (cf := cf) flag s
  have e2 := CmdExec.op (f := f) (cf := cf) (.push flag true) st1
  set st2 := applyStackOp f (.push flag true) st1
  obtain ⟨st3, e3, em3, h3t1, fr3⟩ := cClear_exec (f := f) (cf := cf) t1 st2
  obtain ⟨st4, e4, em4, h4t2, fr4⟩ := cClear_exec (f := f) (cf := cf) t2 st3
  obtain ⟨st5, e5, em5, h5lf, fr5⟩ := cClear_exec (f := f) (cf := cf) lf st4
  have e6 := CmdExec.op (f := f) (cf := cf) (.push lf true) st5
  set st6 := applyStackOp f (.push lf true) st5
  -- Main comparison loop
  let eqBody : Cmd K := .branch s1
    (.branch s2 (cClear lf) (.seq (cClear flag) (cClear lf)) (.seq (cClear flag) (cClear lf)))
    (.branch s2 (.seq (cClear flag) (cClear lf))
      (cSeqs [cPop s1, cPop s2, cPush t1 false, cPush t2 false])
      (.seq (cClear flag) (cClear lf)))
    (.branch s2 (.seq (cClear flag) (cClear lf))
      (.seq (cClear flag) (cClear lf))
      (cSeqs [cPop s1, cPop s2, cPush t1 true, cPush t2 true]))
  have hloop : ∀ (w1 w2 : Bits) (st : StackState K),
      st.stk s1 = w1 → st.stk s2 = w2 → st.stk flag = [true] → st.stk lf = [true] →
      ∃ st', CmdExec f cf (.whileNE lf eqBody) st st'
          (18 * (w1.length + w2.length) + 18) ∧
        st'.emitted = st.emitted ∧
        st'.stk lf = [] ∧
        st'.stk flag = (if w1 = w2 then [true] else []) ∧
        (st'.stk t1).reverse ++ st'.stk s1 = (st.stk t1).reverse ++ w1 ∧
        (st'.stk t2).reverse ++ st'.stk s2 = (st.stk t2).reverse ++ w2 ∧
        (st'.stk t1).length ≤ (st.stk t1).length + w1.length ∧
        (st'.stk t2).length ≤ (st.stk t2).length + w2.length ∧
        (∀ idx, idx ≠ s1 → idx ≠ s2 → idx ≠ flag → idx ≠ t1 → idx ≠ t2 → idx ≠ lf → st'.stk idx = st.stk idx) := by
    intro w1
    induction w1 with
    | nil =>
      intro w2 st hw1 hw2 hfl hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      cases w2 with
      | nil =>
        obtain ⟨sta, ea, ema, ha_lf, fra⟩ := cClear_exec (f := f) (cf := cf) lf st
        refine ⟨sta, (CmdExec.whileStep hne (CmdExec.branchEmpty hw1 (CmdExec.branchEmpty hw2 ea))
          (CmdExec.whileEmpty ha_lf)).mono
          (by rw [hlf]; simp), ema, ha_lf,
          by rw [fra flag h36, hfl]; simp, by rw [fra t1 h46, fra s1 h16, hw1],
          by rw [fra t2 h56, fra s2 h26, hw2], by rw [fra t1 h46]; simp, by rw [fra t2 h56]; simp,
          fun idx _ _ _ _ _ i6 => fra idx i6⟩
      | cons b2 r2 =>
        obtain ⟨sta, ea, ema, ha_fl, fra⟩ := cClear_exec (f := f) (cf := cf) flag st
        obtain ⟨stb, eb, emb, hb_lf, frb⟩ := cClear_exec (f := f) (cf := cf) lf sta
        have hbody : CmdExec f cf eqBody st stb 15 := by
          cases b2
          · exact (CmdExec.branchEmpty hw1 (CmdExec.branchFalse hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
          · exact (CmdExec.branchEmpty hw1 (CmdExec.branchTrue hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
        refine ⟨stb, (CmdExec.whileStep hne hbody (CmdExec.whileEmpty hb_lf)).mono (by omega), emb.trans ema, hb_lf,
          by rw [frb flag h36, ha_fl]; simp,
          by rw [frb t1 h46, fra t1 h34.symm, frb s1 h16, fra s1 h13, hw1],
          by rw [frb t2 h56, fra t2 h35.symm, frb s2 h26, fra s2 h23, hw2],
          by rw [frb t1 h46, fra t1 h34.symm]; omega,
          by rw [frb t2 h56, fra t2 h35.symm]; omega,
          fun idx _ _ i3 _ _ i6 => by rw [frb idx i6, fra idx i3]⟩
    | cons b1 r1 ih =>
      intro w2 st hw1 hw2 hfl hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      cases w2 with
      | nil =>
        obtain ⟨sta, ea, ema, ha_fl, fra⟩ := cClear_exec (f := f) (cf := cf) flag st
        obtain ⟨stb, eb, emb, hb_lf, frb⟩ := cClear_exec (f := f) (cf := cf) lf sta
        have hbody : CmdExec f cf eqBody st stb 15 := by
          cases b1
          · exact (CmdExec.branchFalse hw1 (CmdExec.branchEmpty hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
          · exact (CmdExec.branchTrue hw1 (CmdExec.branchEmpty hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
        refine ⟨stb, (CmdExec.whileStep hne hbody (CmdExec.whileEmpty hb_lf)).mono (by omega), emb.trans ema, hb_lf,
          by rw [frb flag h36, ha_fl]; simp,
          by rw [frb t1 h46, fra t1 h34.symm, frb s1 h16, fra s1 h13, hw1],
          by rw [frb t2 h56, fra t2 h35.symm, frb s2 h26, fra s2 h23, hw2],
          by rw [frb t1 h46, fra t1 h34.symm]; omega,
          by rw [frb t2 h56, fra t2 h35.symm]; omega,
          fun idx _ _ i3 _ _ i6 => by rw [frb idx i6, fra idx i3]⟩
      | cons b2 r2 =>
        by_cases hbb : b1 = b2
        · subst hbb
          set stb := applyStackOp f (.push t2 b1) (applyStackOp f (.push t1 b1)
            (applyStackOp f (.pop s2) (applyStackOp f (.pop s1) st)))
          have hbody : CmdExec f cf eqBody st stb 14 := by
            have eseq := (CmdExec.op (f := f) (cf := cf) (.pop s1) st).seq
              ((CmdExec.op (f := f) (cf := cf) (.pop s2) _).seq
                ((CmdExec.op (f := f) (cf := cf) (.push t1 b1) _).seq
                  (CmdExec.op (f := f) (cf := cf) (.push t2 b1) _)))
            cases b1
            · exact (CmdExec.branchFalse hw1 (CmdExec.branchFalse hw2 eseq)).mono (by simp [stackOpCost])
            · exact (CmdExec.branchTrue hw1 (CmdExec.branchTrue hw2 eseq)).mono (by simp [stackOpCost])
          have hstb1 : stb.stk s1 = r1 := by simp [stb, applyStackOp, h15, h14, h12, hw1]
          have hstb2 : stb.stk s2 = r2 := by simp [stb, applyStackOp, h25, h24, h12.symm, hw2]
          have hstbf : stb.stk flag = [true] := by simp [stb, applyStackOp, h35, h34, h23.symm, h13.symm, hfl]
          have hstbl : stb.stk lf = [true] := by simp [stb, applyStackOp, h56.symm, h46.symm, h26.symm, h16.symm, hlf]
          obtain ⟨st', ex', em', hlf', hfl', ht1', ht2', hl1', hl2', hfr'⟩ := ih r2 stb hstb1 hstb2 hstbf hstbl
          have hstbt1 : stb.stk t1 = b1 :: st.stk t1 := by simp [stb, applyStackOp, h45, h24.symm, h14.symm]
          have hstbt2 : stb.stk t2 = b1 :: st.stk t2 := by simp [stb, applyStackOp, h45.symm, h25.symm, h15.symm]
          refine ⟨st', (CmdExec.whileStep hne hbody ex').mono (by simp; omega), em', hlf',
            by rw [hfl']; simp,
            by rw [ht1', hstbt1]; simp,
            by rw [ht2', hstbt2]; simp,
            by rw [hstbt1] at hl1'; simp at hl1' ⊢; omega,
            by rw [hstbt2] at hl2'; simp at hl2' ⊢; omega,
            fun idx i1 i2 i3 i4 i5 i6 => by rw [hfr' idx i1 i2 i3 i4 i5 i6]; simp [stb, applyStackOp, i1, i2, i4, i5]⟩
        · obtain ⟨sta, ea, ema, ha_fl, fra⟩ := cClear_exec (f := f) (cf := cf) flag st
          obtain ⟨stb, eb, emb, hb_lf, frb⟩ := cClear_exec (f := f) (cf := cf) lf sta
          have hbody : CmdExec f cf eqBody st stb 15 := by
            cases b1 <;> cases b2
            · exact (hbb rfl).elim
            · exact (CmdExec.branchFalse hw1 (CmdExec.branchTrue hw2 (ea.seq eb))).mono
                (by rw [hfl, fra lf h36.symm, hlf]; simp)
            · exact (CmdExec.branchTrue hw1 (CmdExec.branchFalse hw2 (ea.seq eb))).mono
                (by rw [hfl, fra lf h36.symm, hlf]; simp)
            · exact (hbb rfl).elim
          refine ⟨stb, (CmdExec.whileStep hne hbody (CmdExec.whileEmpty hb_lf)).mono (by omega), emb.trans ema, hb_lf,
            by rw [frb flag h36, ha_fl]; simp [hbb],
            by rw [frb t1 h46, fra t1 h34.symm, frb s1 h16, fra s1 h13, hw1],
            by rw [frb t2 h56, fra t2 h35.symm, frb s2 h26, fra s2 h23, hw2],
            by rw [frb t1 h46, fra t1 h34.symm]; omega,
            by rw [frb t2 h56, fra t2 h35.symm]; omega,
            fun idx _ _ i3 _ _ i6 => by rw [frb idx i6, fra idx i3]⟩
  have hst6_s1 : st6.stk s1 = s.stk s1 := by
    simp [st6, applyStackOp, h16, fr5 s1 h16, fr4 s1 h15, fr3 s1 h14, st2, h13, fr1 s1 h13]
  have hst6_s2 : st6.stk s2 = s.stk s2 := by
    simp [st6, applyStackOp, h26, fr5 s2 h26, fr4 s2 h25, fr3 s2 h24, st2, h23, fr1 s2 h23]
  have hst6_fl : st6.stk flag = [true] := by
    simp [st6, applyStackOp, h36, fr5 flag h36, fr4 flag h35, fr3 flag h34, st2, h1f]
  have hst6_lf : st6.stk lf = [true] := by simp [st6, applyStackOp, h5lf]
  have hst6_t1 : st6.stk t1 = [] := by
    simp [st6, applyStackOp, h46, fr5 t1 h46, fr4 t1 h45, h3t1]
  have hst6_t2 : st6.stk t2 = [] := by
    simp [st6, applyStackOp, h56, fr5 t2 h56, h4t2]
  obtain ⟨st7, e7, em7, h7lf, h7fl, h7r1, h7r2, h7l1, h7l2, fr7⟩ :=
    hloop (s.stk s1) (s.stk s2) st6 hst6_s1 hst6_s2 hst6_fl hst6_lf
  obtain ⟨st8, e8, em8, h8t1, h8s1, fr8⟩ := cRevMove_exec (f := f) (cf := cf) h14.symm st7
  obtain ⟨st9, e9, em9, h9t2, h9s2, fr9⟩ := cRevMove_exec (f := f) (cf := cf) h25.symm st8
  have hst2_t1 : st2.stk t1 = s.stk t1 := by simp [st2, applyStackOp, h34.symm, fr1 t1 h34.symm]
  have hst3_t2 : st3.stk t2 = s.stk t2 := by rw [fr3 t2 h45.symm]; simp [st2, applyStackOp, h35.symm, fr1 t2 h35.symm]
  have hst4_lf : st4.stk lf = s.stk lf := by rw [fr4 lf h56.symm, fr3 lf h46.symm]; simp [st2, applyStackOp, h36.symm, fr1 lf h36.symm]
  have hst8_t2 : st8.stk t2 = st7.stk t2 := fr8 t2 h45.symm h15.symm
  rw [hst6_t1, List.length_nil, Nat.zero_add] at h7l1
  rw [hst6_t2, List.length_nil, Nat.zero_add] at h7l2
  refine ⟨st9, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9)))))))).mono
    (by rw [hst2_t1, hst3_t2, hst4_lf, hst8_t2]; simp [stackOpCost]; omega),
    by simp [em9, em8, em7, st6, em5, em4, em3, st2, applyStackOp, em1],
    by rw [fr9 flag h35 h23.symm, fr8 flag h34 h13.symm, h7fl],
    by rw [fr9 t1 h45 h24.symm, h8t1],
    h9t2,
    by rw [fr9 lf h56.symm h26.symm, fr8 lf h46.symm h16.symm, h7lf], ?_⟩
  intro idx i3 i4 i5 i6
  by_cases hi1 : idx = s1
  · rw [hi1, fr9 s1 h15 h12, h8s1, h7r1, hst6_t1]; simp
  · by_cases hi2 : idx = s2
    · rw [hi2, h9s2, hst8_t2, fr8 s2 h24 h12.symm, h7r2, hst6_t2]; simp
    · rw [fr9 idx i5 hi2, fr8 idx i4 hi1, fr7 idx hi1 hi2 i3 i4 i5 i6]
      simp [st6, applyStackOp, i6, fr5 idx i6, fr4 idx i5, fr3 idx i4, st2, i3, fr1 idx i3]

lemma cTakePrefix_exec {src cnt dst flag t1 : Fin K}
    (h12 : src ≠ cnt) (h13 : src ≠ dst) (h14 : src ≠ flag) (h15 : src ≠ t1)
    (h23 : cnt ≠ dst) (h24 : cnt ≠ flag) (h25 : cnt ≠ t1)
    (h34 : dst ≠ flag) (h35 : dst ≠ t1) (h45 : flag ≠ t1)
    (s : StackState K) :
    ∃ s', CmdExec f cf (cTakePrefix src cnt dst flag t1) s s'
        (25 * (s.stk cnt).length + 3 * ((s.stk dst).length + (s.stk flag).length + (s.stk t1).length) + 35) ∧
      s'.emitted = s.emitted ∧
      s'.stk cnt = [] ∧ s'.stk t1 = [] ∧
      (if (s.stk cnt).length ≤ (s.stk src).length then
        s'.stk flag = [true] ∧ s'.stk dst = (s.stk src).take (s.stk cnt).length ∧
        s'.stk src = (s.stk src).drop (s.stk cnt).length
      else
        s'.stk flag = [] ∧ s'.stk dst = [] ∧ s'.stk src = []) ∧
      (∀ idx, idx ≠ src → idx ≠ cnt → idx ≠ dst → idx ≠ flag → idx ≠ t1 → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1d, fr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨st2, e2, em2, h2f, fr2⟩ := cClear_exec (f := f) (cf := cf) flag st1
  have e3 := CmdExec.op (f := f) (cf := cf) (.push flag true) st2
  set st3 := applyStackOp f (.push flag true) st2
  obtain ⟨st4, e4, em4, h4t1, fr4⟩ := cClear_exec (f := f) (cf := cf) t1 st3
  -- Loop consuming cnt
  have hloop : ∀ (c w : Bits) (st : StackState K),
      st.stk cnt = c → st.stk src = w → st.stk flag = [true] →
      ∃ st', CmdExec f cf (.whileNE cnt (.seq (cPop cnt) (.branch src
        (.seq (cClear flag) (cClear cnt))
        (.seq (cPop src) (cPush t1 false))
        (.seq (cPop src) (cPush t1 true))))) st st' (12 * c.length + 10) ∧
        st'.emitted = st.emitted ∧
        st'.stk cnt = [] ∧
        (st'.stk t1).length ≤ (st.stk t1).length + c.length ∧
        (if c.length ≤ w.length then
          st'.stk flag = [true] ∧
          st'.stk t1 = (w.take c.length).reverse ++ st.stk t1 ∧
          st'.stk src = w.drop c.length
        else
          st'.stk flag = [] ∧ st'.stk src = []) ∧
        (∀ idx, idx ≠ src → idx ≠ cnt → idx ≠ flag → idx ≠ t1 → st'.stk idx = st.stk idx) := by
    intro c
    induction c with
    | nil =>
      intro w st hc hw hfl
      refine ⟨st, (CmdExec.whileEmpty hc).mono (by omega), rfl, hc, by simp, ?_, fun _ _ _ _ _ => rfl⟩
      simp [hfl, hw]
    | cons _ cr ih =>
      intro w st hc hw hfl
      have hne : st.stk cnt ≠ [] := by rw [hc]; simp
      have ep := CmdExec.op (f := f) (cf := cf) (.pop cnt) st
      set sta := applyStackOp f (.pop cnt) st
      have hsta_c : sta.stk cnt = cr := by simp [sta, applyStackOp, hc]
      have hsta_s : sta.stk src = w := by simp [sta, applyStackOp, h12, hw]
      have hsta_f : sta.stk flag = [true] := by simp [sta, applyStackOp, h24.symm, hfl]
      cases w with
      | nil =>
        obtain ⟨stb, eb, emb, hbf, frb⟩ := cClear_exec (f := f) (cf := cf) flag sta
        obtain ⟨stc, ec, emc, hcc, frc⟩ := cClear_exec (f := f) (cf := cf) cnt stb
        have hstbc : stb.stk cnt = cr := by rw [frb cnt h24, hsta_c]
        refine ⟨stc, (CmdExec.whileStep hne (ep.seq (CmdExec.branchEmpty hsta_s (eb.seq ec)))
          (CmdExec.whileEmpty hcc)).mono
          (by rw [hsta_f, hstbc]; simp [stackOpCost]; omega),
          by simp [emc, emb, sta, applyStackOp], hcc,
          by rw [frc t1 h25.symm, frb t1 h45.symm]; simp [sta, applyStackOp, h25.symm],
          by simp [frc flag h24.symm, hbf, frc src h12, frb src h14, hsta_s],
          fun idx i1 i2 i3 i4 => by rw [frc idx i2, frb idx i3]; simp [sta, applyStackOp, i2]⟩
      | cons b wr =>
        set stb := applyStackOp f (.push t1 b) (applyStackOp f (.pop src) sta)
        have hbr : CmdExec f cf (.branch src
            (.seq (cClear flag) (cClear cnt))
            (.seq (cPop src) (cPush t1 false))
            (.seq (cPop src) (cPush t1 true))) sta stb 6 := by
          have es := (CmdExec.op (f := f) (cf := cf) (.pop src) sta).seq
            (CmdExec.op (f := f) (cf := cf) (.push t1 b) _)
          cases b
          · exact (CmdExec.branchFalse hsta_s es).mono (by simp [stackOpCost])
          · exact (CmdExec.branchTrue hsta_s es).mono (by simp [stackOpCost])
        have hstb_c : stb.stk cnt = cr := by simp [stb, applyStackOp, h25, h12.symm, hsta_c]
        have hstb_s : stb.stk src = wr := by simp [stb, applyStackOp, h15, hsta_s]
        have hstb_f : stb.stk flag = [true] := by simp [stb, applyStackOp, h45, h14.symm, hsta_f]
        have hstb_t1 : stb.stk t1 = b :: st.stk t1 := by simp [stb, applyStackOp, h15.symm, sta, h25.symm]
        obtain ⟨st', ex', em', hc', hl', hres', fr'⟩ := ih wr stb hstb_c hstb_s hstb_f
        refine ⟨st', (CmdExec.whileStep hne (ep.seq hbr) ex').mono (by simp [stackOpCost]; omega),
          by simp [em', stb, sta, applyStackOp], hc',
          by rw [hstb_t1] at hl'; simp at hl' ⊢; omega, ?_, ?_⟩
        · by_cases hle : cr.length ≤ wr.length
          · have hle' : (cr.length + 1) ≤ (wr.length + 1) := by omega
            simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
            rcases hres' with ⟨hf', ht1', hs'⟩
            refine ⟨hf', ?_, by simpa using hs'⟩
            rw [ht1', hstb_t1]; simp
          · have hle' : ¬((cr.length + 1) ≤ (wr.length + 1)) := by omega
            simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
            exact hres'
        · intro idx i1 i2 i3 i4; rw [fr' idx i1 i2 i3 i4]; simp [stb, sta, applyStackOp, i1, i2, i4]
  have hst4_c : st4.stk cnt = s.stk cnt := by
    rw [fr4 cnt h25]; simp [st3, applyStackOp, h24, fr2 cnt h24, fr1 cnt h23]
  have hst4_s : st4.stk src = s.stk src := by
    rw [fr4 src h15]; simp [st3, applyStackOp, h14, fr2 src h14, fr1 src h13]
  have hst4_f : st4.stk flag = [true] := by
    rw [fr4 flag h45]; simp [st3, applyStackOp, h2f]
  have hst4_d : st4.stk dst = [] := by
    rw [fr4 dst h35]; simp [st3, applyStackOp, h34, fr2 dst h34, h1d]
  have hst1_f : st1.stk flag = s.stk flag := fr1 flag h34.symm
  have hst3_t1 : st3.stk t1 = s.stk t1 := by simp [st3, applyStackOp, h45.symm, fr2 t1 h45.symm, fr1 t1 h35.symm]
  obtain ⟨st5, e5, em5, h5c, h5l, h5res, fr5⟩ := hloop (s.stk cnt) (s.stk src) st4 hst4_c hst4_s hst4_f
  rw [h4t1, List.length_nil, Nat.zero_add] at h5l
  by_cases hle : (s.stk cnt).length ≤ (s.stk src).length
  · simp only [hle, ↓reduceIte] at h5res
    rcases h5res with ⟨h5f, h5t1, h5s⟩
    obtain ⟨st6, e6, em6, h6t1, h6d, fr6⟩ := cRevMove_exec (f := f) (cf := cf) h35.symm st5
    have hbr := CmdExec.branchTrue (ce := cClear t1) (cf' := cClear t1) h5f e6
    refine ⟨st6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq hbr))))).mono
      (by rw [hst1_f, hst3_t1]; simp [stackOpCost]; omega),
      by simp [em6, em5, em4, st3, applyStackOp, em2, em1],
      by rw [fr6 cnt h25 h23, h5c], h6t1, ?_, ?_⟩
    · simp only [hle, ↓reduceIte]
      refine ⟨by rw [fr6 flag h45 h34.symm, h5f], ?_, by rw [fr6 src h15 h13, h5s]⟩
      rw [h6d, h5t1, h4t1, fr5 dst h13.symm h23.symm h34 h35, hst4_d]; simp
    · intro idx i1 i2 i3 i4 i5
      rw [fr6 idx i5 i3, fr5 idx i1 i2 i4 i5, fr4 idx i5]
      simp [st3, applyStackOp, i4, fr2 idx i4, fr1 idx i3]
  · simp only [hle, ↓reduceIte] at h5res
    obtain ⟨st6, e6, em6, h6t1, fr6⟩ := cClear_exec (f := f) (cf := cf) t1 st5
    have hbr := CmdExec.branchEmpty (cf' := cClear t1) (ct := cRevMove t1 dst) h5res.1 e6
    refine ⟨st6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq hbr))))).mono
      (by rw [hst1_f, hst3_t1]; simp [stackOpCost]; omega),
      by simp [em6, em5, em4, st3, applyStackOp, em2, em1],
      by rw [fr6 cnt h25, h5c], h6t1, ?_, ?_⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨by rw [fr6 flag h45, h5res.1],
        by rw [fr6 dst h35, fr5 dst h13.symm h23.symm h34 h35, hst4_d],
        by rw [fr6 src h15, h5res.2]⟩
    · intro idx i1 i2 i3 i4 i5
      rw [fr6 idx i5, fr5 idx i1 i2 i4 i5, fr4 idx i5]
      simp [st3, applyStackOp, i4, fr2 idx i4, fr1 idx i3]

lemma cUnpackOne_exec {src dst flag t1 t2 lf : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ flag) (h14 : src ≠ t1) (h15 : src ≠ t2) (h16 : src ≠ lf)
    (h23 : dst ≠ flag) (h24 : dst ≠ t1) (h25 : dst ≠ t2) (h26 : dst ≠ lf)
    (h34 : flag ≠ t1) (h35 : flag ≠ t2) (h36 : flag ≠ lf)
    (h45 : t1 ≠ t2) (h46 : t1 ≠ lf) (h56 : t2 ≠ lf)
    (s : StackState K) :
    ∃ s', CmdExec f cf (cUnpackOne src dst flag t1 t2 lf) s s'
        (50 * (s.stk src).length +
          3 * ((s.stk dst).length + (s.stk flag).length + (s.stk t1).length + (s.stk t2).length + (s.stk lf).length) + 75) ∧
      s'.emitted = s.emitted ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧ s'.stk lf = [] ∧
      (match unpackOneSpec (s.stk src) with
        | some (w, rest) => s'.stk flag = [true] ∧ s'.stk dst = w ∧ s'.stk src = rest
        | none => s'.stk flag = [] ∧ s'.stk dst = [] ∧ (s'.stk src).length ≤ (s.stk src).length) ∧
      (∀ idx, idx ≠ src → idx ≠ dst → idx ≠ flag → idx ≠ t1 → idx ≠ t2 → idx ≠ lf → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1d, fr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨st2, e2, em2, h2f, fr2⟩ := cClear_exec (f := f) (cf := cf) flag st1
  obtain ⟨st3, e3, em3, h3t1, fr3⟩ := cClear_exec (f := f) (cf := cf) t1 st2
  obtain ⟨st4, e4, em4, h4t2, fr4⟩ := cClear_exec (f := f) (cf := cf) t2 st3
  obtain ⟨st5, e5, em5, h5lf, fr5⟩ := cClear_exec (f := f) (cf := cf) lf st4
  have e6 := CmdExec.op (f := f) (cf := cf) (.push lf true) st5
  set st6 := applyStackOp f (.push lf true) st5
  -- Phase 1 loop: consumes leading trues of src into t1
  have hloop1 : ∀ (w : Bits) (st : StackState K),
      st.stk src = w → st.stk lf = [true] →
      ∃ st', CmdExec f cf (.whileNE lf (.branch src (cClear lf) (cClear lf) (.seq (cPop src) (cPush t1 true))))
        st st' (10 * w.length + 12) ∧
        st'.emitted = st.emitted ∧
        st'.stk lf = [] ∧
        st'.stk src = (splitOnes w).2 ∧
        st'.stk t1 = ones (splitOnes w).1 ++ st.stk t1 ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ lf → st'.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st hw hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      obtain ⟨sta, ea, ema, ha_lf, fra⟩ := cClear_exec (f := f) (cf := cf) lf st
      refine ⟨sta, (CmdExec.whileStep hne (CmdExec.branchEmpty hw ea) (CmdExec.whileEmpty ha_lf)).mono (by rw [hlf]; simp),
        ema, ha_lf, by rw [fra src h16, hw]; rfl, by rw [fra t1 h46]; simp [splitOnes, ones],
        fun idx _ _ i3 => fra idx i3⟩
    | cons b wr ih =>
      intro st hw hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      cases b with
      | false =>
        obtain ⟨sta, ea, ema, ha_lf, fra⟩ := cClear_exec (f := f) (cf := cf) lf st
        refine ⟨sta, (CmdExec.whileStep hne (CmdExec.branchFalse hw ea) (CmdExec.whileEmpty ha_lf)).mono (by rw [hlf]; simp),
          ema, ha_lf, by rw [fra src h16, hw]; rfl, by rw [fra t1 h46]; simp [splitOnes, ones],
          fun idx _ _ i3 => fra idx i3⟩
      | true =>
        have es := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
          (CmdExec.op (f := f) (cf := cf) (.push t1 true) _)
        set sta := applyStackOp f (.push t1 true) (applyStackOp f (.pop src) st)
        have hsta_s : sta.stk src = wr := by simp [sta, applyStackOp, h14, hw]
        have hsta_lf : sta.stk lf = [true] := by simp [sta, applyStackOp, h46.symm, h16.symm, hlf]
        have hsta_t1 : sta.stk t1 = true :: st.stk t1 := by simp [sta, applyStackOp, h14.symm]
        obtain ⟨st', ex', em', hlf', hs', ht1', fr'⟩ := ih sta hsta_s hsta_lf
        refine ⟨st', (CmdExec.whileStep hne (CmdExec.branchTrue hw es) ex').mono (by simp [stackOpCost]; omega),
          by simp [em', sta, applyStackOp], hlf', hs', ?_, ?_⟩
        · rw [ht1', hsta_t1]; simp only [splitOnes, ones, List.replicate_succ, List.cons_append]
          rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append]
        · intro idx i1 i2 i3; rw [fr' idx i1 i2 i3]; simp [sta, applyStackOp, i1, i2]
  have hst6_s : st6.stk src = s.stk src := by
    simp [st6, applyStackOp, h16, fr5 src h16, fr4 src h15, fr3 src h14, fr2 src h13, fr1 src h12]
  have hst6_lf : st6.stk lf = [true] := by simp [st6, applyStackOp, h5lf]
  have hst6_t1 : st6.stk t1 = [] := by
    simp [st6, applyStackOp, h46, fr5 t1 h46, fr4 t1 h45, h3t1]
  have hst6_t2 : st6.stk t2 = [] := by simp [st6, applyStackOp, h56, fr5 t2 h56, h4t2]
  have hst6_d : st6.stk dst = [] := by
    simp [st6, applyStackOp, h26, fr5 dst h26, fr4 dst h25, fr3 dst h24, fr2 dst h23, h1d]
  have hst6_f : st6.stk flag = [] := by
    simp [st6, applyStackOp, h36, fr5 flag h36, fr4 flag h35, fr3 flag h34, h2f]
  have hst1_f : st1.stk flag = s.stk flag := fr1 flag h23.symm
  have hst2_t1 : st2.stk t1 = s.stk t1 := by rw [fr2 t1 h34.symm, fr1 t1 h24.symm]
  have hst3_t2 : st3.stk t2 = s.stk t2 := by rw [fr3 t2 h45.symm, fr2 t2 h35.symm, fr1 t2 h25.symm]
  have hst4_lf : st4.stk lf = s.stk lf := by rw [fr4 lf h56.symm, fr3 lf h46.symm, fr2 lf h36.symm, fr1 lf h26.symm]
  obtain ⟨st7, e7, em7, h7lf, h7s, h7t1, fr7⟩ := hloop1 (s.stk src) st6 hst6_s hst6_lf
  rw [hst6_t1, List.append_nil] at h7t1
  have hspl := splitOnes_length (s.stk src)
  set sp := splitOnes (s.stk src)
  -- Phase 2: branch on st7.stk src = sp.2
  cases hsp2 : sp.2 with
  | nil =>
    have h7s' : st7.stk src = [] := h7s.trans hsp2
    obtain ⟨st8, e8, em8, h8t1, fr8⟩ := cClear_exec (f := f) (cf := cf) t1 st7
    refine ⟨st8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (CmdExec.branchEmpty h7s' e8)))))))).mono
      (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, h7t1]; simp [stackOpCost, ones]; omega),
      by simp [em8, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
      h8t1, by rw [fr8 t2 h45.symm, fr7 t2 h15.symm h45.symm h56, hst6_t2],
      by rw [fr8 lf h46.symm, h7lf], ?_, ?_⟩
    · have hsp2' : (splitOnes (s.stk src)).2 = [] := hsp2
      simp only [unpackOneSpec, hsp2']
      exact ⟨by rw [fr8 flag h34, fr7 flag h13.symm h34 h36, hst6_f],
        by rw [fr8 dst h24, fr7 dst h12.symm h24 h26, hst6_d],
        by rw [fr8 src h14, h7s']; simp⟩
    · intro idx i1 i2 i3 i4 i5 i6
      rw [fr8 idx i4, fr7 idx i1 i4 i6]
      simp [st6, applyStackOp, i6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]
  | cons b tail =>
    cases b with
    | true =>
      have h7s' : st7.stk src = true :: tail := h7s.trans hsp2
      obtain ⟨st8, e8, em8, h8t1, fr8⟩ := cClear_exec (f := f) (cf := cf) t1 st7
      refine ⟨st8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (CmdExec.branchTrue h7s' e8)))))))).mono
        (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, h7t1]; simp [stackOpCost, ones]; omega),
        by simp [em8, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
        h8t1, by rw [fr8 t2 h45.symm, fr7 t2 h15.symm h45.symm h56, hst6_t2],
        by rw [fr8 lf h46.symm, h7lf], ?_, ?_⟩
      · have hsp2' : (splitOnes (s.stk src)).2 = true :: tail := hsp2
        simp only [unpackOneSpec, hsp2']
        exact ⟨by rw [fr8 flag h34, fr7 flag h13.symm h34 h36, hst6_f],
          by rw [fr8 dst h24, fr7 dst h12.symm h24 h26, hst6_d],
          by rw [fr8 src h14, h7s']; have : sp.2.length ≤ (s.stk src).length := by omega
             rw [hsp2] at this; exact this⟩
      · intro idx i1 i2 i3 i4 i5 i6
        rw [fr8 idx i4, fr7 idx i1 i4 i6]
        simp [st6, applyStackOp, i6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]
    | false =>
      have h7s' : st7.stk src = false :: tail := h7s.trans hsp2
      -- pop src, push flag true, then run exact same takePrefix body with cnt=t1, t1=t2!
      have ea := CmdExec.op (f := f) (cf := cf) (.pop src) st7
      set sta := applyStackOp f (.pop src) st7
      have eb := CmdExec.op (f := f) (cf := cf) (.push flag true) sta
      set stb := applyStackOp f (.push flag true) sta
      -- Inner loop consuming t1
      have hloop2 : ∀ (c w : Bits) (st : StackState K),
          st.stk t1 = c → st.stk src = w → st.stk flag = [true] →
          ∃ st', CmdExec f cf (.whileNE t1 (.seq (cPop t1) (.branch src
            (.seq (cClear flag) (cClear t1))
            (.seq (cPop src) (cPush t2 false))
            (.seq (cPop src) (cPush t2 true))))) st st' (12 * c.length + 10) ∧
            st'.emitted = st.emitted ∧
            st'.stk t1 = [] ∧
            (st'.stk t2).length ≤ (st.stk t2).length + c.length ∧
            (if c.length ≤ w.length then
              st'.stk flag = [true] ∧
              st'.stk t2 = (w.take c.length).reverse ++ st.stk t2 ∧
              st'.stk src = w.drop c.length
            else
              st'.stk flag = [] ∧ st'.stk src = []) ∧
            (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ flag → idx ≠ t2 → st'.stk idx = st.stk idx) := by
        intro c
        induction c with
        | nil =>
          intro w st hc hw hfl
          exact ⟨st, (CmdExec.whileEmpty hc).mono (by omega), rfl, hc, by simp, by simp [hfl, hw], fun _ _ _ _ _ => rfl⟩
        | cons _ cr ih =>
          intro w st hc hw hfl
          have hne : st.stk t1 ≠ [] := by rw [hc]; simp
          have ep := CmdExec.op (f := f) (cf := cf) (.pop t1) st
          set su := applyStackOp f (.pop t1) st
          have hsu_c : su.stk t1 = cr := by simp [su, applyStackOp, hc]
          have hsu_s : su.stk src = w := by simp [su, applyStackOp, h14, hw]
          have hsu_f : su.stk flag = [true] := by simp [su, applyStackOp, h34, hfl]
          cases w with
          | nil =>
            obtain ⟨sv, ev, emv, hvf, frv⟩ := cClear_exec (f := f) (cf := cf) flag su
            obtain ⟨sw, ew, emw, hwc, frw⟩ := cClear_exec (f := f) (cf := cf) t1 sv
            have hsvc : sv.stk t1 = cr := by rw [frv t1 h34.symm, hsu_c]
            refine ⟨sw, (CmdExec.whileStep hne (ep.seq (CmdExec.branchEmpty hsu_s (ev.seq ew)))
              (CmdExec.whileEmpty hwc)).mono
              (by rw [hsu_f, hsvc]; simp [stackOpCost]; omega),
              by simp [emw, emv, su, applyStackOp], hwc,
              by rw [frw t2 h45.symm, frv t2 h35.symm]; simp [su, applyStackOp, h45.symm],
              by simp [frw flag h34, hvf, frw src h14, frv src h13, hsu_s],
              fun idx i1 i2 i3 i4 => by rw [frw idx i2, frv idx i3]; simp [su, applyStackOp, i2]⟩
          | cons bit wr =>
            set sv := applyStackOp f (.push t2 bit) (applyStackOp f (.pop src) su)
            have hbr2 : CmdExec f cf (.branch src
                (.seq (cClear flag) (cClear t1))
                (.seq (cPop src) (cPush t2 false))
                (.seq (cPop src) (cPush t2 true))) su sv 6 := by
              have es := (CmdExec.op (f := f) (cf := cf) (.pop src) su).seq
                (CmdExec.op (f := f) (cf := cf) (.push t2 bit) _)
              cases bit
              · exact (CmdExec.branchFalse hsu_s es).mono (by simp [stackOpCost])
              · exact (CmdExec.branchTrue hsu_s es).mono (by simp [stackOpCost])
            have hsv_c : sv.stk t1 = cr := by simp [sv, applyStackOp, h45, h14.symm, hsu_c]
            have hsv_s : sv.stk src = wr := by simp [sv, applyStackOp, h15, hsu_s]
            have hsv_f : sv.stk flag = [true] := by simp [sv, applyStackOp, h35, h13.symm, hsu_f]
            have hsv_t2 : sv.stk t2 = bit :: st.stk t2 := by simp [sv, applyStackOp, h15.symm, su, h45.symm]
            obtain ⟨st', ex', em', hc', hl', hres', fr'⟩ := ih wr sv hsv_c hsv_s hsv_f
            refine ⟨st', (CmdExec.whileStep hne (ep.seq hbr2) ex').mono (by simp [stackOpCost]; omega),
              by simp [em', sv, su, applyStackOp], hc',
              by rw [hsv_t2] at hl'; simp at hl' ⊢; omega, ?_, ?_⟩
            · by_cases hle : cr.length ≤ wr.length
              · have hle' : cr.length + 1 ≤ wr.length + 1 := by omega
                simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
                rcases hres' with ⟨hf', ht2', hs'⟩
                refine ⟨hf', ?_, by simpa using hs'⟩
                rw [ht2', hsv_t2]; simp
              · have hle' : ¬(cr.length + 1 ≤ wr.length + 1) := by omega
                simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
                exact hres'
            · intro idx i1 i2 i3 i4; rw [fr' idx i1 i2 i3 i4]; simp [sv, su, applyStackOp, i1, i2, i4]
      have hstb_t1 : stb.stk t1 = ones sp.1 := by simp [stb, sta, applyStackOp, h34.symm, h14.symm, h7t1]
      have hstb_s : stb.stk src = tail := by simp [stb, sta, applyStackOp, h13, h7s']
      have hstb_f : stb.stk flag = [true] := by
        simp [stb, sta, applyStackOp, h13.symm, fr7 flag h13.symm h34 h36, hst6_f]
      have hstb_t2 : stb.stk t2 = [] := by
        simp [stb, sta, applyStackOp, h35.symm, h15.symm, fr7 t2 h15.symm h45.symm h56, hst6_t2]
      have hstb_d : stb.stk dst = [] := by
        simp [stb, sta, applyStackOp, h23, h12.symm, fr7 dst h12.symm h24 h26, hst6_d]
      have hstb_lf : stb.stk lf = [] := by simp [stb, sta, applyStackOp, h36.symm, h16.symm, h7lf]
      obtain ⟨stc, ec, emc, hct1, hcl, hcres, frc⟩ := hloop2 (ones sp.1) tail stb hstb_t1 hstb_s hstb_f
      rw [hstb_t2, List.length_nil, Nat.zero_add] at hcl
      have hones_len : (ones sp.1).length = sp.1 := List.length_replicate
      rw [hones_len] at hcl hcres
      by_cases hle : sp.1 ≤ tail.length
      · simp only [hle, ↓reduceIte] at hcres
        rcases hcres with ⟨hcf, hct2, hcs⟩
        obtain ⟨std, ed, emd, hdt2, hdd, frd⟩ := cRevMove_exec (f := f) (cf := cf) h25.symm stc
        have hbr3 := CmdExec.branchTrue (ce := cClear t2) (cf' := cClear t2) hcf ed
        refine ⟨std, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq
          (CmdExec.branchFalse h7s' (ea.seq (eb.seq (ec.seq hbr3))))))))))).mono
          (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, hones_len]; simp [stackOpCost]; omega),
          by simp [emd, emc, stb, sta, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
          by rw [frd t1 h45 h24.symm, hct1], hdt2,
          by rw [frd lf h56.symm h26.symm, frc lf h16.symm h46.symm h36.symm h56.symm, hstb_lf], ?_, ?_⟩
        · have hsp2' : (splitOnes (s.stk src)).2 = false :: tail := hsp2
          have hle' : (splitOnes (s.stk src)).1 ≤ tail.length := hle
          simp only [unpackOneSpec, hsp2', hle', ↓reduceIte]
          refine ⟨by rw [frd flag h35 h23.symm, hcf], ?_, by rw [frd src h15 h12, hcs]⟩
          rw [hdd, hct2, hstb_t2, frc dst h12.symm h24 h23 h25, hstb_d]; simp [sp]
        · intro idx i1 i2 i3 i4 i5 i6
          rw [frd idx i5 i2, frc idx i1 i4 i3 i5]
          simp [stb, sta, applyStackOp, i3, i1, i6, fr7 idx i1 i4 i6, st6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]
      · simp only [hle, ↓reduceIte] at hcres
        obtain ⟨std, ed, emd, hdt2, frd⟩ := cClear_exec (f := f) (cf := cf) t2 stc
        have hbr3 := CmdExec.branchEmpty (cf' := cClear t2) (ct := cRevMove t2 dst) hcres.1 ed
        refine ⟨std, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq
          (CmdExec.branchFalse h7s' (ea.seq (eb.seq (ec.seq hbr3))))))))))).mono
          (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, hones_len]; simp [stackOpCost]; omega),
          by simp [emd, emc, stb, sta, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
          by rw [frd t1 h45, hct1], hdt2,
          by rw [frd lf h56.symm, frc lf h16.symm h46.symm h36.symm h56.symm, hstb_lf], ?_, ?_⟩
        · have hsp2' : (splitOnes (s.stk src)).2 = false :: tail := hsp2
          have hle' : ¬((splitOnes (s.stk src)).1 ≤ tail.length) := hle
          simp only [unpackOneSpec, hsp2', hle', ↓reduceIte]
          exact ⟨by rw [frd flag h35, hcres.1],
            by rw [frd dst h25, frc dst h12.symm h24 h23 h25, hstb_d],
            by rw [frd src h15, hcres.2]; simp⟩
        · intro idx i1 i2 i3 i4 i5 i6
          rw [frd idx i5, frc idx i1 i4 i3 i5]
          simp [stb, sta, applyStackOp, i3, i1, i6, fr7 idx i1 i4 i6, st6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]

lemma cCallFwd_exec {o : Fin 2} {inp out t1 : Fin K}
    (h12 : inp ≠ out) (h13 : inp ≠ t1) (h23 : out ≠ t1) (s : StackState K) :
    ∃ s', CmdExec f cf (cCallFwd o inp out t1) s s'
        (cf o (s.stk inp).length + 10 * (f o (s.stk inp)).length +
          3 * ((s.stk out).length + (s.stk t1).length) + 15) ∧
      s'.emitted = s.emitted ∧
      s'.stk inp = [] ∧
      s'.stk out = f o (s.stk inp) ∧
      s'.stk t1 = [] ∧
      (∀ idx, idx ≠ inp → idx ≠ out → idx ≠ t1 → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1o, fr1⟩ := cClear_exec (f := f) (cf := cf) out s
  obtain ⟨st2, e2, em2, h2t1, fr2⟩ := cClear_exec (f := f) (cf := cf) t1 st1
  have e3 := CmdExec.op (f := f) (cf := cf) (.call o inp t1) st2
  set st3 := applyStackOp f (.call o inp t1) st2
  obtain ⟨st4, e4, em4, h4t1, h4o, fr4⟩ := cRevMove_exec (f := f) (cf := cf) h23.symm st3
  have hst2_inp : st2.stk inp = s.stk inp := by rw [fr2 inp h13, fr1 inp h12]
  have hst3_t1 : st3.stk t1 = (f o (s.stk inp)).reverse := by
    simp [st3, applyStackOp, h13.symm, hst2_inp, h2t1]
  have hst3_out : st3.stk out = [] := by
    simp [st3, applyStackOp, h23, h12.symm, fr2 out h23, h1o]
  refine ⟨st4, (e1.seq (e2.seq (e3.seq e4))).mono
    (by rw [fr1 t1 h23.symm, hst3_t1]; simp [stackOpCost, hst2_inp]; omega),
    by simp [em4, st3, applyStackOp, em2, em1],
    by rw [fr4 inp h13 h12]; simp [st3, applyStackOp, h13],
    by rw [h4o, hst3_t1, hst3_out]; simp,
    h4t1,
    fun idx i1 i2 i3 => by rw [fr4 idx i3 i2]; simp [st3, applyStackOp, i3, i1, fr2 idx i3, fr1 idx i2]⟩

lemma cPowLoop_exec {base acc dst t1 t2 : Fin K}
    (h12 : base ≠ acc) (h13 : base ≠ dst) (h14 : base ≠ t1) (h15 : base ≠ t2)
    (h23 : acc ≠ dst) (h24 : acc ≠ t1) (h25 : acc ≠ t2)
    (h34 : dst ≠ t1) (h35 : dst ≠ t2) (h45 : t1 ≠ t2)
    (exp : Nat) :
    ∀ (s : StackState K) (B : Nat),
      s.stk base = ones B → s.stk acc = ones 1 →
      s.stk dst = [] → s.stk t1 = [] → s.stk t2 = [] →
      ∃ s', CmdExec f cf (cPowLoop base acc dst t1 t2 exp) s s'
          (60 * (exp + 1) * (B + 1) ^ (exp + 1)) ∧
        s'.emitted = s.emitted ∧
        s'.stk base = ones B ∧
        s'.stk acc = ones (B ^ exp) ∧
        s'.stk dst = [] ∧ s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
        (∀ idx, idx ≠ acc → idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  induction exp with
  | zero =>
    intro s B hb ha hd ht1 ht2
    exact ⟨s, (CmdExec.skip s).mono (by omega), rfl, hb, by simpa using ha, hd, ht1, ht2, fun _ _ _ _ _ => rfl⟩
  | succ e ih =>
    intro s B hb ha hd ht1 ht2
    obtain ⟨st1, e1, em1, h1b, h1a, h1d, h1t1, h1t2, fr1⟩ := ih s B hb ha hd ht1 ht2
    -- Inner multiply loop: pops acc (k times), prepends base (ones B) onto dst
    have hmul : ∀ (k : Nat) (st : StackState K),
        st.stk base = ones B → st.stk acc = ones k →
        st.stk t1 = [] → st.stk t2 = [] →
        ∃ st', CmdExec f cf (.whileNE acc (.seq (cPop acc) (cPrependCopy base dst t1 t2))) st st'
            (k * (40 * B + 15) + 1) ∧
          st'.emitted = st.emitted ∧
          st'.stk acc = [] ∧
          st'.stk dst = ones (k * B) ++ st.stk dst ∧
          st'.stk t1 = [] ∧ st'.stk t2 = [] ∧
          (∀ idx, idx ≠ acc → idx ≠ dst → idx ≠ t1 → idx ≠ t2 → st'.stk idx = st.stk idx) := by
      intro k
      induction k with
      | zero =>
        intro st _ ha' ht1' ht2'
        exact ⟨st, (CmdExec.whileEmpty ha').mono (by simp), rfl, ha', by simp [ones], ht1', ht2', fun _ _ _ _ _ => rfl⟩
      | succ m ihm =>
        intro st hb' ha' ht1' ht2'
        have hne : st.stk acc ≠ [] := by rw [ha']; simp [ones, List.replicate_succ]
        have ep := CmdExec.op (f := f) (cf := cf) (.pop acc) st
        set sta := applyStackOp f (.pop acc) st
        have hsta_b : sta.stk base = ones B := by simp [sta, applyStackOp, h12, hb']
        have hsta_a : sta.stk acc = ones m := by simp [sta, applyStackOp, ha', ones, List.replicate_succ]
        have hsta_t1 : sta.stk t1 = [] := by simp [sta, applyStackOp, h24.symm, ht1']
        have hsta_t2 : sta.stk t2 = [] := by simp [sta, applyStackOp, h25.symm, ht2']
        obtain ⟨stb, eb, emb, hbd, hbt1, hbt2, frb⟩ := cPrependCopy_exec (f := f) (cf := cf)
          h13 h14 h15 h34 h35 h45 sta hsta_t1 hsta_t2
        have hstb_b : stb.stk base = ones B := by rw [frb base h13 h14 h15, hsta_b]
        have hstb_a : stb.stk acc = ones m := by rw [frb acc h23 h24 h25, hsta_a]
        obtain ⟨st', ex', em', ha'', hd'', ht1'', ht2'', fr'⟩ := ihm stb hstb_b hstb_a hbt1 hbt2
        have hblen : (sta.stk base).length = B := by rw [hsta_b]; simp [ones]
        refine ⟨st', (CmdExec.whileStep hne (ep.seq eb) ex').mono
          (by rw [hblen]; simp [stackOpCost]; nlinarith),
          by simp [em', emb, sta, applyStackOp], ha'', ?_, ht1'', ht2'', ?_⟩
        · rw [hd'', hbd, hsta_b]
          have hstad : sta.stk dst = st.stk dst := by simp [sta, applyStackOp, h23.symm]
          rw [hstad, ← List.append_assoc]
          congr 1
          simp only [ones, ← List.replicate_add]
          congr 1; ring
        · intro idx i1 i2 i3 i4; rw [fr' idx i1 i2 i3 i4, frb idx i2 i3 i4]; simp [sta, applyStackOp, i1]
    obtain ⟨st2, e2, em2, h2a, h2d, h2t1, h2t2, fr2⟩ := hmul (B ^ e) st1 h1b h1a h1t1 h1t2
    rw [h1d, List.append_nil] at h2d
    obtain ⟨st3, e3, em3, h3d, h3a, fr3⟩ := cRevMove_exec (f := f) (cf := cf) h23.symm st2
    have hpow_eq : B ^ e * B = B ^ (e + 1) := by rw [pow_succ]
    have h2d_len : (st2.stk dst).length = B ^ (e + 1) := by rw [h2d, hpow_eq]; simp [ones]
    have hbound : 60 * (e + 1) * (B + 1) ^ (e + 1) + 1 +
        (B ^ e * (40 * B + 15) + 1 + 1 + (10 * B ^ (e + 1) + 1)) ≤
        60 * (e + 1 + 1) * (B + 1) ^ (e + 1 + 1) := by
      have h1 : B ^ e ≤ (B + 1) ^ e := Nat.pow_le_pow_left (Nat.le_succ B) e
      have h2 : B ^ (e + 1) ≤ (B + 1) ^ (e + 1) := Nat.pow_le_pow_left (Nat.le_succ B) (e + 1)
      have h3 : (B + 1) ^ (e + 1) ≤ (B + 1) ^ (e + 2) := Nat.pow_le_pow_right (Nat.succ_pos B) (by omega)
      have h4 : 1 ≤ (B + 1) ^ (e + 1) := Nat.one_le_pow _ _ (Nat.succ_pos B)
      have h5 : B ^ e * (40 * B + 15) ≤ 40 * (B + 1) ^ (e + 1) := by
        calc B ^ e * (40 * B + 15) ≤ (B + 1) ^ e * (40 * (B + 1)) :=
              Nat.mul_le_mul h1 (by omega)
          _ = 40 * (B + 1) ^ (e + 1) := by rw [pow_succ]; ring
      have h6 : (B + 1) ^ (e + 1 + 1) = (B + 1) ^ (e + 1) * (B + 1) := pow_succ _ _
      nlinarith
    refine ⟨st3, (e1.seq (e2.seq e3)).mono (by rw [h2d_len]; exact hbound),
      by rw [em3, em2, em1],
      by rw [fr3 base h13 h12, fr2 base h12 h13 h14 h15, h1b],
      by rw [h3a, h2d, hpow_eq, h2a]; simp [ones],
      h3d,
      by rw [fr3 t1 h34.symm h24.symm, h2t1],
      by rw [fr3 t2 h35.symm h25.symm, h2t2],
      fun idx i1 i2 i3 i4 => by rw [fr3 idx i2 i1, fr2 idx i1 i2 i3 i4, fr1 idx i1 i2 i3 i4]⟩

lemma cRepeatCopy_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (c : Nat) :
    ∀ (s : StackState K) (M : Nat),
      s.stk src = ones M → s.stk t1 = [] → s.stk t2 = [] →
      ∃ s', CmdExec f cf (cRepeatCopy src dst t1 t2 c) s s' (c * (40 * M + 15)) ∧
        s'.emitted = s.emitted ∧
        s'.stk dst = ones (c * M) ++ s.stk dst ∧
        s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
        (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  induction c with
  | zero =>
    intro s _ _ ht1 ht2
    exact ⟨s, (CmdExec.skip s).mono (by omega), rfl, by simp [ones], ht1, ht2, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro s M hs ht1 ht2
    obtain ⟨st1, e1, em1, h1d, h1t1, h1t2, fr1⟩ := ih s M hs ht1 ht2
    have hst1_s : st1.stk src = ones M := by rw [fr1 src h12 h13 h14, hs]
    obtain ⟨st2, e2, em2, h2d, h2t1, h2t2, fr2⟩ := cPrependCopy_exec (f := f) (cf := cf)
      h12 h13 h14 h23 h24 h34 st1 h1t1 h1t2
    have hmlen : (st1.stk src).length = M := by rw [hst1_s]; simp [ones]
    refine ⟨st2, (e1.seq e2).mono (by rw [hmlen]; nlinarith), em2.trans em1, ?_, h2t1, h2t2, ?_⟩
    · rw [h2d, hst1_s, h1d, ← List.append_assoc]
      congr 1; simp only [ones, ← List.replicate_add]; congr 1; ring
    · intro idx i1 i2 i3; rw [fr2 idx i1 i2 i3, fr1 idx i1 i2 i3]

lemma cComputeBudget_exec {src dst base acc t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ base) (h14 : src ≠ acc) (h15 : src ≠ t1) (h16 : src ≠ t2)
    (h23 : dst ≠ base) (h24 : dst ≠ acc) (h25 : dst ≠ t1) (h26 : dst ≠ t2)
    (h34 : base ≠ acc) (h35 : base ≠ t1) (h36 : base ≠ t2)
    (h45 : acc ≠ t1) (h46 : acc ≠ t2) (h56 : t1 ≠ t2)
    (coeff exp : Nat) (s : StackState K) :
    ∃ s', CmdExec f cf (cComputeBudget coeff exp src dst base acc t1 t2) s s'
        ((60 * (exp + 1) * 2 ^ (exp + 1) + 55 * coeff + 60) * ((s.stk src).length + 1) ^ (exp + 1) +
          3 * ((s.stk dst).length + (s.stk base).length + (s.stk acc).length +
            (s.stk t1).length + (s.stk t2).length) + 40) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = ones (budget coeff exp (s.stk src).length) ∧
      s'.stk base = [] ∧ s'.stk acc = [] ∧ s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ base → idx ≠ acc → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1d, fr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨st2, e2, em2, h2b, fr2⟩ := cClear_exec (f := f) (cf := cf) base st1
  obtain ⟨st3, e3, em3, h3a, fr3⟩ := cClear_exec (f := f) (cf := cf) acc st2
  obtain ⟨st4, e4, em4, h4t1, fr4⟩ := cClear_exec (f := f) (cf := cf) t1 st3
  obtain ⟨st5, e5, em5, h5t2, fr5⟩ := cClear_exec (f := f) (cf := cf) t2 st4
  -- Loop counting src.length into base and moving src reversed to t1
  have hcnt : ∀ (w : Bits) (st : StackState K), st.stk src = w →
      ∃ st', CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush t1 false, cPush base true])
        (cSeqs [cPop src, cPush t1 true, cPush base true]))) st st' (13 * w.length + 1) ∧
        st'.emitted = st.emitted ∧
        st'.stk src = [] ∧
        st'.stk t1 = w.reverse ++ st.stk t1 ∧
        st'.stk base = ones w.length ++ st.stk base ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ base → st'.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil => intro st hw; exact ⟨st, CmdExec.whileEmpty hw, rfl, hw, by simp, by simp [ones], fun _ _ _ _ => rfl⟩
    | cons b wr ih =>
      intro st hw
      have hne : st.stk src ≠ [] := by rw [hw]; simp
      set sta := applyStackOp f (.push base true) (applyStackOp f (.push t1 b) (applyStackOp f (.pop src) st))
      have hbr : CmdExec f cf (.branch src .skip
          (cSeqs [cPop src, cPush t1 false, cPush base true])
          (cSeqs [cPop src, cPush t1 true, cPush base true])) st sta 10 := by
        have es := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
          ((CmdExec.op (f := f) (cf := cf) (.push t1 b) _).seq (CmdExec.op (f := f) (cf := cf) (.push base true) _))
        cases b
        · exact (CmdExec.branchFalse hw es).mono (by simp [stackOpCost])
        · exact (CmdExec.branchTrue hw es).mono (by simp [stackOpCost])
      have hsta_s : sta.stk src = wr := by simp [sta, applyStackOp, h13, h15, hw]
      obtain ⟨st', ex', em', hs', ht1', hb', fr'⟩ := ih sta hsta_s
      refine ⟨st', (CmdExec.whileStep hne hbr ex').mono (by simp; omega),
        by simp [em', sta, applyStackOp], hs',
        by rw [ht1']; simp [sta, applyStackOp, h35.symm, h15.symm],
        by
          rw [hb']
          have hst_b : sta.stk base = true :: st.stk base := by
            simp [sta, applyStackOp, h35, h13.symm]
          rw [hst_b]
          simp only [ones, List.length_cons, List.replicate_succ, List.cons_append]
          rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append],
        fun idx i1 i2 i3 => by rw [fr' idx i1 i2 i3]; simp [sta, applyStackOp, i1, i2, i3]⟩
  have hst5_s : st5.stk src = s.stk src := by
    rw [fr5 src h16, fr4 src h15, fr3 src h14, fr2 src h13, fr1 src h12]
  have hst5_b : st5.stk base = [] := by rw [fr5 base h36, fr4 base h35, fr3 base h34, h2b]
  have hst5_a : st5.stk acc = [] := by rw [fr5 acc h46, fr4 acc h45, h3a]
  have hst5_d : st5.stk dst = [] := by rw [fr5 dst h26, fr4 dst h25, fr3 dst h24, fr2 dst h23, h1d]
  have hst5_t1 : st5.stk t1 = [] := by rw [fr5 t1 h56, h4t1]
  obtain ⟨st6, e6, em6, h6s, h6t1, h6b, fr6⟩ := hcnt (s.stk src) st5 hst5_s
  obtain ⟨st7, e7, em7, h7t1, h7s, fr7⟩ := cRevMove_exec (f := f) (cf := cf) h15.symm st6
  have e8 := CmdExec.op (f := f) (cf := cf) (.push base true) st7
  set st8 := applyStackOp f (.push base true) st7
  have e9 := CmdExec.op (f := f) (cf := cf) (.push acc true) st8
  set st9 := applyStackOp f (.push acc true) st8
  set N := (s.stk src).length
  have hst9_b : st9.stk base = ones (N + 1) := by
    simp [st9, st8, applyStackOp, h34, fr7 base h35 h13.symm, h6b, hst5_b, ones, List.replicate_succ]
  have hst9_a : st9.stk acc = ones 1 := by
    simp [st9, st8, applyStackOp, h34.symm, fr7 acc h45 h14.symm, fr6 acc h14.symm h45 h34.symm, hst5_a, ones]
  have hst9_d : st9.stk dst = [] := by
    simp [st9, st8, applyStackOp, h24, h23, fr7 dst h25 h12.symm, fr6 dst h12.symm h25 h23, hst5_d]
  have hst9_t1 : st9.stk t1 = [] := by simp [st9, st8, applyStackOp, h45.symm, h35.symm, h7t1]
  have hst9_t2 : st9.stk t2 = [] := by
    simp [st9, st8, applyStackOp, h46.symm, h36.symm, fr7 t2 h56.symm h16.symm, fr6 t2 h16.symm h56.symm h36.symm, h5t2]
  obtain ⟨st10, e10, em10, h10b, h10a, h10d, h10t1, h10t2, fr10⟩ :=
    cPowLoop_exec (f := f) (cf := cf) h34 h23.symm h35 h36 h24.symm h45 h46 h25 h26 h56
      exp st9 (N + 1) hst9_b hst9_a hst9_d hst9_t1 hst9_t2
  obtain ⟨st11, e11, em11, h11d, h11t1, h11t2, fr11⟩ :=
    cRepeatCopy_exec (f := f) (cf := cf) h24.symm h45 h46 h25 h26 h56
      coeff st10 ((N + 1) ^ exp) h10a h10t1 h10t2
  obtain ⟨st12, e12, em12, h12b, fr12⟩ := cClear_exec (f := f) (cf := cf) base st11
  obtain ⟨st13, e13, em13, h13a, fr13⟩ := cClear_exec (f := f) (cf := cf) acc st12
  have hst1_b : st1.stk base = s.stk base := fr1 base h23.symm
  have hst2_a : st2.stk acc = s.stk acc := by rw [fr2 acc h34.symm, fr1 acc h24.symm]
  have hst3_t1 : st3.stk t1 = s.stk t1 := by rw [fr3 t1 h45.symm, fr2 t1 h35.symm, fr1 t1 h25.symm]
  have hst4_t2 : st4.stk t2 = s.stk t2 := by rw [fr4 t2 h56.symm, fr3 t2 h46.symm, fr2 t2 h36.symm, fr1 t2 h26.symm]
  have h6t1_len : (st6.stk t1).length = N := by rw [h6t1, hst5_t1]; simp [N]
  have h11b_len : (st11.stk base).length = N + 1 := by rw [fr11 base h23.symm h35 h36, h10b]; simp [ones]
  have h12a_len : (st12.stk acc).length = (N + 1) ^ exp := by
    rw [fr12 acc h34.symm, fr11 acc h24.symm h45 h46, h10a]; simp [ones]
  have hpow_ge1 : 1 ≤ (N + 1) ^ exp := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have hpow_le : (N + 1) ^ exp ≤ (N + 1) ^ (exp + 1) := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  have hN_le : N + 1 ≤ (N + 1) ^ (exp + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.succ_le_succ (Nat.zero_le exp))
  have hpow_s : (N + 1) ^ (exp + 1) = (N + 1) ^ exp * (N + 1) := pow_succ _ _
  have hstep_b : 13 * N + 1 + (10 * N + 1) + 60 * (exp + 1) * ((N + 1) + 1) ^ (exp + 1) ≥ 0 := Nat.zero_le _
  -- Wait: cPowLoop used B = N + 1, so its bound is 60*(exp+1)*(N+2)^(exp+1)!
  -- We can keep the cleaner bound directly via (N+1) by adjusting cComputeBudget's bound or cPowLoop's bound!
  refine ⟨st13, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq e13)))))))))))).mono ?_,
    by simp [em13, em12, em11, em10, st9, st8, applyStackOp, em7, em6, em5, em4, em3, em2, em1],
    by rw [fr13 dst h24, fr12 dst h23, h11d, h10d]; simp [budget, N],
    by rw [fr13 base h34, h12b],
    h13a,
    by rw [fr13 t1 h45.symm, fr12 t1 h35.symm, h11t1],
    by rw [fr13 t2 h46.symm, fr12 t2 h36.symm, h11t2],
    ?_⟩
  · rw [hst1_b, hst2_a, hst3_t1, hst4_t2, h6t1_len, h11b_len, h12a_len]
    simp only [stackOpCost]
    have hpow2 : (N + 1 + 1) ^ (exp + 1) ≤ 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) (exp + 1)
    have h1 : 60 * (exp + 1) * (N + 1 + 1) ^ (exp + 1) ≤
        60 * (exp + 1) * 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) := by
      calc 60 * (exp + 1) * (N + 1 + 1) ^ (exp + 1)
          ≤ 60 * (exp + 1) * (2 ^ (exp + 1) * (N + 1) ^ (exp + 1)) := Nat.mul_le_mul_left _ hpow2
        _ = 60 * (exp + 1) * 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) := by ring
    have h2 : coeff * (40 * (N + 1) ^ exp + 15) ≤ 55 * coeff * (N + 1) ^ (exp + 1) := by
      have : 40 * (N + 1) ^ exp + 15 ≤ 55 * (N + 1) ^ (exp + 1) := by nlinarith
      calc coeff * (40 * (N + 1) ^ exp + 15)
          ≤ coeff * (55 * (N + 1) ^ (exp + 1)) := Nat.mul_le_mul_left _ this
        _ = 55 * coeff * (N + 1) ^ (exp + 1) := by ring
    have h3 : 13 * N + 10 * N + 3 * (N + 1) + 3 * (N + 1) ^ exp ≤ 60 * (N + 1) ^ (exp + 1) := by nlinarith
    have h4 : (60 * (exp + 1) * 2 ^ (exp + 1) + 55 * coeff + 60) * (N + 1) ^ (exp + 1) =
        60 * (exp + 1) * 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) +
        55 * coeff * (N + 1) ^ (exp + 1) + 60 * (N + 1) ^ (exp + 1) := by ring
    linarith
  · intro idx i1 i2 i3 i4 i5
    rw [fr13 idx i3, fr12 idx i2, fr11 idx i1 i4 i5, fr10 idx i3 i1 i4 i5]
    simp only [st9, st8, applyStackOp, Function.update_of_ne i3, Function.update_of_ne i2]
    by_cases his : idx = src
    · subst his; rw [h7s, h6t1, hst5_t1, h6s]; simp [N]
    · rw [fr7 idx i4 his, fr6 idx his i4 i2, fr5 idx i5, fr4 idx i4, fr3 idx i3, fr2 idx i2, fr1 idx i1]

end MacroSpecs



-- ============================================================
-- LAYER 4: H3 Program, Pure Specs, Hoare Proofs, and H3 Assembly
-- ============================================================

-- Registers for H3 (K = 24)
abbrev sIn   : Fin 24 := 0
abbrev sN    : Fin 24 := 1
abbrev sK    : Fin 24 := 2
abbrev sX    : Fin 24 := 3
abbrev sT    : Fin 24 := 4
abbrev sQ    : Fin 24 := 5
abbrev sRemI : Fin 24 := 6
abbrev sM    : Fin 24 := 7
abbrev sRemJ : Fin 24 := 8
abbrev sRij  : Fin 24 := 9
abbrev sCurX : Fin 24 := 10
abbrev sV    : Fin 24 := 11
abbrev sCand : Fin 24 := 12
abbrev sDig  : Fin 24 := 13
abbrev sRemN : Fin 24 := 14
abbrev sFlag : Fin 24 := 15
abbrev sLF   : Fin 24 := 16
abbrev sBase : Fin 24 := 17
abbrev sAcc  : Fin 24 := 18
abbrev sDst  : Fin 24 := 19
abbrev sT1   : Fin 24 := 20
abbrev sT2   : Fin 24 := 21
abbrev sT3   : Fin 24 := 22
abbrev sTmp  : Fin 24 := 23

-- Program definitions

def cComputeSqrt3 : Cmd 24 :=
  cSeqs [
    cClear sT,
    cClear sBase,
    cClear sLF,
    cPush sLF true,
    .whileNE sLF (cSeqs [
      cPush sBase true,
      cClear sAcc,
      cPush sAcc true,
      cClear sDst,
      cPowLoop sBase sAcc sDst sT1 sT2 8,
      cCopyTo sN sT3 sT1 sT2,
      cTakePrefix sT3 sAcc sDst sLF sT1,
      cIfFlag sLF (cPush sT true)
    ])
  ]

def cComputeSqrt3Q : Cmd 24 :=
  cSeqs [
    cComputeSqrt3,
    cClear sQ,
    cClear sAcc,
    cPush sAcc true,
    cClear sDst,
    cPowLoop sT sAcc sDst sT1 sT2 2,
    cRevMove sAcc sQ,
    cClear sBase,
    cClear sT3
  ]

def cFoldX : Cmd 24 :=
  .whileNE sCurX (cSeqs [
    cClear sCand,
    .branch sCurX .skip
      (.seq (cPop sCurX) (cPush sCand false))
      (.seq (cPop sCurX) (cPush sCand true)),
    cPrependCopy sV sCand sT1 sT2,
    cClear sT3,
    cPrependPack sCand sT3 sT1 sT2,
    cPrependPack sRij sT3 sT1 sT2,
    cPrependPack sM sT3 sT1 sT2,
    cCallFwd 0 sT3 sDig sT1,
    cCopyTo sDig sV sT1 sT2
  ])

def cCellBody : Cmd 24 :=
  cIfFlag sFlag (cSeqs [
    cUnpackOne sK sRij sFlag sT1 sT2 sLF,
    cIfFlag sFlag (cSeqs [
      cCopyTo sM sV sT1 sT2,
      cCopyTo sX sCurX sT1 sT2,
      cFoldX,
      cEmitStack sV,
      cCopyTo sM sAcc sT1 sT2,
      cTakePrefix sRemN sAcc sDst sLF sT1
    ])
  ])

def cInnerLoop : Cmd 24 :=
  .whileNE sRemJ (cSeqs [
    cPop sRemJ,
    cCellBody
  ])

def cOuterLoop : Cmd 24 :=
  .whileNE sRemI (cSeqs [
    cPop sRemI,
    cPush sM true,
    cCopyTo sQ sRemJ sT1 sT2,
    cInnerLoop
  ])

def cH3Body : Cmd 24 :=
  cSeqs [
    cComputeSqrt3Q,
    cCopyTo sN sRemN sT1 sT2,
    cCopyTo sQ sRemI sT1 sT2,
    cClear sM,
    cOuterLoop,
    cIfFlag sFlag (cEmitStack sRemN)
  ]

def cH3Prog : Cmd 24 :=
  cSeqs [
    cUnpackOne sIn sN sFlag sT1 sT2 sLF,
    cIfFlag sFlag (cCheckAllOnes sN sFlag sT1),
    cIfFlag sFlag (cUnpackOne sIn sK sFlag sT1 sT2 sLF),
    cIfFlag sFlag (cUnpackOne sIn sX sFlag sT1 sT2 sLF),
    cIfFlag sFlag cH3Body
  ]

-- ============================================================
-- Pure arithmetic and specification helpers for H3
-- ============================================================

lemma sqrt3_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ n.sqrt.sqrt.sqrt := by
  have h1 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ n.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

lemma sqrt3_pow8_le (n : Nat) : n.sqrt.sqrt.sqrt ^ 8 ≤ n := by
  have h1 : n.sqrt.sqrt.sqrt ^ 2 ≤ n.sqrt.sqrt := by rw [sq]; exact Nat.sqrt_le _
  have h2 : n.sqrt.sqrt ^ 2 ≤ n.sqrt := by rw [sq]; exact Nat.sqrt_le _
  have h3 : n.sqrt ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le _
  calc n.sqrt.sqrt.sqrt ^ 8 = ((n.sqrt.sqrt.sqrt ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ (n.sqrt.sqrt ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 2) 2
    _ ≤ n.sqrt ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ n := h3

lemma lt_pow8_sqrt3 (n : Nat) : n < (n.sqrt.sqrt.sqrt + 1) ^ 8 := by
  have h1 : n < (n.sqrt + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n; rw [sq]; exact this
  have h2 : n.sqrt < (n.sqrt.sqrt + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n.sqrt; rw [sq]; exact this
  have h3 : n.sqrt.sqrt < (n.sqrt.sqrt.sqrt + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n.sqrt.sqrt; rw [sq]; exact this
  have h2' : n.sqrt + 1 ≤ (n.sqrt.sqrt + 1) ^ 2 := h2
  have h3' : n.sqrt.sqrt + 1 ≤ (n.sqrt.sqrt.sqrt + 1) ^ 2 := h3
  calc n < (n.sqrt + 1) ^ 2 := h1
    _ ≤ ((n.sqrt.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2' 2
    _ = (n.sqrt.sqrt + 1) ^ 4 := by ring
    _ ≤ ((n.sqrt.sqrt.sqrt + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h3' 4
    _ = (n.sqrt.sqrt.sqrt + 1) ^ 8 := by ring

lemma sqrt3_le (n : Nat) : n.sqrt.sqrt.sqrt ≤ n :=
  (Nat.sqrt_le_self _).trans ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))

lemma sqrt3_sq_le (n : Nat) : n.sqrt.sqrt.sqrt * n.sqrt.sqrt.sqrt ≤ n := by
  have h1 : n.sqrt.sqrt.sqrt ≤ n.sqrt := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  exact (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le n)

lemma pow9_le_of_le_sqrt3 {k n : Nat} (hk : k ≤ n.sqrt.sqrt.sqrt) :
    (k + 2) ^ 9 ≤ 19683 * (n + 1) ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    norm_num
  · set t := n.sqrt.sqrt.sqrt
    have ht1 : 1 ≤ t := sqrt3_pos (by omega)
    have ht8 : t ^ 8 ≤ n := sqrt3_pow8_le n
    have htn : t ≤ n := sqrt3_le n
    have hk3 : k + 2 ≤ 3 * t := by omega
    calc (k + 2) ^ 9 ≤ (3 * t) ^ 9 := Nat.pow_le_pow_left hk3 9
      _ = 19683 * (t ^ 8 * t) := by ring
      _ ≤ 19683 * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht8 htn)
      _ ≤ 19683 * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)

lemma ones_drop (a b : Nat) : (ones a).drop b = ones (a - b) := by
  induction b generalizing a with
  | zero => simp [ones]
  | succ b ih =>
    cases a with
    | zero => simp [ones]
    | succ a =>
      simpa [ones, List.replicate_succ] using ih a

def foldCell (F : Bits → Bits) (m : Nat) (r : Bits) (x : Bits) : Bits :=
  x.foldl (fun z b => F (pack [ones m, r, z ++ [b]])) (ones m)

lemma foldCell_length (F : Bits → Bits)
    (hF_len : ∀ m k x, x.length = m + 1 → (F (pack [ones m, k, x])).length = m)
    (m : Nat) (r x : Bits) :
    (foldCell F m r x).length = m := by
  unfold foldCell
  have hgen : ∀ (xs z : Bits), z.length = m →
      (xs.foldl (fun z b => F (pack [ones m, r, z ++ [b]])) z).length = m := by
    intro xs
    induction xs with
    | nil => intro z hz; exact hz
    | cons b bs ih =>
      intro z hz
      simp only [List.foldl_cons]
      exact ih _ (hF_len m r (z ++ [b]) (by simp [hz]))
  exact hgen x (ones m) (by simp [ones])

def evalRow (F : Bits → Bits) (x : Bits) (m : Nat) (row : List Bits) : Bits :=
  (row.map fun r => foldCell F m r x).flatten

lemma evalRow_length (F : Bits → Bits)
    (hF_len : ∀ m k x, x.length = m + 1 → (F (pack [ones m, k, x])).length = m)
    (x : Bits) (m : Nat) (row : List Bits) :
    (evalRow F x m row).length = row.length * m := by
  induction row with
  | nil => simp [evalRow]
  | cons r rs ih =>
    simp only [evalRow, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢
    rw [foldCell_length F hF_len m r x, ih]
    ring

def evalRows (F : Bits → Bits) (x : Bits) : Nat → List (List Bits) → Bits
  | _, [] => []
  | m, row :: rest => evalRow F x m row ++ evalRows F x (m + 1) rest

lemma evalRows_ofFn (F : Bits → Bits) (x : Bits) :
    ∀ (q m0 : Nat) (R : Fin q → List Bits),
      evalRows F x m0 (List.ofFn R) =
        (List.ofFn fun i : Fin q => evalRow F x (m0 + i.val) (R i)).flatten
  | 0, _, _ => by simp [evalRows]
  | q + 1, m0, R => by
    rw [List.ofFn_succ, evalRows, evalRows_ofFn F x q (m0 + 1) (fun i => R i.succ)]
    rw [List.ofFn_succ, List.flatten_cons]
    congr 1
    have hfun : (fun i : Fin q => evalRow F x (m0 + 1 + i.val) (R i.succ)) =
        (fun i : Fin q => evalRow F x (m0 + i.succ.val) (R i.succ)) := by
      funext i
      congr 1
      simp [Fin.val_succ]
      omega
    rw [hfun]

-- ============================================================
-- Hoare Specifications for H3 Subroutines
-- ============================================================

section H3Specs

variable {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}

lemma cIfFlag_empty {K : Nat} {fl : Fin K} {body : Cmd K} {s : StackState K}
    (h : s.stk fl = []) :
    CmdExec f cf (cIfFlag fl body) s s 2 :=
  CmdExec.branchEmpty h (CmdExec.skip s)

lemma cIfFlag_true {K : Nat} {fl : Fin K} {body : Cmd K} {s1 s2 : StackState K} {b : Nat} {rest : Bits}
    (h : s1.stk fl = true :: rest) (hb : CmdExec f cf body s1 s2 b) :
    CmdExec f cf (cIfFlag fl body) s1 s2 (b + 2) :=
  CmdExec.branchTrue h hb

def h3CopyTo (src dst t1 t2 : Fin 24) (s : StackState 24)
    (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = [])
    (h12 : src ≠ dst := by decide) (h13 : src ≠ t1 := by decide) (h14 : src ≠ t2 := by decide)
    (h23 : dst ≠ t1 := by decide) (h24 : dst ≠ t2 := by decide) (h34 : t1 ≠ t2 := by decide) :=
  cCopyTo_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2

def h3PrependCopy (src dst t1 t2 : Fin 24) (s : StackState 24)
    (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = [])
    (h12 : src ≠ dst := by decide) (h13 : src ≠ t1 := by decide) (h14 : src ≠ t2 := by decide)
    (h23 : dst ≠ t1 := by decide) (h24 : dst ≠ t2 := by decide) (h34 : t1 ≠ t2 := by decide) :=
  cPrependCopy_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2

def h3PrependPack (src dst t1 t2 : Fin 24) (s : StackState 24)
    (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = [])
    (h12 : src ≠ dst := by decide) (h13 : src ≠ t1 := by decide) (h14 : src ≠ t2 := by decide)
    (h23 : dst ≠ t1 := by decide) (h24 : dst ≠ t2 := by decide) (h34 : t1 ≠ t2 := by decide) :=
  cPrependPack_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2

def h3CallFwd (o : Fin 2) (inp out t1 : Fin 24) (s : StackState 24)
    (h12 : inp ≠ out := by decide) (h13 : inp ≠ t1 := by decide) (h23 : out ≠ t1 := by decide) :=
  cCallFwd_exec (f := f) (cf := cf) (o := o) h12 h13 h23 s

def h3CheckAllOnes (src flag t1 : Fin 24) (s : StackState 24)
    (h12 : src ≠ flag := by decide) (h13 : src ≠ t1 := by decide) (h23 : flag ≠ t1 := by decide) :=
  cCheckAllOnes_exec (f := f) (cf := cf) h12 h13 h23 s

def h3TakePrefix (src cnt dst flag t1 : Fin 24) (s : StackState 24)
    (h12 : src ≠ cnt := by decide) (h13 : src ≠ dst := by decide) (h14 : src ≠ flag := by decide) (h15 : src ≠ t1 := by decide)
    (h23 : cnt ≠ dst := by decide) (h24 : cnt ≠ flag := by decide) (h25 : cnt ≠ t1 := by decide)
    (h34 : dst ≠ flag := by decide) (h35 : dst ≠ t1 := by decide) (h45 : flag ≠ t1 := by decide) :=
  cTakePrefix_exec (f := f) (cf := cf) h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s

def h3UnpackOne (src dst flag t1 t2 lf : Fin 24) (s : StackState 24)
    (h12 : src ≠ dst := by decide) (h13 : src ≠ flag := by decide) (h14 : src ≠ t1 := by decide) (h15 : src ≠ t2 := by decide) (h16 : src ≠ lf := by decide)
    (h23 : dst ≠ flag := by decide) (h24 : dst ≠ t1 := by decide) (h25 : dst ≠ t2 := by decide) (h26 : dst ≠ lf := by decide)
    (h34 : flag ≠ t1 := by decide) (h35 : flag ≠ t2 := by decide) (h36 : flag ≠ lf := by decide)
    (h45 : t1 ≠ t2 := by decide) (h46 : t1 ≠ lf := by decide) (h56 : t2 ≠ lf := by decide) :=
  cUnpackOne_exec (f := f) (cf := cf) h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 s

def h3PowLoop (base acc dst t1 t2 : Fin 24) (exp : Nat) (s : StackState 24) (B : Nat)
    (hb : s.stk base = ones B) (ha : s.stk acc = ones 1)
    (hd : s.stk dst = []) (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = [])
    (h12 : base ≠ acc := by decide) (h13 : base ≠ dst := by decide) (h14 : base ≠ t1 := by decide) (h15 : base ≠ t2 := by decide)
    (h23 : acc ≠ dst := by decide) (h24 : acc ≠ t1 := by decide) (h25 : acc ≠ t2 := by decide)
    (h34 : dst ≠ t1 := by decide) (h35 : dst ≠ t2 := by decide) (h45 : t1 ≠ t2 := by decide) :=
  cPowLoop_exec (f := f) (cf := cf) h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 exp s B hb ha hd ht1 ht2

-- Subroutine 1: cComputeSqrt3 and cComputeSqrt3Q
lemma cComputeSqrt3_exec {n : Nat} (s : StackState 24)
    (hsN : s.stk sN = ones n)
    (hsT : s.stk sT = []) (hsBase : s.stk sBase = []) (hsLF : s.stk sLF = [])
    (hsAcc : s.stk sAcc = []) (hsDst : s.stk sDst = []) (hsT3 : s.stk sT3 = [])
    (hsT1 : s.stk sT1 = []) (hsT2 : s.stk sT2 = []) :
    ∃ s', CmdExec f cf cComputeSqrt3 s s' (20000000 * (n + 1) ^ 3 + 100) ∧
      s'.emitted = s.emitted ∧
      s'.stk sT = ones n.sqrt.sqrt.sqrt ∧
      s'.stk sBase = ones (n.sqrt.sqrt.sqrt + 1) ∧
      s'.stk sLF = [] ∧ s'.stk sAcc = [] ∧ s'.stk sDst = [] ∧
      s'.stk sT3 = [] ∧ s'.stk sT1 = [] ∧ s'.stk sT2 = [] ∧
      (∀ idx, idx ≠ sT → idx ≠ sBase → idx ≠ sLF → idx ≠ sAcc →
        idx ≠ sDst → idx ≠ sT3 → idx ≠ sT1 → idx ≠ sT2 → s'.stk idx = s.stk idx) := by
  set t := n.sqrt.sqrt.sqrt
  obtain ⟨st1, e1, em1, h1T, fr1⟩ := cClear_exec (f := f) (cf := cf) sT s
  obtain ⟨st2, e2, em2, h2B, fr2⟩ := cClear_exec (f := f) (cf := cf) sBase st1
  obtain ⟨st3, e3, em3, h3LF, fr3⟩ := cClear_exec (f := f) (cf := cf) sLF st2
  have e4 := CmdExec.op (f := f) (cf := cf) (.push sLF true) st3
  set st4 := applyStackOp f (.push sLF true) st3
  -- Loop invariant: d = t - k
  have hloop : ∀ (d k : Nat) (st : StackState 24),
      k + d = t →
      st.stk sN = ones n →
      st.stk sT = ones k →
      st.stk sBase = ones k →
      st.stk sLF = [true] →
      st.stk sAcc = [] →
      (st.stk sDst).length ≤ n →
      (st.stk sT3).length ≤ n →
      st.stk sT1 = [] →
      st.stk sT2 = [] →
      ∃ st', CmdExec f cf (.whileNE sLF (cSeqs [
          cPush sBase true,
          cClear sAcc,
          cPush sAcc true,
          cClear sDst,
          cPowLoop sBase sAcc sDst sT1 sT2 8,
          cCopyTo sN sT3 sT1 sT2,
          cTakePrefix sT3 sAcc sDst sLF sT1,
          cIfFlag sLF (cPush sT true)
        ])) st st' ((d + 1) * (20000000 * (n + 1) ^ 2)) ∧
        st'.emitted = st.emitted ∧
        st'.stk sT = ones t ∧
        st'.stk sBase = ones (t + 1) ∧
        st'.stk sLF = [] ∧ st'.stk sAcc = [] ∧ st'.stk sDst = [] ∧
        st'.stk sT3 = [] ∧ st'.stk sT1 = [] ∧ st'.stk sT2 = [] ∧
        (∀ idx, idx ≠ sT → idx ≠ sBase → idx ≠ sLF → idx ≠ sAcc →
          idx ≠ sDst → idx ≠ sT3 → idx ≠ sT1 → idx ≠ sT2 → st'.stk idx = st.stk idx) := by
    intro d
    induction d with
    | zero =>
      intro k st hkt hN hT hB hLF hAcc hDst hT3 hT1 hT2
      have hk_eq : k = t := by omega
      subst hk_eq
      have hne : st.stk sLF ≠ [] := by rw [hLF]; simp
      have ea := CmdExec.op (f := f) (cf := cf) (.push sBase true) st
      set sta := applyStackOp f (.push sBase true) st
      obtain ⟨stb, eb, emb, hbAcc, frb⟩ := cClear_exec (f := f) (cf := cf) sAcc sta
      have ec := CmdExec.op (f := f) (cf := cf) (.push sAcc true) stb
      set stc := applyStackOp f (.push sAcc true) stb
      obtain ⟨std, ed, emd, hdDst, frd⟩ := cClear_exec (f := f) (cf := cf) sDst stc
      have hstd_B : std.stk sBase = ones (t + 1) := by
        rw [frd sBase (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, frb sBase (by decide), sta, hB, ones, List.replicate_succ]
      have hstd_A : std.stk sAcc = ones 1 := by
        rw [frd sAcc (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, hbAcc, ones]
      have hstd_T1 : std.stk sT1 = [] := by
        rw [frd sT1 (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, frb sT1 (by decide), sta, hT1]
      have hstd_T2 : std.stk sT2 = [] := by
        rw [frd sT2 (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, frb sT2 (by decide), sta, hT2]
      obtain ⟨ste, ee, eme, heB, heA, heD, heT1, heT2, fre⟩ :=
        h3PowLoop (f := f) (cf := cf) sBase sAcc sDst sT1 sT2 8 std (t + 1) hstd_B hstd_A hdDst hstd_T1 hstd_T2
      have hste_N : ste.stk sN = ones n := by
        rw [fre sN (by decide) (by decide) (by decide) (by decide), frd sN (by decide)]
        simp [stc, applyStackOp, Fin.ext_iff, frb sN (by decide), sta, hN]
      have hste_T3 : ste.stk sT3 = st.stk sT3 := by
        rw [fre sT3 (by decide) (by decide) (by decide) (by decide), frd sT3 (by decide)]
        simp [stc, applyStackOp, Fin.ext_iff, frb sT3 (by decide), sta]
      obtain ⟨stf, ef, emf, hfT3, hfT1, hfT2, frf⟩ :=
        h3CopyTo (f := f) (cf := cf) sN sT3 sT1 sT2 ste heT1 heT2
      rw [hste_N] at hfT3
      have hstf_A : stf.stk sAcc = ones ((t + 1) ^ 8) := by
        rw [frf sAcc (by decide) (by decide) (by decide), heA]
      have hstf_D : stf.stk sDst = [] := by
        rw [frf sDst (by decide) (by decide) (by decide), heD]
      have hstf_LF : stf.stk sLF = [true] := by
        rw [frf sLF (by decide) (by decide) (by decide), fre sLF (by decide) (by decide) (by decide) (by decide),
            frd sLF (by decide)]
        simp [stc, applyStackOp, Fin.ext_iff, frb sLF (by decide), sta, hLF]
      obtain ⟨stg, eg, emg, hgA, hgT1, hgtp, frg⟩ :=
        h3TakePrefix (f := f) (cf := cf) sT3 sAcc sDst sLF sT1 stf
      have hnotle : ¬ (stf.stk sAcc).length ≤ (stf.stk sT3).length := by
        rw [hstf_A, hfT3]; simp only [ones, List.length_replicate]
        have hlt : n < (t + 1) ^ 8 := lt_pow8_sqrt3 n; omega
      rw [if_neg hnotle] at hgtp
      rcases hgtp with ⟨hgLF, hgDst, hgT3⟩
      have eh := cIfFlag_empty (f := f) (cf := cf) (body := cPush sT true) hgLF
      have eExit := CmdExec.whileEmpty (f := f) (cf := cf)
        (body := cSeqs [cPush sBase true, cClear sAcc, cPush sAcc true, cClear sDst,
          cPowLoop sBase sAcc sDst sT1 sT2 8, cCopyTo sN sT3 sT1 sT2,
          cTakePrefix sT3 sAcc sDst sLF sT1, cIfFlag sLF (cPush sT true)]) hgLF
      have hbody := ea.seq (eb.seq (ec.seq (ed.seq (ee.seq (ef.seq (eg.seq eh))))))
      have hfull := CmdExec.whileStep hne hbody eExit
      have hpow9 : (t + 2) ^ 9 ≤ 19683 * (n + 1) ^ 2 := pow9_le_of_le_sqrt3 (le_refl t)
      have hpow8 : (t + 1) ^ 8 ≤ (t + 2) ^ 9 := by
        calc (t + 1) ^ 8 ≤ (t + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
          _ ≤ (t + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      have hsta_A : sta.stk sAcc = [] := by simp [sta, applyStackOp, Fin.ext_iff, hAcc]
      have hstc_D : (stc.stk sDst).length ≤ n := by
        simp only [stc, applyStackOp, Function.update_of_ne (by decide : sDst ≠ sAcc),
          frb sDst (by decide), sta, Function.update_of_ne (by decide : sDst ≠ sBase)]
        exact hDst
      refine ⟨stg, hfull.mono ?_, ?_, ?_, ?_, hgLF, hgA, hgDst, hgT3, hgT1, ?_, ?_⟩
      · rw [hsta_A, hste_T3, hste_N, hstf_A, hstf_D, hstf_LF, hfT1]
        simp only [stackOpCost, ones, List.length_replicate, List.length_nil, List.length_cons]
        have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have h2 : n ≤ (n + 1) ^ 2 := by nlinarith
        have h3 : (t + 1 + 1) ^ (8 + 1) = (t + 2) ^ 9 := by ring
        omega
      · simp [emg, emf, eme, emd, stc, emb, sta, applyStackOp]
      · rw [frg sT (by decide) (by decide) (by decide) (by decide) (by decide),
            frf sT (by decide) (by decide) (by decide),
            fre sT (by decide) (by decide) (by decide) (by decide),
            frd sT (by decide)]
        simp [stc, applyStackOp, Fin.ext_iff, frb sT (by decide), sta, hT]
      · rw [frg sBase (by decide) (by decide) (by decide) (by decide) (by decide),
            frf sBase (by decide) (by decide) (by decide), heB]
      · rw [frg sT2 (by decide) (by decide) (by decide) (by decide) (by decide), hfT2]
      · intro idx i1 i2 i3 i4 i5 i6 i7 i8
        rw [frg idx i6 i4 i5 i3 i7, frf idx i6 i7 i8, fre idx i4 i5 i7 i8, frd idx i5]
        simp [stc, applyStackOp, i4, frb idx i4, sta, i2]
    | succ d' ih =>
      intro k st hkt hN hT hB hLF hAcc hDst hT3 hT1 hT2
      have hkt_le : k ≤ t := by omega
      have hk1_le : k + 1 ≤ t := by omega
      have hne : st.stk sLF ≠ [] := by rw [hLF]; simp
      have ea := CmdExec.op (f := f) (cf := cf) (.push sBase true) st
      set sta := applyStackOp f (.push sBase true) st
      obtain ⟨stb, eb, emb, hbAcc, frb⟩ := cClear_exec (f := f) (cf := cf) sAcc sta
      have ec := CmdExec.op (f := f) (cf := cf) (.push sAcc true) stb
      set stc := applyStackOp f (.push sAcc true) stb
      obtain ⟨std, ed, emd, hdDst, frd⟩ := cClear_exec (f := f) (cf := cf) sDst stc
      have hstd_B : std.stk sBase = ones (k + 1) := by
        rw [frd sBase (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, frb sBase (by decide), sta, hB, ones, List.replicate_succ]
      have hstd_A : std.stk sAcc = ones 1 := by
        rw [frd sAcc (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, hbAcc, ones]
      have hstd_T1 : std.stk sT1 = [] := by
        rw [frd sT1 (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, frb sT1 (by decide), sta, hT1]
      have hstd_T2 : std.stk sT2 = [] := by
        rw [frd sT2 (by decide)]; simp [stc, applyStackOp, Fin.ext_iff, frb sT2 (by decide), sta, hT2]
      obtain ⟨ste, ee, eme, heB, heA, heD, heT1, heT2, fre⟩ :=
        h3PowLoop (f := f) (cf := cf) sBase sAcc sDst sT1 sT2 8 std (k + 1) hstd_B hstd_A hdDst hstd_T1 hstd_T2
      have hste_N : ste.stk sN = ones n := by
        rw [fre sN (by decide) (by decide) (by decide) (by decide), frd sN (by decide)]
        simp [stc, applyStackOp, Fin.ext_iff, frb sN (by decide), sta, hN]
      have hste_T3 : ste.stk sT3 = st.stk sT3 := by
        rw [fre sT3 (by decide) (by decide) (by decide) (by decide), frd sT3 (by decide)]
        simp [stc, applyStackOp, Fin.ext_iff, frb sT3 (by decide), sta]
      obtain ⟨stf, ef, emf, hfT3, hfT1, hfT2, frf⟩ :=
        h3CopyTo (f := f) (cf := cf) sN sT3 sT1 sT2 ste heT1 heT2
      rw [hste_N] at hfT3
      have hstf_A : stf.stk sAcc = ones ((k + 1) ^ 8) := by
        rw [frf sAcc (by decide) (by decide) (by decide), heA]
      have hstf_D : stf.stk sDst = [] := by
        rw [frf sDst (by decide) (by decide) (by decide), heD]
      have hstf_LF : stf.stk sLF = [true] := by
        rw [frf sLF (by decide) (by decide) (by decide), fre sLF (by decide) (by decide) (by decide) (by decide),
            frd sLF (by decide)]
        simp [stc, applyStackOp, Fin.ext_iff, frb sLF (by decide), sta, hLF]
      obtain ⟨stg, eg, emg, hgA, hgT1, hgtp, frg⟩ :=
        h3TakePrefix (f := f) (cf := cf) sT3 sAcc sDst sLF sT1 stf
      have hle_pow : (stf.stk sAcc).length ≤ (stf.stk sT3).length := by
        rw [hstf_A, hfT3]; simp only [ones, List.length_replicate]
        exact (Nat.pow_le_pow_left hk1_le 8).trans (sqrt3_pow8_le n)
      rw [if_pos hle_pow] at hgtp
      rcases hgtp with ⟨hgLF, hgDst, hgT3⟩
      have eh := cIfFlag_true (f := f) (cf := cf) hgLF (CmdExec.op (.push sT true) stg)
      set sth := applyStackOp f (.push sT true) stg
      have hsth_N : sth.stk sN = ones n := by
        simp only [sth, applyStackOp, Function.update_of_ne (by decide : sN ≠ sT)]
        rw [frg sN (by decide) (by decide) (by decide) (by decide) (by decide),
            frf sN (by decide) (by decide) (by decide), hste_N]
      have hsth_T : sth.stk sT = ones (k + 1) := by
        have hstg_T : stg.stk sT = ones k := by
          rw [frg sT (by decide) (by decide) (by decide) (by decide) (by decide),
              frf sT (by decide) (by decide) (by decide),
              fre sT (by decide) (by decide) (by decide) (by decide),
              frd sT (by decide)]
          simp [stc, applyStackOp, Fin.ext_iff, frb sT (by decide), sta, hT]
        simp [sth, applyStackOp, Fin.ext_iff, hstg_T, ones, List.replicate_succ]
      have hsth_B : sth.stk sBase = ones (k + 1) := by
        simp only [sth, applyStackOp, Function.update_of_ne (by decide : sBase ≠ sT)]
        rw [frg sBase (by decide) (by decide) (by decide) (by decide) (by decide),
            frf sBase (by decide) (by decide) (by decide), heB]
      have hsth_LF : sth.stk sLF = [true] := by
        simp [sth, applyStackOp, Fin.ext_iff, hgLF]
      have hsth_A : sth.stk sAcc = [] := by
        simp [sth, applyStackOp, Fin.ext_iff, hgA]
      have hsth_Dst : (sth.stk sDst).length ≤ n := by
        simp only [sth, applyStackOp, Function.update_of_ne (by decide : sDst ≠ sT), hgDst, hfT3]
        simp [ones]
      have hsth_T3 : (sth.stk sT3).length ≤ n := by
        simp only [sth, applyStackOp, Function.update_of_ne (by decide : sT3 ≠ sT), hgT3, hfT3]
        simp [ones]
      have hsth_T1 : sth.stk sT1 = [] := by simp [sth, applyStackOp, Fin.ext_iff, hgT1]
      have hsth_T2 : sth.stk sT2 = [] := by
        simp only [sth, applyStackOp, Function.update_of_ne (by decide : sT2 ≠ sT)]
        rw [frg sT2 (by decide) (by decide) (by decide) (by decide) (by decide), hfT2]
      obtain ⟨st', eRec, emRec, h'T, h'B, h'LF, h'A, h'D, h'T3, h'T1, h'T2, frRec⟩ :=
        ih (k + 1) sth (by omega) hsth_N hsth_T hsth_B hsth_LF hsth_A hsth_Dst hsth_T3 hsth_T1 hsth_T2
      have hbody := ea.seq (eb.seq (ec.seq (ed.seq (ee.seq (ef.seq (eg.seq eh))))))
      have hfull := CmdExec.whileStep hne hbody eRec
      have hpow9 : (k + 2) ^ 9 ≤ 19683 * (n + 1) ^ 2 := pow9_le_of_le_sqrt3 hkt_le
      have hpow8 : (k + 1) ^ 8 ≤ (k + 2) ^ 9 := by
        calc (k + 1) ^ 8 ≤ (k + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
          _ ≤ (k + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      have hsta_A : sta.stk sAcc = [] := by simp [sta, applyStackOp, Fin.ext_iff, hAcc]
      have hstc_D : (stc.stk sDst).length ≤ n := by
        simp only [stc, applyStackOp, Function.update_of_ne (by decide : sDst ≠ sAcc),
          frb sDst (by decide), sta, Function.update_of_ne (by decide : sDst ≠ sBase)]
        exact hDst
      refine ⟨st', hfull.mono ?_, ?_, h'T, h'B, h'LF, h'A, h'D, h'T3, h'T1, h'T2, ?_⟩
      · rw [hsta_A, hste_T3, hste_N, hstf_A, hstf_D, hstf_LF, hfT1]
        simp only [stackOpCost, ones, List.length_replicate, List.length_nil, List.length_cons]
        have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have h2 : n ≤ (n + 1) ^ 2 := by nlinarith
        have h3 : (k + 1 + 1) ^ (8 + 1) = (k + 2) ^ 9 := by ring
        have hstep_b : 2 + 1 + (3 * 0 + 1 + 1 + (2 + 1 + (3 * (stc.stk sDst).length + 1 + 1 +
            (60 * (8 + 1) * (k + 1 + 1) ^ (8 + 1) + 1 + (3 * (st.stk sT3).length + 40 * n + 15 + 1 +
            (25 * (k + 1) ^ 8 + 3 * (0 + 1 + 0) + 35 + 1 + (2 + 2))))))) + 2 ≤ 20000000 * (n + 1) ^ 2 := by
          omega
        have hmul_eq : (d' + 1 + 1) * (20000000 * (n + 1) ^ 2) =
            20000000 * (n + 1) ^ 2 + (d' + 1) * (20000000 * (n + 1) ^ 2) := by ring
        omega
      · simp [emRec, sth, emg, emf, eme, emd, stc, emb, sta, applyStackOp]
      · intro idx i1 i2 i3 i4 i5 i6 i7 i8
        rw [frRec idx i1 i2 i3 i4 i5 i6 i7 i8]
        simp only [sth, applyStackOp, Function.update_of_ne i1]
        rw [frg idx i6 i4 i5 i3 i7, frf idx i6 i7 i8, fre idx i4 i5 i7 i8, frd idx i5]
        simp [stc, applyStackOp, i4, frb idx i4, sta, i2]
  have hst4_N : st4.stk sN = ones n := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sN (by decide), fr2 sN (by decide), fr1 sN (by decide), hsN]
  have hst4_T : st4.stk sT = ones 0 := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sT (by decide), fr2 sT (by decide), h1T, ones]
  have hst4_B : st4.stk sBase = ones 0 := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sBase (by decide), h2B, ones]
  have hst4_LF : st4.stk sLF = [true] := by
    simp [st4, applyStackOp, Fin.ext_iff, h3LF]
  have hst4_A : st4.stk sAcc = [] := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sAcc (by decide), fr2 sAcc (by decide), fr1 sAcc (by decide), hsAcc]
  have hst4_D : (st4.stk sDst).length ≤ n := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sDst (by decide), fr2 sDst (by decide), fr1 sDst (by decide), hsDst]
  have hst4_T3 : (st4.stk sT3).length ≤ n := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sT3 (by decide), fr2 sT3 (by decide), fr1 sT3 (by decide), hsT3]
  have hst4_T1 : st4.stk sT1 = [] := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sT1 (by decide), fr2 sT1 (by decide), fr1 sT1 (by decide), hsT1]
  have hst4_T2 : st4.stk sT2 = [] := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sT2 (by decide), fr2 sT2 (by decide), fr1 sT2 (by decide), hsT2]
  obtain ⟨st5, e5, em5, h5T, h5B, h5LF, h5A, h5D, h5T3, h5T1, h5T2, fr5⟩ :=
    hloop t 0 st4 (Nat.zero_add t) hst4_N hst4_T hst4_B hst4_LF hst4_A hst4_D hst4_T3 hst4_T1 hst4_T2
  have htle : t + 1 ≤ n + 1 := Nat.add_le_add_right (sqrt3_le n) 1
  have hst1_B : st1.stk sBase = [] := by rw [fr1 sBase (by decide), hsBase]
  have hst2_LF : st2.stk sLF = [] := by rw [fr2 sLF (by decide), fr1 sLF (by decide), hsLF]
  refine ⟨st5, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono ?_, ?_, h5T, h5B, h5LF, h5A, h5D, h5T3, h5T1, h5T2, ?_⟩
  · rw [hsT, hst1_B, hst2_LF]
    simp only [stackOpCost, List.length_nil]
    have hmul : (t + 1) * (20000000 * (n + 1) ^ 2) ≤ (n + 1) * (20000000 * (n + 1) ^ 2) :=
      Nat.mul_le_mul_right _ htle
    have heq : (n + 1) * (20000000 * (n + 1) ^ 2) = 20000000 * (n + 1) ^ 3 := by ring
    omega
  · simp [em5, st4, applyStackOp, em3, em2, em1]
  · intro idx i1 i2 i3 i4 i5 i6 i7 i8
    rw [fr5 idx i1 i2 i3 i4 i5 i6 i7 i8]
    simp [st4, applyStackOp, i3, fr3 idx i3, fr2 idx i2, fr1 idx i1]

lemma cComputeSqrt3Q_exec {n : Nat} (s : StackState 24)
    (hsN : s.stk sN = ones n)
    (hsT : s.stk sT = []) (hsQ : s.stk sQ = []) (hsBase : s.stk sBase = []) (hsLF : s.stk sLF = [])
    (hsAcc : s.stk sAcc = []) (hsDst : s.stk sDst = []) (hsT3 : s.stk sT3 = [])
    (hsT1 : s.stk sT1 = []) (hsT2 : s.stk sT2 = []) :
    ∃ s', CmdExec f cf cComputeSqrt3Q s s' (20001000 * (n + 1) ^ 3 + 200) ∧
      s'.emitted = s.emitted ∧
      s'.stk sT = ones n.sqrt.sqrt.sqrt ∧
      s'.stk sQ = ones (n.sqrt.sqrt.sqrt * n.sqrt.sqrt.sqrt) ∧
      s'.stk sBase = [] ∧ s'.stk sLF = [] ∧ s'.stk sAcc = [] ∧ s'.stk sDst = [] ∧
      s'.stk sT3 = [] ∧ s'.stk sT1 = [] ∧ s'.stk sT2 = [] ∧
      (∀ idx, idx ≠ sT → idx ≠ sQ → idx ≠ sBase → idx ≠ sLF → idx ≠ sAcc →
        idx ≠ sDst → idx ≠ sT3 → idx ≠ sT1 → idx ≠ sT2 → s'.stk idx = s.stk idx) := by
  set t := n.sqrt.sqrt.sqrt
  obtain ⟨st1, e1, em1, h1T, h1B, h1LF, h1A, h1D, h1T3, h1T1, h1T2, fr1⟩ :=
    cComputeSqrt3_exec (f := f) (cf := cf) s hsN hsT hsBase hsLF hsAcc hsDst hsT3 hsT1 hsT2
  obtain ⟨st2, e2, em2, h2Q, fr2⟩ := cClear_exec (f := f) (cf := cf) sQ st1
  obtain ⟨st3, e3, em3, h3A, fr3⟩ := cClear_exec (f := f) (cf := cf) sAcc st2
  have e4 := CmdExec.op (f := f) (cf := cf) (.push sAcc true) st3
  set st4 := applyStackOp f (.push sAcc true) st3
  obtain ⟨st5, e5, em5, h5D, fr5⟩ := cClear_exec (f := f) (cf := cf) sDst st4
  have hst5_T : st5.stk sT = ones t := by
    rw [fr5 sT (by decide)]; simp [st4, applyStackOp, Fin.ext_iff, fr3 sT (by decide), fr2 sT (by decide), h1T]; rfl
  have hst5_A : st5.stk sAcc = ones 1 := by
    rw [fr5 sAcc (by decide)]; simp [st4, applyStackOp, Fin.ext_iff, h3A, ones]
  have hst5_T1 : st5.stk sT1 = [] := by
    rw [fr5 sT1 (by decide)]; simp [st4, applyStackOp, Fin.ext_iff, fr3 sT1 (by decide), fr2 sT1 (by decide), h1T1]
  have hst5_T2 : st5.stk sT2 = [] := by
    rw [fr5 sT2 (by decide)]; simp [st4, applyStackOp, Fin.ext_iff, fr3 sT2 (by decide), fr2 sT2 (by decide), h1T2]
  obtain ⟨st6, e6, em6, h6T, h6A, h6D, h6T1, h6T2, fr6⟩ :=
    h3PowLoop (f := f) (cf := cf) sT sAcc sDst sT1 sT2 2 st5 t hst5_T hst5_A h5D hst5_T1 hst5_T2
  obtain ⟨st7, e7, em7, h7A, h7Q, fr7⟩ := cRevMove_exec (f := f) (cf := cf) (by decide : sAcc ≠ sQ) st6
  obtain ⟨st8, e8, em8, h8B, fr8⟩ := cClear_exec (f := f) (cf := cf) sBase st7
  obtain ⟨st9, e9, em9, h9T3, fr9⟩ := cClear_exec (f := f) (cf := cf) sT3 st8
  have hst1_Q : st1.stk sQ = [] := by
    rw [fr1 sQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsQ]
  have hst2_A : st2.stk sAcc = [] := by rw [fr2 sAcc (by decide), h1A]
  have hst4_D : st4.stk sDst = [] := by
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sDst (by decide), fr2 sDst (by decide), h1D]
  have hst6_Q : st6.stk sQ = [] := by
    rw [fr6 sQ (by decide) (by decide) (by decide) (by decide), fr5 sQ (by decide)]
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sQ (by decide), h2Q]
  have hst7_B : st7.stk sBase = ones (t + 1) := by
    rw [fr7 sBase (by decide) (by decide), fr6 sBase (by decide) (by decide) (by decide) (by decide),
        fr5 sBase (by decide)]
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sBase (by decide), fr2 sBase (by decide), h1B]; rfl
  have hst8_T3 : st8.stk sT3 = [] := by
    rw [fr8 sT3 (by decide), fr7 sT3 (by decide) (by decide),
        fr6 sT3 (by decide) (by decide) (by decide) (by decide), fr5 sT3 (by decide)]
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sT3 (by decide), fr2 sT3 (by decide), h1T3]
  have htle : t ≤ n := sqrt3_le n
  have htsq : t ^ 2 = t * t := sq t
  refine ⟨st9, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9)))))))).mono ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9T3, ?_, ?_, ?_⟩
  · rw [hst1_Q, hst2_A, hst4_D, h6A, hst7_B, hst8_T3]
    simp only [stackOpCost, ones, List.length_replicate, List.length_nil]
    have hpow3 : (t + 1) ^ (2 + 1) ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hpow2 : t ^ 2 ≤ (n + 1) ^ 3 := by
      calc t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ t) 2
        _ ≤ (t + 1) ^ (2 + 1) := Nat.pow_le_pow_right (Nat.succ_pos t) (by omega)
        _ ≤ (n + 1) ^ 3 := hpow3
    have ht_le3 : t + 1 ≤ (n + 1) ^ 3 :=
      (Nat.add_le_add_right htle 1).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : 1 ≤ 3))
    have h1_le3 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    omega
  · simp [em9, em8, em7, em6, em5, st4, applyStackOp, em3, em2, em1]
  · rw [fr9 sT (by decide), fr8 sT (by decide), fr7 sT (by decide) (by decide), h6T]
  · rw [fr9 sQ (by decide), fr8 sQ (by decide), h7Q, h6A, hst6_Q, htsq]; simp [ones]
  · rw [fr9 sBase (by decide), h8B]
  · rw [fr9 sLF (by decide), fr8 sLF (by decide), fr7 sLF (by decide) (by decide),
        fr6 sLF (by decide) (by decide) (by decide) (by decide), fr5 sLF (by decide)]
    simp [st4, applyStackOp, Fin.ext_iff, fr3 sLF (by decide), fr2 sLF (by decide), h1LF]
  · rw [fr9 sAcc (by decide), fr8 sAcc (by decide), h7A]
  · rw [fr9 sDst (by decide), fr8 sDst (by decide), fr7 sDst (by decide) (by decide), h6D]
  · rw [fr9 sT1 (by decide), fr8 sT1 (by decide), fr7 sT1 (by decide) (by decide), h6T1]
  · rw [fr9 sT2 (by decide), fr8 sT2 (by decide), fr7 sT2 (by decide) (by decide), h6T2]
  · intro idx i1 i2 i3 i4 i5 i6 i7 i8 i9
    rw [fr9 idx i7, fr8 idx i3, fr7 idx i5 i2, fr6 idx i5 i6 i8 i9, fr5 idx i6]
    simp [st4, applyStackOp, i5, fr3 idx i5, fr2 idx i2, fr1 idx i1 i3 i4 i5 i6 i7 i8 i9]

-- Subroutine 2: cFoldX
lemma cFoldX_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    {m B : Nat} {r : Bits} (hmB : m + 1 ≤ B) :
    ∀ (rem z : Bits) (s : StackState 24),
      z.length = m →
      s.stk sM = ones m →
      s.stk sRij = r →
      s.stk sCurX = rem →
      s.stk sV = z →
      s.stk sT1 = [] →
      s.stk sT2 = [] →
      (s.stk sCand).length ≤ B →
      (s.stk sDig).length ≤ B →
      (s.stk sT3).length ≤ B →
      ∃ s', CmdExec f cf cFoldX s s'
          (rem.length * (cf 0 (4 * m + 2 * r.length + 5) + 400 * (m + r.length + 1) + 10 * B + 300) + 1) ∧
        s'.emitted = s.emitted ∧
        s'.stk sCurX = [] ∧
        s'.stk sV = rem.foldl (fun z b => f 0 (pack [ones m, r, z ++ [b]])) z ∧
        (s'.stk sV).length = m ∧
        s'.stk sT1 = [] ∧ s'.stk sT2 = [] ∧
        (s'.stk sCand).length ≤ B ∧ (s'.stk sDig).length ≤ B ∧ (s'.stk sT3).length ≤ B ∧
        (∀ idx, idx ≠ sCurX → idx ≠ sV → idx ≠ sCand → idx ≠ sDig →
          idx ≠ sT1 → idx ≠ sT2 → idx ≠ sT3 → s'.stk idx = s.stk idx) := by
  intro rem
  induction rem with
  | nil =>
    intro z s hz _ _ hCurX hV hT1 hT2 hC hD hT3
    exact ⟨s, (CmdExec.whileEmpty hCurX).mono (by simp), rfl, hCurX, hV, by rw [hV]; exact hz,
      hT1, hT2, hC, hD, hT3, fun _ _ _ _ _ _ _ _ => rfl⟩
  | cons b bs ih =>
    intro z s hz hM hR hCurX hV hT1 hT2 hC hD hT3
    have hne : s.stk sCurX ≠ [] := by rw [hCurX]; simp
    obtain ⟨sa, ea, ema, haC, fra⟩ := cClear_exec (f := f) (cf := cf) sCand s
    set sb := applyStackOp f (.push sCand b) (applyStackOp f (.pop sCurX) sa)
    have eb : CmdExec f cf (.branch sCurX .skip
        (.seq (cPop sCurX) (cPush sCand false))
        (.seq (cPop sCurX) (cPush sCand true))) sa sb 6 := by
      have hsaX : sa.stk sCurX = b :: bs := by rw [fra sCurX (by decide), hCurX]
      have es := (CmdExec.op (f := f) (cf := cf) (.pop sCurX) sa).seq
        (CmdExec.op (f := f) (cf := cf) (.push sCand b) _)
      cases b
      · exact (CmdExec.branchFalse hsaX es).mono (by simp [stackOpCost])
      · exact (CmdExec.branchTrue hsaX es).mono (by simp [stackOpCost])
    have hsb_T1 : sb.stk sT1 = [] := by simp [sb, applyStackOp, Fin.ext_iff, fra sT1 (by decide), hT1]
    have hsb_T2 : sb.stk sT2 = [] := by simp [sb, applyStackOp, Fin.ext_iff, fra sT2 (by decide), hT2]
    have hsb_V : sb.stk sV = z := by simp [sb, applyStackOp, Fin.ext_iff, fra sV (by decide), hV]
    have hsb_C : sb.stk sCand = [b] := by simp [sb, applyStackOp, Fin.ext_iff, haC]
    obtain ⟨sc, ec, emc, hcC, hcT1, hcT2, frc⟩ :=
      h3PrependCopy (f := f) (cf := cf) sV sCand sT1 sT2 sb hsb_T1 hsb_T2
    rw [hsb_V, hsb_C] at hcC
    obtain ⟨sd, ed, emd, hdT3, frd⟩ := cClear_exec (f := f) (cf := cf) sT3 sc
    have hsd_T1 : sd.stk sT1 = [] := by rw [frd sT1 (by decide), hcT1]
    have hsd_T2 : sd.stk sT2 = [] := by rw [frd sT2 (by decide), hcT2]
    obtain ⟨se, ee, eme, heT3, heT1, heT2, fre⟩ :=
      h3PrependPack (f := f) (cf := cf) sCand sT3 sT1 sT2 sd hsd_T1 hsd_T2
    obtain ⟨sf, ef, emf, hfT3, hfT1, hfT2, frf⟩ :=
      h3PrependPack (f := f) (cf := cf) sRij sT3 sT1 sT2 se heT1 heT2
    obtain ⟨sg, eg, emg, hgT3, hgT1, hgT2, frg⟩ :=
      h3PrependPack (f := f) (cf := cf) sM sT3 sT1 sT2 sf hfT1 hfT2
    have hsd_C : sd.stk sCand = z ++ [b] := by rw [frd sCand (by decide), hcC]
    have hse_R : se.stk sRij = r := by
      rw [fre sRij (by decide) (by decide) (by decide), frd sRij (by decide),
          frc sRij (by decide) (by decide) (by decide)]
      simp [sb, applyStackOp, Fin.ext_iff, fra sRij (by decide), hR]
    have hsf_M : sf.stk sM = ones m := by
      rw [frf sM (by decide) (by decide) (by decide), fre sM (by decide) (by decide) (by decide),
          frd sM (by decide), frc sM (by decide) (by decide) (by decide)]
      simp [sb, applyStackOp, Fin.ext_iff, fra sM (by decide), hM]
    have hgT3_eq : sg.stk sT3 = pack [ones m, r, z ++ [b]] := by
      rw [hgT3, hsf_M, hfT3, hse_R, heT3, hsd_C, hdT3]
      simp [pack, List.append_assoc]
    obtain ⟨sh, eh, emh, hhT3, hhDig, hhT1, frh⟩ :=
      h3CallFwd (f := f) (cf := cf) 0 sT3 sDig sT1 sg
    rw [hgT3_eq] at hhDig
    have hsh_T2 : sh.stk sT2 = [] := by rw [frh sT2 (by decide) (by decide) (by decide), hgT2]
    obtain ⟨si, ei, emi, hiV, hiT1, hiT2, fri⟩ :=
      h3CopyTo (f := f) (cf := cf) sDig sV sT1 sT2 sh hhT1 hsh_T2
    rw [hhDig] at hiV
    set z' := f 0 (pack [ones m, r, z ++ [b]])
    have hz'_len : z'.length = m := hF_len m r (z ++ [b]) (by simp [hz])
    have hsi_M : si.stk sM = ones m := by
      rw [fri sM (by decide) (by decide) (by decide), frh sM (by decide) (by decide) (by decide),
          frg sM (by decide) (by decide) (by decide), hsf_M]
    have hsi_R : si.stk sRij = r := by
      rw [fri sRij (by decide) (by decide) (by decide), frh sRij (by decide) (by decide) (by decide),
          frg sRij (by decide) (by decide) (by decide), frf sRij (by decide) (by decide) (by decide), hse_R]
    have hsi_CurX : si.stk sCurX = bs := by
      rw [fri sCurX (by decide) (by decide) (by decide), frh sCurX (by decide) (by decide) (by decide),
          frg sCurX (by decide) (by decide) (by decide), frf sCurX (by decide) (by decide) (by decide),
          fre sCurX (by decide) (by decide) (by decide), frd sCurX (by decide),
          frc sCurX (by decide) (by decide) (by decide)]
      simp [sb, applyStackOp, Fin.ext_iff, fra sCurX (by decide), hCurX]
    have hsi_C : (si.stk sCand).length ≤ B := by
      rw [fri sCand (by decide) (by decide) (by decide), frh sCand (by decide) (by decide) (by decide),
          frg sCand (by decide) (by decide) (by decide), frf sCand (by decide) (by decide) (by decide),
          fre sCand (by decide) (by decide) (by decide), hsd_C]
      simp [hz]; omega
    have hsi_D : (si.stk sDig).length ≤ B := by
      rw [fri sDig (by decide) (by decide) (by decide), hhDig]; omega
    have hsi_T3 : (si.stk sT3).length ≤ B := by
      rw [fri sT3 (by decide) (by decide) (by decide), hhT3]; simp
    obtain ⟨s', eRec, emRec, h'X, h'V, h'Vlen, h'T1, h'T2, h'C, h'D, h'T3, frRec⟩ :=
      ih z' si hz'_len hsi_M hsi_R hsi_CurX hiV hiT1 hiT2 hsi_C hsi_D hsi_T3
    have hbody := ea.seq (eb.seq (ec.seq (ed.seq (ee.seq (ef.seq (eg.seq (eh.seq ei)))))))
    have hfull := CmdExec.whileStep hne hbody eRec
    have hsc_T3 : sc.stk sT3 = s.stk sT3 := by
      rw [frc sT3 (by decide) (by decide) (by decide)]
      simp [sb, applyStackOp, Fin.ext_iff, fra sT3 (by decide)]
    have hsg_D : sg.stk sDig = s.stk sDig := by
      rw [frg sDig (by decide) (by decide) (by decide), frf sDig (by decide) (by decide) (by decide),
          fre sDig (by decide) (by decide) (by decide), frd sDig (by decide),
          frc sDig (by decide) (by decide) (by decide)]
      simp [sb, applyStackOp, Fin.ext_iff, fra sDig (by decide)]
    have hsh_V : sh.stk sV = z := by
      rw [frh sV (by decide) (by decide) (by decide), frg sV (by decide) (by decide) (by decide),
          frf sV (by decide) (by decide) (by decide), fre sV (by decide) (by decide) (by decide),
          frd sV (by decide), frc sV (by decide) (by decide) (by decide), hsb_V]
    have hpack_len : (pack [ones m, r, z ++ [b]]).length = 4 * m + 2 * r.length + 5 := by
      simp [pack, ones, hz]; omega
    refine ⟨s', hfull.mono ?_, ?_, h'X, ?_, h'Vlen, h'T1, h'T2, h'C, h'D, h'T3, ?_⟩
    · have hz'_len' : (f 0 (pack [ones m, r, z ++ [b]])).length = m := hz'_len
      rw [hsb_V, hsc_T3, hsd_C, hse_R, hsf_M, hgT3_eq, hsg_D, hgT1, hsh_V, hhDig, hpack_len, hz'_len']
      simp only [ones, List.length_replicate, List.length_nil, List.length_append, List.length_cons, hz]
      set U := cf 0 (4 * m + 2 * r.length + 5) + 400 * (m + r.length + 1) + 10 * B + 300
      have hmul : (bs.length + 1) * U = U + bs.length * U := by ring
      omega
    · simp [emRec, emi, emh, emg, emf, eme, emd, emc, sb, ema, applyStackOp]
    · simpa [List.foldl_cons] using h'V
    · intro idx i1 i2 i3 i4 i5 i6 i7
      rw [frRec idx i1 i2 i3 i4 i5 i6 i7, fri idx i2 i5 i6, frh idx i7 i4 i5,
          frg idx i7 i5 i6, frf idx i7 i5 i6, fre idx i7 i5 i6, frd idx i7, frc idx i3 i5 i6]
      simp [sb, applyStackOp, i3, i1, fra idx i3]

-- Clean invariant for cCellBody / cInnerLoop / cOuterLoop
def H3Inv (s : StackState 24) (L : Nat) : Prop :=
  s.stk sT1 = [] ∧ s.stk sT2 = [] ∧
  (s.stk sFlag = [true] ∨ s.stk sFlag = []) ∧
  (s.stk sK).length ≤ L ∧
  (s.stk sX).length ≤ L ∧
  (s.stk sRij).length ≤ L ∧
  (s.stk sCurX).length ≤ L ∧
  (s.stk sV).length ≤ L ∧
  (s.stk sCand).length ≤ L ∧
  (s.stk sDig).length ≤ L ∧
  (s.stk sRemN).length ≤ L ∧
  (s.stk sLF).length ≤ L ∧
  (s.stk sAcc).length ≤ L ∧
  (s.stk sDst).length ≤ L ∧
  (s.stk sT3).length ≤ L

def cellBound (cf : Fin 2 → Nat → Nat) (L : Nat) : Nat :=
  L * (cf 0 (6 * L + 5) + 1000 * L + 1000) + 500 * L + 500

-- Subroutine 3: cCellBody
set_option maxHeartbeats 800000 in
lemma cCellBody_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    {m L : Nat} (hmL : m + 1 ≤ L) (hL1 : 1 ≤ L) (s : StackState 24)
    (hsM : s.stk sM = ones m)
    (hinv : H3Inv s L) :
    ∃ s', CmdExec f cf cCellBody s s' (cellBound cf L) ∧
      H3Inv s' L ∧
      (∀ idx, idx ≠ sK → idx ≠ sRij → idx ≠ sCurX → idx ≠ sV → idx ≠ sCand →
        idx ≠ sDig → idx ≠ sRemN → idx ≠ sFlag → idx ≠ sLF → idx ≠ sAcc →
        idx ≠ sDst → idx ≠ sT1 → idx ≠ sT2 → idx ≠ sT3 → s'.stk idx = s.stk idx) ∧
      (∀ r kRest remN,
        s.stk sFlag = [true] →
        unpackOneSpec (s.stk sK) = some (r, kRest) →
        s.stk sRemN = ones remN →
        s'.stk sFlag = [true] ∧
        s'.stk sK = kRest ∧
        s'.emitted = s.emitted ++ foldCell (f 0) m r (s.stk sX) ∧
        s'.stk sRemN = ones (remN - m)) := by
  rcases hinv with ⟨hT1, hT2, hFl, hK, hX, hRij, hCurX, hV, hC, hD, hRN, hLF, hAcc, hDst, hT3⟩
  rcases hFl with hFlT | hFlE
  · -- sFlag = [true]
    obtain ⟨st1, e1, em1, h1T1, h1T2, h1LF, h1u, fr1⟩ :=
      h3UnpackOne (f := f) (cf := cf) sK sRij sFlag sT1 sT2 sLF s
    cases hu : unpackOneSpec (s.stk sK) with
    | none =>
      rw [hu] at h1u
      rcases h1u with ⟨h1Fl, h1Rij, h1Klen⟩
      have e2 := cIfFlag_empty (f := f) (cf := cf)
        (body := cSeqs [cCopyTo sM sV sT1 sT2, cCopyTo sX sCurX sT1 sT2, cFoldX,
          cEmitStack sV, cCopyTo sM sAcc sT1 sT2, cTakePrefix sRemN sAcc sDst sLF sT1]) h1Fl
      have eFull := cIfFlag_true hFlT (e1.seq e2)
      refine ⟨st1, eFull.mono ?_, ?_, ?_, ?_⟩
      · unfold cellBound
        rw [hFlT, hT1, hT2]
        simp only [List.length_cons, List.length_nil]
        omega
      · refine ⟨h1T1, h1T2, Or.inr h1Fl, h1Klen.trans hK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [fr1 sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hX
        · rw [h1Rij]; simp
        · rw [fr1 sCurX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCurX
        · rw [fr1 sV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hV
        · rw [fr1 sCand (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hC
        · rw [fr1 sDig (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD
        · rw [fr1 sRemN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRN
        · rw [h1LF]; simp
        · rw [fr1 sAcc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hAcc
        · rw [fr1 sDst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hDst
        · rw [fr1 sT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT3
      · intro idx iK iR _ _ _ _ _ iFl iLF _ _ iT1 iT2 _
        exact fr1 idx iK iR iFl iT1 iT2 iLF
      · intro r kRest remN _ hsome _
        cases hsome
    | some p =>
      rcases p with ⟨r, kRest⟩
      rw [hu] at h1u
      rcases h1u with ⟨h1Fl, h1Rij, h1K⟩
      have hulen := unpackOneSpec_some_length hu
      have hr_le : r.length ≤ L := by omega
      have hkRest_le : kRest.length ≤ L := by omega
      have h1M : st1.stk sM = ones m := by
        rw [fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM]
      have h1X : st1.stk sX = s.stk sX :=
        fr1 sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h1V_le : (st1.stk sV).length ≤ L := by
        rw [fr1 sV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hV
      have h1CurX_le : (st1.stk sCurX).length ≤ L := by
        rw [fr1 sCurX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCurX
      obtain ⟨st2, e2, em2, h2V, h2T1, h2T2, fr2⟩ :=
        h3CopyTo (f := f) (cf := cf) sM sV sT1 sT2 st1 h1T1 h1T2
      rw [h1M] at h2V
      have h2X : st2.stk sX = s.stk sX := by
        rw [fr2 sX (by decide) (by decide) (by decide), h1X]
      have h2CurX_le : (st2.stk sCurX).length ≤ L := by
        rw [fr2 sCurX (by decide) (by decide) (by decide)]; exact h1CurX_le
      obtain ⟨st3, e3, em3, h3CurX, h3T1, h3T2, fr3⟩ :=
        h3CopyTo (f := f) (cf := cf) sX sCurX sT1 sT2 st2 h2T1 h2T2
      rw [h2X] at h3CurX
      have h3M : st3.stk sM = ones m := by
        rw [fr3 sM (by decide) (by decide) (by decide), fr2 sM (by decide) (by decide) (by decide), h1M]
      have h3R : st3.stk sRij = r := by
        rw [fr3 sRij (by decide) (by decide) (by decide), fr2 sRij (by decide) (by decide) (by decide), h1Rij]
      have h3V : st3.stk sV = ones m := by
        rw [fr3 sV (by decide) (by decide) (by decide), h2V]
      have h3C : (st3.stk sCand).length ≤ L := by
        rw [fr3 sCand (by decide) (by decide) (by decide), fr2 sCand (by decide) (by decide) (by decide),
            fr1 sCand (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hC
      have h3D : (st3.stk sDig).length ≤ L := by
        rw [fr3 sDig (by decide) (by decide) (by decide), fr2 sDig (by decide) (by decide) (by decide),
            fr1 sDig (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD
      have h3T3 : (st3.stk sT3).length ≤ L := by
        rw [fr3 sT3 (by decide) (by decide) (by decide), fr2 sT3 (by decide) (by decide) (by decide),
            fr1 sT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT3
      obtain ⟨st4, e4, em4, h4CurX, h4V, h4Vlen, h4T1, h4T2, h4C, h4D, h4T3, fr4⟩ :=
        cFoldX_exec (f := f) (cf := cf) hF_len hmL (s.stk sX) (ones m) st3
          (by simp [ones]) h3M h3R h3CurX h3V h3T1 h3T2 h3C h3D h3T3
      obtain ⟨st5, e5, em5, h5V, fr5⟩ := cEmitStack_exec (f := f) (cf := cf) sV st4
      have h5T1 : st5.stk sT1 = [] := by rw [fr5 sT1 (by decide), h4T1]
      have h5T2 : st5.stk sT2 = [] := by rw [fr5 sT2 (by decide), h4T2]
      have h5M : st5.stk sM = ones m := by
        rw [fr5 sM (by decide), fr4 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3M]
      have h5Acc_le : (st5.stk sAcc).length ≤ L := by
        rw [fr5 sAcc (by decide), fr4 sAcc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr3 sAcc (by decide) (by decide) (by decide), fr2 sAcc (by decide) (by decide) (by decide),
            fr1 sAcc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hAcc
      obtain ⟨st6, e6, em6, h6Acc, h6T1, h6T2, fr6⟩ :=
        h3CopyTo (f := f) (cf := cf) sM sAcc sT1 sT2 st5 h5T1 h5T2
      rw [h5M] at h6Acc
      have h6RN : st6.stk sRemN = s.stk sRemN := by
        rw [fr6 sRemN (by decide) (by decide) (by decide), fr5 sRemN (by decide),
            fr4 sRemN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr3 sRemN (by decide) (by decide) (by decide), fr2 sRemN (by decide) (by decide) (by decide),
            fr1 sRemN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have h6Dst_le : (st6.stk sDst).length ≤ L := by
        rw [fr6 sDst (by decide) (by decide) (by decide), fr5 sDst (by decide),
            fr4 sDst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr3 sDst (by decide) (by decide) (by decide), fr2 sDst (by decide) (by decide) (by decide),
            fr1 sDst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hDst
      have h6LF : st6.stk sLF = [] := by
        rw [fr6 sLF (by decide) (by decide) (by decide), fr5 sLF (by decide),
            fr4 sLF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr3 sLF (by decide) (by decide) (by decide), fr2 sLF (by decide) (by decide) (by decide), h1LF]
      obtain ⟨st7, e7, em7, h7Acc, h7T1, h7tp, fr7⟩ :=
        h3TakePrefix (f := f) (cf := cf) sRemN sAcc sDst sLF sT1 st6
      have eInner := e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))
      have eFull := cIfFlag_true hFlT (e1.seq (cIfFlag_true h1Fl eInner))
      have h7RN_le : (st7.stk sRemN).length ≤ L := by
        split_ifs at h7tp with hle
        · rw [h7tp.2.2, h6RN]; simp; omega
        · rw [h7tp.2.2]; simp
      have h7Dst_le : (st7.stk sDst).length ≤ L := by
        split_ifs at h7tp with hle
        · rw [h7tp.2.1, h6Acc]; simp [ones]; omega
        · rw [h7tp.2.1]; simp
      have h7LF_le : (st7.stk sLF).length ≤ L := by
        split_ifs at h7tp with hle
        · rw [h7tp.1]; simp; omega
        · rw [h7tp.1]; simp
      have h7Fl : st7.stk sFlag = [true] := by
        rw [fr7 sFlag (by decide) (by decide) (by decide) (by decide) (by decide),
            fr6 sFlag (by decide) (by decide) (by decide), fr5 sFlag (by decide),
            fr4 sFlag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr3 sFlag (by decide) (by decide) (by decide), fr2 sFlag (by decide) (by decide) (by decide), h1Fl]
      have h7K : st7.stk sK = kRest := by
        rw [fr7 sK (by decide) (by decide) (by decide) (by decide) (by decide),
            fr6 sK (by decide) (by decide) (by decide), fr5 sK (by decide),
            fr4 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr3 sK (by decide) (by decide) (by decide), fr2 sK (by decide) (by decide) (by decide), h1K]
      have hcf_le : cf 0 (4 * m + 2 * r.length + 5) ≤ cf 0 (6 * L + 5) :=
        hcf_mono 0 _ _ (by omega)
      refine ⟨st7, eFull.mono ?_, ?_, ?_, ?_⟩
      · unfold cellBound
        rw [hFlT, hT1, hT2, h1M, h2X, h4Vlen, h5M, h6Acc, h6LF, h6T1]
        simp only [ones, List.length_replicate, List.length_cons, List.length_nil]
        have hx_mul : (s.stk sX).length * (cf 0 (4 * m + 2 * r.length + 5) + 400 * (m + r.length + 1) + 10 * L + 300) ≤
            L * (cf 0 (6 * L + 5) + 1000 * L + 1000) := by
          apply Nat.mul_le_mul hX
          omega
        omega
      · refine ⟨h7T1, ?_, Or.inl h7Fl, by rw [h7K]; exact hkRest_le, ?_, ?_, ?_, ?_, ?_, ?_,
          h7RN_le, h7LF_le, by rw [h7Acc]; simp, h7Dst_le, ?_⟩
        · rw [fr7 sT2 (by decide) (by decide) (by decide) (by decide) (by decide), h6T2]
        · rw [fr7 sX (by decide) (by decide) (by decide) (by decide) (by decide),
              fr6 sX (by decide) (by decide) (by decide), fr5 sX (by decide),
              fr4 sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr3 sX (by decide) (by decide) (by decide), h2X]; exact hX
        · rw [fr7 sRij (by decide) (by decide) (by decide) (by decide) (by decide),
              fr6 sRij (by decide) (by decide) (by decide), fr5 sRij (by decide),
              fr4 sRij (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3R]
          exact hr_le
        · rw [fr7 sCurX (by decide) (by decide) (by decide) (by decide) (by decide),
              fr6 sCurX (by decide) (by decide) (by decide), fr5 sCurX (by decide), h4CurX]; simp
        · rw [fr7 sV (by decide) (by decide) (by decide) (by decide) (by decide),
              fr6 sV (by decide) (by decide) (by decide), h5V]; simp
        · rw [fr7 sCand (by decide) (by decide) (by decide) (by decide) (by decide),
              fr6 sCand (by decide) (by decide) (by decide), fr5 sCand (by decide)]; exact h4C
        · rw [fr7 sDig (by decide) (by decide) (by decide) (by decide) (by decide),
              fr6 sDig (by decide) (by decide) (by decide), fr5 sDig (by decide)]; exact h4D
        · rw [fr7 sT3 (by decide) (by decide) (by decide) (by decide) (by decide),
              fr6 sT3 (by decide) (by decide) (by decide), fr5 sT3 (by decide)]; exact h4T3
      · intro idx iK iR iCX iV iC iD iRN iFl iLF iAcc iDst iT1 iT2 iT3
        rw [fr7 idx iRN iAcc iDst iLF iT1, fr6 idx iAcc iT1 iT2, fr5 idx iV,
            fr4 idx iCX iV iC iD iT1 iT2 iT3, fr3 idx iCX iT1 iT2, fr2 idx iV iT1 iT2,
            fr1 idx iK iR iFl iT1 iT2 iLF]
      · intro r' kRest' remN _ hsome hRN_eq
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨hr', hk'⟩
        rw [← hr', ← hk']
        refine ⟨h7Fl, h7K, ?_, ?_⟩
        · rw [em7, em6, em5, em4, em3, em2, em1, h4V]; rfl
        · rw [h6Acc, h6RN, hRN_eq] at h7tp
          simp only [ones, List.length_replicate] at h7tp
          split_ifs at h7tp with hle
          · rw [h7tp.2.2]; exact ones_drop remN m
          · rw [h7tp.2.2]
            have hzero : remN - m = 0 := by omega
            rw [hzero]; rfl
  · -- sFlag = []
    have eSkip := cIfFlag_empty (f := f) (cf := cf)
      (body := cSeqs [cUnpackOne sK sRij sFlag sT1 sT2 sLF,
        cIfFlag sFlag (cSeqs [cCopyTo sM sV sT1 sT2, cCopyTo sX sCurX sT1 sT2, cFoldX,
          cEmitStack sV, cCopyTo sM sAcc sT1 sT2, cTakePrefix sRemN sAcc sDst sLF sT1])]) hFlE
    refine ⟨s, eSkip.mono (by unfold cellBound; omega),
      ⟨hT1, hT2, Or.inr hFlE, hK, hX, hRij, hCurX, hV, hC, hD, hRN, hLF, hAcc, hDst, hT3⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩
    intro r kRest remN hcontra
    rw [hFlE] at hcontra; cases hcontra

-- Subroutine 4a: cInnerLoop
lemma cInnerLoop_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    {m L : Nat} (hmL : m + 1 ≤ L) (hL1 : 1 ≤ L) :
    ∀ (cntJ : Nat) (s : StackState 24),
      s.stk sRemJ = ones cntJ →
      s.stk sM = ones m →
      H3Inv s L →
      ∃ s', CmdExec f cf cInnerLoop s s' (cntJ * (cellBound cf L + 10) + 1) ∧
        s'.stk sRemJ = [] ∧
        H3Inv s' L ∧
        (∀ idx, idx ≠ sRemJ → idx ≠ sK → idx ≠ sRij → idx ≠ sCurX → idx ≠ sV → idx ≠ sCand →
          idx ≠ sDig → idx ≠ sRemN → idx ≠ sFlag → idx ≠ sLF → idx ≠ sAcc →
          idx ≠ sDst → idx ≠ sT1 → idx ≠ sT2 → idx ≠ sT3 → s'.stk idx = s.stk idx) ∧
        (∀ (ws : List Bits) (kRest : Bits) (remN : Nat),
          ws.length = cntJ →
          s.stk sFlag = [true] →
          s.stk sK = pack ws ++ kRest →
          s.stk sRemN = ones remN →
          s'.stk sFlag = [true] ∧
          s'.stk sK = kRest ∧
          s'.emitted = s.emitted ++ evalRow (f 0) (s.stk sX) m ws ∧
          s'.stk sRemN = ones (remN - cntJ * m)) := by
  intro cntJ
  induction cntJ with
  | zero =>
    intro s hRJ _ hinv
    refine ⟨s, (CmdExec.whileEmpty hRJ).mono (by simp), hRJ, hinv,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩
    intro ws kRest remN hlen hFl hK hRN
    cases ws with
    | nil =>
      refine ⟨hFl, by simpa [pack] using hK, by simp [evalRow], by simpa using hRN⟩
    | cons _ _ => simp at hlen
  | succ c ih =>
    intro s hRJ hM hinv
    have hne : s.stk sRemJ ≠ [] := by rw [hRJ]; simp [ones, List.replicate_succ]
    have ep := CmdExec.op (f := f) (cf := cf) (.pop sRemJ) s
    set sa := applyStackOp f (.pop sRemJ) s
    have hsa_RJ : sa.stk sRemJ = ones c := by simp [sa, applyStackOp, hRJ, ones, List.replicate_succ]
    have hsa_M : sa.stk sM = ones m := by simp [sa, applyStackOp, Fin.ext_iff, hM]
    have hsa_inv : H3Inv sa L := by
      rcases hinv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      exact ⟨by simp [sa, applyStackOp, Fin.ext_iff, h1], by simp [sa, applyStackOp, Fin.ext_iff, h2],
        by simpa [sa, applyStackOp, Fin.ext_iff] using h3, by simpa [sa, applyStackOp, Fin.ext_iff] using h4,
        by simpa [sa, applyStackOp, Fin.ext_iff] using h5, by simpa [sa, applyStackOp, Fin.ext_iff] using h6,
        by simpa [sa, applyStackOp, Fin.ext_iff] using h7, by simpa [sa, applyStackOp, Fin.ext_iff] using h8,
        by simpa [sa, applyStackOp, Fin.ext_iff] using h9, by simpa [sa, applyStackOp, Fin.ext_iff] using h10,
        by simpa [sa, applyStackOp, Fin.ext_iff] using h11, by simpa [sa, applyStackOp, Fin.ext_iff] using h12,
        by simpa [sa, applyStackOp, Fin.ext_iff] using h13, by simpa [sa, applyStackOp, Fin.ext_iff] using h14,
        by simpa [sa, applyStackOp, Fin.ext_iff] using h15⟩
    obtain ⟨sb, eb, hsb_inv, frb, hcell⟩ :=
      cCellBody_exec (f := f) (cf := cf) hF_len hcf_mono hmL hL1 sa hsa_M hsa_inv
    have hsb_RJ : sb.stk sRemJ = ones c := by
      rw [frb sRemJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsa_RJ]
    have hsb_M : sb.stk sM = ones m := by
      rw [frb sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsa_M]
    obtain ⟨s', eRec, h'RJ, h'inv, frRec, hrec⟩ := ih sb hsb_RJ hsb_M hsb_inv
    have hfull := CmdExec.whileStep hne (ep.seq eb) eRec
    refine ⟨s', hfull.mono ?_, h'RJ, h'inv, ?_, ?_⟩
    · simp only [stackOpCost]
      have hmul : (c + 1) * (cellBound cf L + 10) = (cellBound cf L + 10) + c * (cellBound cf L + 10) := by ring
      omega
    · intro idx iRJ iK iR iCX iV iC iD iRN iFl iLF iAcc iDst iT1 iT2 iT3
      rw [frRec idx iRJ iK iR iCX iV iC iD iRN iFl iLF iAcc iDst iT1 iT2 iT3,
          frb idx iK iR iCX iV iC iD iRN iFl iLF iAcc iDst iT1 iT2 iT3]
      simp [sa, applyStackOp, iRJ]
    · intro ws kRest remN hlen hFl hK hRN
      cases ws with
      | nil => simp at hlen
      | cons w ws' =>
        simp only [List.length_cons] at hlen
        have hlen' : ws'.length = c := by omega
        have hsa_Fl : sa.stk sFlag = [true] := by simp [sa, applyStackOp, Fin.ext_iff, hFl]
        have hsa_K : sa.stk sK = pack [w] ++ (pack ws' ++ kRest) := by
          simp only [sa, applyStackOp, Function.update_of_ne (by decide : sK ≠ sRemJ), hK]
          simp [pack, List.append_assoc]
        have hsa_u : unpackOneSpec (sa.stk sK) = some (w, pack ws' ++ kRest) := by
          rw [hsa_K]; exact unpackOneSpec_pack_cons w (pack ws' ++ kRest)
        have hsa_RN : sa.stk sRemN = ones remN := by simp [sa, applyStackOp, Fin.ext_iff, hRN]
        obtain ⟨hsb_Fl, hsb_K, hsb_em, hsb_RN⟩ := hcell w (pack ws' ++ kRest) remN hsa_Fl hsa_u hsa_RN
        obtain ⟨h'Fl, h'K, h'em, h'RN⟩ := hrec ws' kRest (remN - m) hlen' hsb_Fl hsb_K hsb_RN
        have hsa_X : sa.stk sX = s.stk sX := by simp [sa, applyStackOp, Fin.ext_iff]
        have hsb_X : sb.stk sX = s.stk sX := by
          rw [frb sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsa_X]
        refine ⟨h'Fl, h'K, ?_, ?_⟩
        · rw [h'em, hsb_em, hsb_X, hsa_X]
          simp [sa, applyStackOp, evalRow, List.append_assoc]
        · rw [h'RN, Nat.sub_sub]
          congr 1
          have : m + c * m = (c + 1) * m := by ring
          rw [this]

-- Subroutine 4b: cOuterLoop
lemma cOuterLoop_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    {q L : Nat} (hqL : q ≤ L) (hL1 : 1 ≤ L) :
    ∀ (cntI m0 : Nat) (s : StackState 24),
      m0 + cntI + 1 ≤ L →
      s.stk sRemI = ones cntI →
      s.stk sM = ones m0 →
      s.stk sQ = ones q →
      (s.stk sRemJ).length ≤ L →
      H3Inv s L →
      ∃ s', CmdExec f cf cOuterLoop s s' (cntI * (q * (cellBound cf L + 10) + 60 * L + 60) + 1) ∧
        s'.stk sRemI = [] ∧
        H3Inv s' L ∧
        (∀ idx, idx ≠ sRemI → idx ≠ sM → idx ≠ sRemJ → idx ≠ sK → idx ≠ sRij → idx ≠ sCurX →
          idx ≠ sV → idx ≠ sCand → idx ≠ sDig → idx ≠ sRemN → idx ≠ sFlag → idx ≠ sLF →
          idx ≠ sAcc → idx ≠ sDst → idx ≠ sT1 → idx ≠ sT2 → idx ≠ sT3 → s'.stk idx = s.stk idx) ∧
        (∀ (rows : List (List Bits)) (kRest : Bits) (remN : Nat),
          rows.length = cntI →
          (∀ row ∈ rows, row.length = q) →
          s.stk sFlag = [true] →
          s.stk sK = (rows.map pack).flatten ++ kRest →
          s.stk sRemN = ones remN →
          s'.stk sFlag = [true] ∧
          s'.stk sK = kRest ∧
          s'.emitted = s.emitted ++ evalRows (f 0) (s.stk sX) (m0 + 1) rows ∧
          s'.stk sRemN = ones (remN - (evalRows (f 0) (s.stk sX) (m0 + 1) rows).length)) := by
  intro cntI
  induction cntI with
  | zero =>
    intro m0 s _ hRI _ _ _ hinv
    refine ⟨s, (CmdExec.whileEmpty hRI).mono (by simp), hRI, hinv,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩
    intro rows kRest remN hlen _ hFl hK hRN
    cases rows with
    | nil =>
      refine ⟨hFl, by simpa using hK, by simp [evalRows], by simpa [evalRows] using hRN⟩
    | cons _ _ => simp at hlen
  | succ c ih =>
    intro m0 s hm_le hRI hM hQ hRJ_le hinv
    have hne : s.stk sRemI ≠ [] := by rw [hRI]; simp [ones, List.replicate_succ]
    have e1 := CmdExec.op (f := f) (cf := cf) (.pop sRemI) s
    set s1 := applyStackOp f (.pop sRemI) s
    have e2 := CmdExec.op (f := f) (cf := cf) (.push sM true) s1
    set s2 := applyStackOp f (.push sM true) s1
    have hs2_T1 : s2.stk sT1 = [] := by simp [s2, s1, applyStackOp, Fin.ext_iff, hinv.1]
    have hs2_T2 : s2.stk sT2 = [] := by simp [s2, s1, applyStackOp, Fin.ext_iff, hinv.2.1]
    have hs2_Q : s2.stk sQ = ones q := by simp [s2, s1, applyStackOp, Fin.ext_iff, hQ]
    have hs2_RJ_le : (s2.stk sRemJ).length ≤ L := by simpa [s2, s1, applyStackOp, Fin.ext_iff] using hRJ_le
    obtain ⟨s3, e3, em3, h3RJ, h3T1, h3T2, fr3⟩ :=
      h3CopyTo (f := f) (cf := cf) sQ sRemJ sT1 sT2 s2 hs2_T1 hs2_T2
    rw [hs2_Q] at h3RJ
    have hs3_M : s3.stk sM = ones (m0 + 1) := by
      rw [fr3 sM (by decide) (by decide) (by decide)]
      simp [s2, s1, applyStackOp, Fin.ext_iff, hM, ones, List.replicate_succ]
    have hs3_RI : s3.stk sRemI = ones c := by
      rw [fr3 sRemI (by decide) (by decide) (by decide)]
      simp [s2, s1, applyStackOp, Fin.ext_iff, hRI, ones, List.replicate_succ]
    have hs3_Q : s3.stk sQ = ones q := by
      rw [fr3 sQ (by decide) (by decide) (by decide), hs2_Q]
    have hs3_inv : H3Inv s3 L := by
      rcases hinv with ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      refine ⟨h3T1, h3T2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fr3 sFlag (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h3
      · rw [fr3 sK (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h4
      · rw [fr3 sX (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h5
      · rw [fr3 sRij (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h6
      · rw [fr3 sCurX (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h7
      · rw [fr3 sV (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h8
      · rw [fr3 sCand (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h9
      · rw [fr3 sDig (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h10
      · rw [fr3 sRemN (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h11
      · rw [fr3 sLF (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h12
      · rw [fr3 sAcc (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h13
      · rw [fr3 sDst (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h14
      · rw [fr3 sT3 (by decide) (by decide) (by decide)]; simpa [s2, s1, applyStackOp, Fin.ext_iff] using h15
    have hm1L : (m0 + 1) + 1 ≤ L := by omega
    obtain ⟨s4, e4, h4RJ, h4inv, fr4, hinner⟩ :=
      cInnerLoop_exec (f := f) (cf := cf) hF_len hcf_mono hm1L hL1 q s3 h3RJ hs3_M hs3_inv
    have hs4_RI : s4.stk sRemI = ones c := by
      rw [fr4 sRemI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_RI]
    have hs4_M : s4.stk sM = ones (m0 + 1) := by
      rw [fr4 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_M]
    have hs4_Q : s4.stk sQ = ones q := by
      rw [fr4 sQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_Q]
    obtain ⟨s', eRec, h'RI, h'inv, frRec, hrec⟩ :=
      ih (m0 + 1) s4 (by omega) hs4_RI hs4_M hs4_Q (by rw [h4RJ]; simp) h4inv
    have hbody := e1.seq (e2.seq (e3.seq e4))
    have hfull := CmdExec.whileStep hne hbody eRec
    refine ⟨s', hfull.mono ?_, h'RI, h'inv, ?_, ?_⟩
    · rw [hs2_Q]
      simp only [stackOpCost, ones, List.length_replicate]
      set U := q * (cellBound cf L + 10) + 60 * L + 60
      have hmul : (c + 1) * U = U + c * U := by ring
      omega
    · intro idx iRI iM iRJ iK iR iCX iV iC iD iRN iFl iLF iAcc iDst iT1 iT2 iT3
      rw [frRec idx iRI iM iRJ iK iR iCX iV iC iD iRN iFl iLF iAcc iDst iT1 iT2 iT3,
          fr4 idx iRJ iK iR iCX iV iC iD iRN iFl iLF iAcc iDst iT1 iT2 iT3,
          fr3 idx iRJ iT1 iT2]
      simp [s2, s1, applyStackOp, Fin.ext_iff, iM, iRI]
    · intro rows kRest remN hlen hrows_len hFl hK hRN
      cases rows with
      | nil => simp at hlen
      | cons row rows' =>
        simp only [List.length_cons] at hlen
        have hlen' : rows'.length = c := by omega
        have hrow_q : row.length = q := hrows_len row (by simp)
        have hrows'_q : ∀ r ∈ rows', r.length = q := fun r hr => hrows_len r (by simp [hr])
        have hs3_Fl : s3.stk sFlag = [true] := by
          rw [fr3 sFlag (by decide) (by decide) (by decide)]; simp [s2, s1, applyStackOp, Fin.ext_iff, hFl]
        have hs3_K : s3.stk sK = pack row ++ ((rows'.map pack).flatten ++ kRest) := by
          rw [fr3 sK (by decide) (by decide) (by decide)]
          simp [s2, s1, applyStackOp, Fin.ext_iff, hK, List.append_assoc]
        have hs3_RN : s3.stk sRemN = ones remN := by
          rw [fr3 sRemN (by decide) (by decide) (by decide)]; simp [s2, s1, applyStackOp, Fin.ext_iff, hRN]
        have hs3_X : s3.stk sX = s.stk sX := by
          rw [fr3 sX (by decide) (by decide) (by decide)]; simp [s2, s1, applyStackOp, Fin.ext_iff]
        obtain ⟨hs4_Fl, hs4_K, hs4_em, hs4_RN⟩ :=
          hinner row ((rows'.map pack).flatten ++ kRest) remN hrow_q hs3_Fl hs3_K hs3_RN
        have hrow_len_eq : q * (m0 + 1) = (evalRow (f 0) (s.stk sX) (m0 + 1) row).length := by
          rw [evalRow_length (f 0) hF_len (s.stk sX) (m0 + 1) row, hrow_q]
        rw [hrow_len_eq] at hs4_RN
        obtain ⟨h'Fl, h'K, h'em, h'RN⟩ :=
          hrec rows' kRest (remN - (evalRow (f 0) (s.stk sX) (m0 + 1) row).length)
            hlen' hrows'_q hs4_Fl hs4_K hs4_RN
        have hs4_X : s4.stk sX = s.stk sX := by
          rw [fr4 sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_X]
        refine ⟨h'Fl, h'K, ?_, ?_⟩
        · rw [h'em, hs4_em, hs4_X, hs3_X, em3]
          simp [s2, s1, applyStackOp, Fin.ext_iff, evalRows, List.append_assoc]
        · rw [h'RN, hs4_X, Nat.sub_sub]
          simp [evalRows, List.length_append]

-- Pure arithmetic bound for cH3Body
lemma h3_body_bound {C0 D0 L n0 q0 cfVal : Nat}
    (hL1 : 1 ≤ L) (hn0 : n0 + 1 ≤ L) (hq0 : q0 ≤ n0)
    (hcf_bd : cfVal ≤ C0 * 12 ^ D0 * L ^ D0) :
    (20001000 * (n0 + 1) ^ 3 + 200) + 1 +
      ((3 * 0 + 40 * n0 + 15) + 1 +
      ((3 * 0 + 40 * q0 + 15) + 1 +
      ((3 * 0 + 1) + 1 +
      ((q0 * (q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + 60 * L + 60) + 1) + 1 +
      (10 * L + 10))))) ≤
    (C0 * 12 ^ D0 + 20006000) * L ^ (D0 + 4) := by
  set D := D0 + 4
  have h1D : 1 ≤ L ^ D := Nat.one_le_pow _ _ hL1
  have hLD : L ≤ L ^ D := by simpa using Nat.pow_le_pow_right hL1 (by omega : 1 ≤ D)
  have hL3D : L ^ 3 ≤ L ^ D := Nat.pow_le_pow_right hL1 (by omega : 3 ≤ D)
  have hcb_le : L * (cfVal + 1000 * L + 1000) + 500 * L + 500 ≤ (C0 * 12 ^ D0 + 3000) * L ^ (D0 + 2) := by
    have hA : L * cfVal ≤ C0 * 12 ^ D0 * L ^ (D0 + 2) := by
      have hpow : L ^ (D0 + 1) ≤ L ^ (D0 + 2) := Nat.pow_le_pow_right hL1 (by omega)
      calc L * cfVal ≤ L * (C0 * 12 ^ D0 * L ^ D0) := Nat.mul_le_mul_left _ hcf_bd
        _ = C0 * 12 ^ D0 * L ^ (D0 + 1) := by rw [pow_succ]; ring
        _ ≤ C0 * 12 ^ D0 * L ^ (D0 + 2) := Nat.mul_le_mul_left _ hpow
    have hB : L * (1000 * L + 1000) + 500 * L + 500 ≤ 3000 * L ^ (D0 + 2) := by
      have hL1p : 1 ≤ L ^ (D0 + 2) := Nat.one_le_pow _ _ hL1
      have hLp : L ≤ L ^ (D0 + 2) := by simpa using Nat.pow_le_pow_right hL1 (by omega : 1 ≤ D0 + 2)
      have hL2p : L ^ 2 ≤ L ^ (D0 + 2) := Nat.pow_le_pow_right hL1 (by omega : 2 ≤ D0 + 2)
      have hsq : L * (1000 * L + 1000) + 500 * L + 500 = 1000 * L ^ 2 + 1500 * L + 500 := by ring
      rw [hsq]; omega
    calc L * (cfVal + 1000 * L + 1000) + 500 * L + 500
        = L * cfVal + (L * (1000 * L + 1000) + 500 * L + 500) := by ring
      _ ≤ C0 * 12 ^ D0 * L ^ (D0 + 2) + 3000 * L ^ (D0 + 2) := Nat.add_le_add hA hB
      _ = (C0 * 12 ^ D0 + 3000) * L ^ (D0 + 2) := by ring
  have houter_le : q0 * (q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + 60 * L + 60) + 1 ≤
      (C0 * 12 ^ D0 + 3500) * L ^ D := by
    have hq_L : q0 ≤ L := by omega
    have h1p : 1 ≤ L ^ (D0 + 2) := Nat.one_le_pow _ _ hL1
    have h2p : L ≤ L ^ (D0 + 3) := by simpa using Nat.pow_le_pow_right hL1 (by omega : 1 ≤ D0 + 3)
    have h3p : 1 ≤ L ^ (D0 + 3) := Nat.one_le_pow _ _ hL1
    have h10 : 10 ≤ 10 * L ^ (D0 + 2) := Nat.le_mul_of_pos_right 10 h1p
    have hadd : L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10 ≤ (C0 * 12 ^ D0 + 3010) * L ^ (D0 + 2) := by
      calc L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10
          ≤ (C0 * 12 ^ D0 + 3000) * L ^ (D0 + 2) + 10 * L ^ (D0 + 2) := Nat.add_le_add hcb_le h10
        _ = (C0 * 12 ^ D0 + 3010) * L ^ (D0 + 2) := by ring
    have hmul1 : q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) ≤
        (C0 * 12 ^ D0 + 3010) * L ^ (D0 + 3) := by
      calc q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10)
          ≤ L * ((C0 * 12 ^ D0 + 3010) * L ^ (D0 + 2)) := Nat.mul_le_mul hq_L hadd
        _ = (C0 * 12 ^ D0 + 3010) * L ^ (D0 + 3) := by rw [pow_succ]; ring
    have hcb2 : q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + 60 * L + 60 ≤
        (C0 * 12 ^ D0 + 3200) * L ^ (D0 + 3) := by
      have h60 : 60 * L + 60 ≤ 190 * L ^ (D0 + 3) := by omega
      have hassoc : q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + 60 * L + 60 =
          q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + (60 * L + 60) := by ring
      rw [hassoc]
      calc q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + (60 * L + 60)
          ≤ (C0 * 12 ^ D0 + 3010) * L ^ (D0 + 3) + 190 * L ^ (D0 + 3) := Nat.add_le_add hmul1 h60
        _ = (C0 * 12 ^ D0 + 3200) * L ^ (D0 + 3) := by ring
    have hmul3 : q0 * (q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + 60 * L + 60) ≤
        (C0 * 12 ^ D0 + 3200) * L ^ D := by
      calc q0 * (q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + 60 * L + 60)
          ≤ L * ((C0 * 12 ^ D0 + 3200) * L ^ (D0 + 3)) := Nat.mul_le_mul hq_L hcb2
        _ = (C0 * 12 ^ D0 + 3200) * L ^ D := by have : D = (D0 + 3) + 1 := rfl; rw [this, pow_succ]; ring
    have h1_300 : 1 ≤ 300 * L ^ D := by omega
    calc q0 * (q0 * (L * (cfVal + 1000 * L + 1000) + 500 * L + 500 + 10) + 60 * L + 60) + 1
        ≤ (C0 * 12 ^ D0 + 3200) * L ^ D + 300 * L ^ D := Nat.add_le_add hmul3 h1_300
      _ = (C0 * 12 ^ D0 + 3500) * L ^ D := by ring
  have hsqrt_le : 20001000 * (n0 + 1) ^ 3 + 200 ≤ 20002000 * L ^ D := by
    have hnp : (n0 + 1) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hn0 3
    omega
  have hrest_le : 1 + ((3 * 0 + 40 * n0 + 15) + 1 + ((3 * 0 + 40 * q0 + 15) + 1 +
      ((3 * 0 + 1) + 1 + (1 + (10 * L + 10))))) ≤ 500 * L ^ D := by omega
  have htot : (C0 * 12 ^ D0 + 3500) * L ^ D + 20002000 * L ^ D + 500 * L ^ D =
      (C0 * 12 ^ D0 + 20006000) * L ^ D := by ring
  omega

-- Subroutine 5a: cH3Body execution
lemma cH3Body_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    {C0 D0 L n0 : Nat} {k0 x0 : Bits} (s4 : StackState 24)
    (hL1 : 1 ≤ L) (hn0 : n0 + 1 ≤ L) (hk0 : k0.length ≤ L) (hx0 : x0.length ≤ L)
    (hcf_bd : cf 0 (6 * L + 5) ≤ C0 * 12 ^ D0 * L ^ D0)
    (h4N : s4.stk sN = ones n0) (h4K : s4.stk sK = k0) (h4X : s4.stk sX = x0)
    (h4Fl : s4.stk sFlag = [true]) (h4T1 : s4.stk sT1 = []) (h4T2 : s4.stk sT2 = [])
    (h4LF : s4.stk sLF = [])
    (h4_empty : ∀ i : Fin 24, i ≠ sIn → i ≠ sN → i ≠ sK → i ≠ sX →
        i ≠ sFlag → i ≠ sT1 → i ≠ sT2 → i ≠ sLF → s4.stk i = []) :
    ∃ s10, CmdExec f cf cH3Body s4 s10 ((C0 * 12 ^ D0 + 20006000) * L ^ (D0 + 4)) ∧
      (∀ (R : Fin (n0.sqrt.sqrt.sqrt * n0.sqrt.sqrt.sqrt) →
          Fin (n0.sqrt.sqrt.sqrt * n0.sqrt.sqrt.sqrt) → Bits),
        k0 = (List.ofFn fun i => pack (List.ofFn (R i))).flatten →
        let out := (List.ofFn fun i : Fin (n0.sqrt.sqrt.sqrt * n0.sqrt.sqrt.sqrt) =>
          let m := i.val + 1
          (List.ofFn fun j : Fin (n0.sqrt.sqrt.sqrt * n0.sqrt.sqrt.sqrt) =>
            x0.foldl (fun z b => f 0 (pack [ones m, R i j, z ++ [b]])) (ones m)).flatten).flatten
        s10.emitted = s4.emitted ++ out ++ ones (n0 - out.length)) := by
  -- Step 5a: cComputeSqrt3Q
  obtain ⟨s5, e5, em5, h5T, h5Q, h5B, h5LF, h5A, h5D, h5T3, h5T1, h5T2, fr5⟩ :=
    cComputeSqrt3Q_exec (f := f) (cf := cf) s4 h4N
      (h4_empty sT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h4_empty sQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h4_empty sBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      h4LF
      (h4_empty sAcc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h4_empty sDst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h4_empty sT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      h4T1 h4T2
  set t0 := n0.sqrt.sqrt.sqrt
  set q0 := t0 * t0
  have hq0_le : q0 ≤ n0 := sqrt3_sq_le n0
  -- Step 5b: cCopyTo sN sRemN
  have h5N : s5.stk sN = ones n0 := by
    rw [fr5 sN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4N]
  have h5RN : s5.stk sRemN = [] := by
    rw [fr5 sRemN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h4_empty sRemN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s6, e6, em6, h6RN, h6T1, h6T2, fr6⟩ :=
    h3CopyTo (f := f) (cf := cf) sN sRemN sT1 sT2 s5 h5T1 h5T2
  rw [h5N] at h6RN
  -- Step 5c: cCopyTo sQ sRemI
  have h6Q : s6.stk sQ = ones q0 := by rw [fr6 sQ (by decide) (by decide) (by decide), h5Q]
  have h6RI : s6.stk sRemI = [] := by
    rw [fr6 sRemI (by decide) (by decide) (by decide),
        fr5 sRemI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h4_empty sRemI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s7, e7, em7, h7RI, h7T1, h7T2, fr7⟩ :=
    h3CopyTo (f := f) (cf := cf) sQ sRemI sT1 sT2 s6 h6T1 h6T2
  rw [h6Q] at h7RI
  -- Step 5d: cClear sM
  have h7M : s7.stk sM = [] := by
    rw [fr7 sM (by decide) (by decide) (by decide), fr6 sM (by decide) (by decide) (by decide),
        fr5 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h4_empty sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s8, e8, em8, h8M, fr8⟩ := cClear_exec (f := f) (cf := cf) sM s7
  have h8RI : s8.stk sRemI = ones q0 := by rw [fr8 sRemI (by decide), h7RI]
  have h8Q : s8.stk sQ = ones q0 := by
    rw [fr8 sQ (by decide), fr7 sQ (by decide) (by decide) (by decide), h6Q]
  have h8RJ : s8.stk sRemJ = [] := by
    rw [fr8 sRemJ (by decide), fr7 sRemJ (by decide) (by decide) (by decide),
        fr6 sRemJ (by decide) (by decide) (by decide),
        fr5 sRemJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h4_empty sRemJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8T1 : s8.stk sT1 = [] := by rw [fr8 sT1 (by decide), h7T1]
  have h8T2 : s8.stk sT2 = [] := by rw [fr8 sT2 (by decide), h7T2]
  have h8Fl : s8.stk sFlag = [true] := by
    rw [fr8 sFlag (by decide), fr7 sFlag (by decide) (by decide) (by decide),
        fr6 sFlag (by decide) (by decide) (by decide),
        fr5 sFlag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4Fl]
  have h8K : s8.stk sK = k0 := by
    rw [fr8 sK (by decide), fr7 sK (by decide) (by decide) (by decide),
        fr6 sK (by decide) (by decide) (by decide),
        fr5 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4K]
  have h8X : s8.stk sX = x0 := by
    rw [fr8 sX (by decide), fr7 sX (by decide) (by decide) (by decide),
        fr6 sX (by decide) (by decide) (by decide),
        fr5 sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4X]
  have h8RN : s8.stk sRemN = ones n0 := by
    rw [fr8 sRemN (by decide), fr7 sRemN (by decide) (by decide) (by decide), h6RN]
  have h8_empty : ∀ i : Fin 24, i = sRij ∨ i = sCurX ∨ i = sV ∨ i = sCand ∨ i = sDig ∨
      i = sLF ∨ i = sAcc ∨ i = sDst ∨ i = sT3 → s8.stk i = [] := by
    intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fr8 sRij (by decide), fr7 sRij (by decide) (by decide) (by decide),
          fr6 sRij (by decide) (by decide) (by decide),
          fr5 sRij (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h4_empty sRij (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [fr8 sCurX (by decide), fr7 sCurX (by decide) (by decide) (by decide),
          fr6 sCurX (by decide) (by decide) (by decide),
          fr5 sCurX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h4_empty sCurX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [fr8 sV (by decide), fr7 sV (by decide) (by decide) (by decide),
          fr6 sV (by decide) (by decide) (by decide),
          fr5 sV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h4_empty sV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [fr8 sCand (by decide), fr7 sCand (by decide) (by decide) (by decide),
          fr6 sCand (by decide) (by decide) (by decide),
          fr5 sCand (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h4_empty sCand (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [fr8 sDig (by decide), fr7 sDig (by decide) (by decide) (by decide),
          fr6 sDig (by decide) (by decide) (by decide),
          fr5 sDig (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h4_empty sDig (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [fr8 sLF (by decide), fr7 sLF (by decide) (by decide) (by decide),
          fr6 sLF (by decide) (by decide) (by decide), h5LF]
    · rw [fr8 sAcc (by decide), fr7 sAcc (by decide) (by decide) (by decide),
          fr6 sAcc (by decide) (by decide) (by decide), h5A]
    · rw [fr8 sDst (by decide), fr7 sDst (by decide) (by decide) (by decide),
          fr6 sDst (by decide) (by decide) (by decide), h5D]
    · rw [fr8 sT3 (by decide), fr7 sT3 (by decide) (by decide) (by decide),
          fr6 sT3 (by decide) (by decide) (by decide), h5T3]
  have h8_inv : H3Inv s8 L := by
    refine ⟨h8T1, h8T2, Or.inl h8Fl,
      by rw [h8K]; exact hk0, by rw [h8X]; exact hx0,
      by rw [h8_empty sRij (by simp)]; simp,
      by rw [h8_empty sCurX (by simp)]; simp,
      by rw [h8_empty sV (by simp)]; simp,
      by rw [h8_empty sCand (by simp)]; simp,
      by rw [h8_empty sDig (by simp)]; simp,
      by rw [h8RN]; simp [ones]; omega,
      by rw [h8_empty sLF (by simp)]; simp,
      by rw [h8_empty sAcc (by simp)]; simp,
      by rw [h8_empty sDst (by simp)]; simp,
      by rw [h8_empty sT3 (by simp)]; simp⟩
  -- Step 5e: cOuterLoop
  obtain ⟨s9, e9, _, h9inv, _, houter⟩ :=
    cOuterLoop_exec (f := f) (cf := cf) hF_len hcf_mono (by omega : q0 ≤ L) hL1
      q0 0 s8 (by omega) h8RI h8M h8Q (by rw [h8RJ]; simp) h8_inv
  -- Step 5f: cIfFlag sFlag (cEmitStack sRemN)
  have hs9_RN_le : (s9.stk sRemN).length ≤ L := h9inv.2.2.2.2.2.2.2.2.2.2.1
  have hstep10 : ∃ s10, CmdExec f cf (cIfFlag sFlag (cEmitStack sRemN)) s9 s10 (10 * L + 10) ∧
      (s9.stk sFlag = [true] → s10.emitted = s9.emitted ++ s9.stk sRemN) := by
    rcases h9inv.2.2.1 with h9FlT | h9FlE
    · obtain ⟨s10, e10, em10, _, _⟩ := cEmitStack_exec (f := f) (cf := cf) sRemN s9
      exact ⟨s10, (cIfFlag_true h9FlT e10).mono (by omega), fun _ => em10⟩
    · exact ⟨s9, (cIfFlag_empty h9FlE).mono (by omega), fun h => by rw [h9FlE] at h; cases h⟩
  obtain ⟨s10, e10, h10_em⟩ := hstep10
  refine ⟨s10, (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10))))).mono ?_, ?_⟩
  · rw [h5RN, h5N, h6RI, h6Q, h7M]
    simp only [ones, List.length_replicate, List.length_nil, cellBound]
    exact h3_body_bound hL1 hn0 hq0_le hcf_bd
  · intro R hk0_eq
    set rows : List (List Bits) := List.ofFn fun i : Fin q0 => List.ofFn (R i)
    have hrows_len : rows.length = q0 := List.length_ofFn
    have hrows_each : ∀ row ∈ rows, row.length = q0 := by
      intro row hrow
      rw [List.mem_ofFn] at hrow
      obtain ⟨i, rfl⟩ := hrow
      exact List.length_ofFn
    have hrows_k : s8.stk sK = (rows.map pack).flatten ++ [] := by
      rw [h8K, hk0_eq, List.append_nil]
      simp only [rows, List.map_ofFn]
      rfl
    obtain ⟨h9Fl, _, h9em, h9RN⟩ := houter rows [] n0 hrows_len hrows_each h8Fl hrows_k h8RN
    have h8em : s8.emitted = s4.emitted := by rw [em8, em7, em6, em5]
    have h10em := h10_em h9Fl
    rw [h10em, h9em, h9RN, h8em, h8X]
    have heval_eq : evalRows (f 0) x0 1 rows =
        (List.ofFn fun i : Fin q0 =>
          let m := i.val + 1
          (List.ofFn fun j : Fin q0 =>
            x0.foldl (fun z b => f 0 (pack [ones m, R i j, z ++ [b]])) (ones m)).flatten).flatten := by
      dsimp only [rows]
      rw [evalRows_ofFn (f 0) x0 q0 1 (fun i => List.ofFn (R i))]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp only [evalRow, List.map_ofFn, foldCell, Nat.add_comm 1 i.val]
      rfl
    rw [heval_eq]

-- Subroutine 5b: Full H3 program execution theorem
set_option maxHeartbeats 800000 in
theorem cH3Prog_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    (hcf_poly : ∃ C0 D0, ∀ o n, cf o n ≤ budget C0 D0 n) :
    ∃ C D : Nat, ∀ bs : Bits,
      ∃ s', CmdExec f cf cH3Prog (initStackState 24 (by omega) bs) s' (budget C D bs.length) ∧
        (∀ (n : Nat) (R : Fin (n.sqrt.sqrt.sqrt * n.sqrt.sqrt.sqrt) →
            Fin (n.sqrt.sqrt.sqrt * n.sqrt.sqrt.sqrt) → Bits) (x : Bits),
          let k := (List.ofFn fun i => pack (List.ofFn (R i))).flatten
          bs = pack [ones n, k, x] →
          let out := (List.ofFn fun i : Fin (n.sqrt.sqrt.sqrt * n.sqrt.sqrt.sqrt) =>
            let m := i.val + 1
            (List.ofFn fun j : Fin (n.sqrt.sqrt.sqrt * n.sqrt.sqrt.sqrt) =>
              x.foldl (fun z b => f 0 (pack [ones m, R i j, z ++ [b]])) (ones m)).flatten).flatten
          s'.emitted = out ++ ones (n - out.length)) := by
  obtain ⟨C0, D0, hC0⟩ := hcf_poly
  let C := C0 * 12 ^ D0 + 20010000
  let D := D0 + 4
  refine ⟨C, D, fun bs => ?_⟩
  set s0 := initStackState 24 (by omega) bs
  set L := bs.length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  -- Step 1: unpack sN
  obtain ⟨s1, e1, em1, h1T1, h1T2, h1LF, h1u, fr1⟩ :=
    h3UnpackOne (f := f) (cf := cf) sIn sN sFlag sT1 sT2 sLF s0
  have h0In : s0.stk sIn = bs := rfl
  have h0_other : ∀ i : Fin 24, i ≠ sIn → s0.stk i = [] := by
    intro i hi
    simp only [s0, initStackState]
    have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hval]
  have hcf_bd : cf 0 (6 * L + 5) ≤ C0 * 12 ^ D0 * L ^ D0 := by
    have h1 := hC0 0 (6 * L + 5)
    unfold budget at h1
    have h2 : 6 * L + 5 + 1 ≤ 12 * L := by omega
    calc cf 0 (6 * L + 5) ≤ C0 * (6 * L + 5 + 1) ^ D0 := h1
      _ ≤ C0 * (12 * L) ^ D0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 D0)
      _ = C0 * 12 ^ D0 * L ^ D0 := by rw [mul_pow]; ring
  have hL_le_D : L ≤ L ^ D := by
    simpa using Nat.pow_le_pow_right hL1 (by omega : 1 ≤ D)
  have h1_le_D : 1 ≤ L ^ D := Nat.one_le_pow _ _ hL1
  have hC_ge : 20010000 * L ^ D ≤ (C0 * 12 ^ D0 + 20010000) * L ^ D :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hskip_from1 : ∀ (st : StackState 24), st.stk sFlag = [] →
      CmdExec f cf (cSeqs [
        cIfFlag sFlag (cCheckAllOnes sN sFlag sT1),
        cIfFlag sFlag (cUnpackOne sIn sK sFlag sT1 sT2 sLF),
        cIfFlag sFlag (cUnpackOne sIn sX sFlag sT1 sT2 sLF),
        cIfFlag sFlag cH3Body
      ]) st st 20 := fun st hfl =>
    ((cIfFlag_empty hfl).seq ((cIfFlag_empty hfl).seq
      ((cIfFlag_empty hfl).seq (cIfFlag_empty hfl)))).mono (by omega)
  cases hu1 : unpackOneSpec bs with
  | none =>
    rw [h0In, hu1] at h1u
    have eRest := hskip_from1 s1 h1u.1
    refine ⟨s1, (e1.seq eRest).mono ?_, ?_⟩
    · simp only [budget, C, h0In, h0_other sN (by decide), h0_other sFlag (by decide),
        h0_other sT1 (by decide), h0_other sT2 (by decide), h0_other sLF (by decide), List.length_nil]
      have hL_eq : bs.length + 1 = L := rfl
      rw [hL_eq]; omega
    · intro n R x; dsimp only; intro hwf
      rw [hwf] at hu1
      have hgood := unpackOneSpec_pack_append (ones n) [(List.ofFn fun i => pack (List.ofFn (R i))).flatten, x]
      rw [hgood] at hu1; cases hu1
  | some p1 =>
    rcases p1 with ⟨uN, rem1⟩
    rw [h0In, hu1] at h1u
    rcases h1u with ⟨h1Fl, h1N, h1In⟩
    have hu1_len := unpackOneSpec_some_length hu1
    -- Step 2: check all ones on sN
    obtain ⟨s2, e2a, em2, h2Fl, h2T1, fr2⟩ :=
      h3CheckAllOnes (f := f) (cf := cf) sN sFlag sT1 s1
    have e2 := cIfFlag_true h1Fl e2a
    by_cases hall : uN = ones uN.length
    · rw [h1N, if_pos hall] at h2Fl
      set n0 := uN.length
      have hn0_le : n0 ≤ bs.length := by omega
      have h2N : s2.stk sN = ones n0 := by rw [fr2 sN (by decide) (by decide), h1N, hall]
      have h2In : s2.stk sIn = rem1 := by rw [fr2 sIn (by decide) (by decide), h1In]
      have h2T2 : s2.stk sT2 = [] := by rw [fr2 sT2 (by decide) (by decide), h1T2]
      have h2LF : s2.stk sLF = [] := by rw [fr2 sLF (by decide) (by decide), h1LF]
      -- Step 3: unpack sK
      obtain ⟨s3, e3a, em3, h3T1, h3T2, h3LF, h3u, fr3⟩ :=
        h3UnpackOne (f := f) (cf := cf) sIn sK sFlag sT1 sT2 sLF s2
      have e3 := cIfFlag_true h2Fl e3a
      have hs2_K : s2.stk sK = [] := by
        rw [fr2 sK (by decide) (by decide),
            fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h0_other sK (by decide)
      cases hu2 : unpackOneSpec rem1 with
      | none =>
        rw [h2In, hu2] at h3u
        have eRest : CmdExec f cf (cSeqs [
            cIfFlag sFlag (cUnpackOne sIn sX sFlag sT1 sT2 sLF),
            cIfFlag sFlag cH3Body
          ]) s3 s3 5 := (cIfFlag_empty h3u.1).seq (cIfFlag_empty h3u.1)
        refine ⟨s3, (e1.seq (e2.seq (e3.seq eRest))).mono ?_, ?_⟩
        · simp only [budget, C, h0In, h0_other sN (by decide), h0_other sFlag (by decide),
            h0_other sT1 (by decide), h0_other sT2 (by decide), h0_other sLF (by decide),
            h1N, h1Fl, h1T1, h2In, hs2_K, h2Fl, h2T1, h2T2, h2LF, List.length_nil, List.length_cons]
          have hL_eq : bs.length + 1 = L := rfl
          rw [hL_eq]; omega
        · intro n R x; dsimp only; intro hwf
          rw [hwf] at hu1
          have hgood1 := unpackOneSpec_pack_append (ones n) [(List.ofFn fun i => pack (List.ofFn (R i))).flatten, x]
          rw [hgood1] at hu1
          injection hu1 with hp1; injection hp1 with _ hrem1
          rw [← hrem1] at hu2
          have hgood2 := unpackOneSpec_pack_append ((List.ofFn fun i => pack (List.ofFn (R i))).flatten) [x]
          rw [hgood2] at hu2; cases hu2
      | some p2 =>
        rcases p2 with ⟨k0, rem2⟩
        rw [h2In, hu2] at h3u
        rcases h3u with ⟨h3Fl, h3K, h3In⟩
        have hu2_len := unpackOneSpec_some_length hu2
        -- Step 4: unpack sX
        obtain ⟨s4, e4a, em4, h4T1, h4T2, h4LF, h4u, fr4⟩ :=
          h3UnpackOne (f := f) (cf := cf) sIn sX sFlag sT1 sT2 sLF s3
        have e4 := cIfFlag_true h3Fl e4a
        have hs3_X : s3.stk sX = [] := by
          rw [fr3 sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr2 sX (by decide) (by decide),
              fr1 sX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact h0_other sX (by decide)
        cases hu3 : unpackOneSpec rem2 with
        | none =>
          rw [h3In, hu3] at h4u
          have eRest := cIfFlag_empty (f := f) (cf := cf) (body := cH3Body) h4u.1
          refine ⟨s4, (e1.seq (e2.seq (e3.seq (e4.seq eRest)))).mono ?_, ?_⟩
          · simp only [budget, C, h0In, h0_other sN (by decide), h0_other sFlag (by decide),
              h0_other sT1 (by decide), h0_other sT2 (by decide), h0_other sLF (by decide),
              h1N, h1Fl, h1T1, h2In, hs2_K, h2Fl, h2T1, h2T2, h2LF,
              h3In, hs3_X, h3Fl, h3T1, h3T2, h3LF, List.length_nil, List.length_cons]
            have hL_eq : bs.length + 1 = L := rfl
            rw [hL_eq]; omega
          · intro n R x; dsimp only; intro hwf
            rw [hwf] at hu1
            have hgood1 := unpackOneSpec_pack_append (ones n) [(List.ofFn fun i => pack (List.ofFn (R i))).flatten, x]
            rw [hgood1] at hu1
            injection hu1 with hp1; injection hp1 with _ hrem1
            rw [← hrem1] at hu2
            have hgood2 := unpackOneSpec_pack_append ((List.ofFn fun i => pack (List.ofFn (R i))).flatten) [x]
            rw [hgood2] at hu2
            injection hu2 with hp2; injection hp2 with _ hrem2
            rw [← hrem2] at hu3
            have hgood3 := unpackOneSpec_pack_append x []
            rw [hgood3] at hu3; cases hu3
        | some p3 =>
          rcases p3 with ⟨x0, rem3⟩
          rw [h3In, hu3] at h4u
          rcases h4u with ⟨h4Fl, h4X, h4In⟩
          have hu3_len := unpackOneSpec_some_length hu3
          have h4_untouched : ∀ i : Fin 24, i ≠ sIn → i ≠ sN → i ≠ sK → i ≠ sX →
              i ≠ sFlag → i ≠ sT1 → i ≠ sT2 → i ≠ sLF → s4.stk i = [] := by
            intro i iIn iN iK iX iFl iT1 iT2 iLF
            rw [fr4 i iIn iX iFl iT1 iT2 iLF, fr3 i iIn iK iFl iT1 iT2 iLF,
                fr2 i iFl iT1, fr1 i iIn iN iFl iT1 iT2 iLF]
            exact h0_other i iIn
          have h4N : s4.stk sN = ones n0 := by
            rw [fr4 sN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr3 sN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2N]
          have h4K : s4.stk sK = k0 := by
            rw [fr4 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3K]
          obtain ⟨s10, eBody, hBody⟩ :=
            cH3Body_exec (f := f) (cf := cf) hF_len hcf_mono s4 hL1 (by omega) (by omega) (by omega)
              hcf_bd h4N h4K h4X h4Fl h4T1 h4T2 h4LF h4_untouched
          have eAll := e1.seq (e2.seq (e3.seq (e4.seq (cIfFlag_true h4Fl eBody))))
          refine ⟨s10, eAll.mono ?_, ?_⟩
          · simp only [budget, C, h0In, h0_other sN (by decide), h0_other sFlag (by decide),
              h0_other sT1 (by decide), h0_other sT2 (by decide), h0_other sLF (by decide),
              h1N, h1Fl, h1T1, h2In, hs2_K, h2Fl, h2T1, h2T2, h2LF,
              h3In, hs3_X, h3Fl, h3T1, h3T2, h3LF, List.length_nil, List.length_cons]
            have hL_eq : bs.length + 1 = L := rfl
            have hD_eq : D = D0 + 4 := rfl
            rw [hL_eq, hD_eq]
            dsimp only [D] at hL_le_D h1_le_D
            have htot : (C0 * 12 ^ D0 + 20006000) * L ^ (D0 + 4) + 4000 * L ^ (D0 + 4) =
                (C0 * 12 ^ D0 + 20010000) * L ^ (D0 + 4) := by ring
            omega
          · intro n R x; dsimp only; intro hwf
            rw [hwf] at hu1
            have hgood1 := unpackOneSpec_pack_append (ones n) [(List.ofFn fun i => pack (List.ofFn (R i))).flatten, x]
            rw [hgood1] at hu1
            injection hu1 with hp1; injection hp1 with huN_eq hrem1_eq
            rw [← hrem1_eq] at hu2
            have hgood2 := unpackOneSpec_pack_append ((List.ofFn fun i => pack (List.ofFn (R i))).flatten) [x]
            rw [hgood2] at hu2
            injection hu2 with hp2; injection hp2 with hk0_eq hrem2_eq
            rw [← hrem2_eq] at hu3
            have hgood3 := unpackOneSpec_pack_append x []
            rw [hgood3] at hu3
            injection hu3 with hp3; injection hp3 with hx0_eq _
            have hn_eq : n0 = n := by simp [n0, ← huN_eq, ones]
            subst hn_eq
            subst hx0_eq
            have h4em : s4.emitted = [] := by rw [em4, em3, em2, em1]; rfl
            have hres := hBody R hk0_eq.symm
            simpa [h4em] using hres
    · -- uN is not all ones
      rw [h1N, if_neg hall] at h2Fl
      have eRest : CmdExec f cf (cSeqs [
          cIfFlag sFlag (cUnpackOne sIn sK sFlag sT1 sT2 sLF),
          cIfFlag sFlag (cUnpackOne sIn sX sFlag sT1 sT2 sLF),
          cIfFlag sFlag cH3Body
        ]) s2 s2 8 := (cIfFlag_empty h2Fl).seq ((cIfFlag_empty h2Fl).seq (cIfFlag_empty h2Fl))
      refine ⟨s2, (e1.seq (e2.seq eRest)).mono ?_, ?_⟩
      · simp only [budget, C, h0In, h0_other sN (by decide), h0_other sFlag (by decide),
          h0_other sT1 (by decide), h0_other sT2 (by decide), h0_other sLF (by decide),
          h1N, h1Fl, h1T1, List.length_nil, List.length_cons]
        have hL_eq : bs.length + 1 = L := rfl
        rw [hL_eq]; omega
      · intro n R x; dsimp only; intro hwf
        rw [hwf] at hu1
        have hgood1 := unpackOneSpec_pack_append (ones n) [(List.ofFn fun i => pack (List.ofFn (R i))).flatten, x]
        rw [hgood1] at hu1
        injection hu1 with hp1; injection hp1 with huN_eq _
        exfalso; apply hall; rw [← huN_eq]; simp [ones]

-- ============================================================
-- Final H3 Assembly Lemmas
-- ============================================================

lemma callCost_mono (oracles : Fin 2 → Machine) (co do_ : Fin 2 → Nat)
    (o : Fin 2) {a b : Nat} (h : a ≤ b) :
    callCost oracles co do_ o a ≤ callCost oracles co do_ o b := by
  unfold callCost
  have h1 : budget (co o) (do_ o) a ≤ budget (co o) (do_ o) b := budget_mono h
  have h2 : ((oracles o).t + 1) * (3 * (a + budget (co o) (do_ o) a) + 5) ≤
      ((oracles o).t + 1) * (3 * (b + budget (co o) (do_ o) b) + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma callCost_poly (oracles : Fin 2 → Machine) (co do_ : Fin 2 → Nat) :
    ∃ C0 D0 : Nat, ∀ o n, callCost oracles co do_ o n ≤ budget C0 D0 n := by
  let T := max (oracles 0).t (oracles 1).t + 1
  let C0 := (3 * T + 2) * (co 0 + co 1) + 8 * T + 7
  let D0 := max 1 (max (do_ 0) (do_ 1))
  refine ⟨C0, D0, fun o n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ D0 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hn : n + 1 ≤ (n + 1) ^ D0 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left 1 (max (do_ 0) (do_ 1)))
  have hoT : (oracles o).t + 1 ≤ T := by
    fin_cases o
    · exact Nat.add_le_add_right (le_max_left _ _) 1
    · exact Nat.add_le_add_right (le_max_right _ _) 1
  have hdo : do_ o ≤ D0 := by
    fin_cases o
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hco : co o ≤ co 0 + co 1 := by
    fin_cases o <;> simp
  have hbud : budget (co o) (do_ o) n ≤ (co 0 + co 1) * (n + 1) ^ D0 := by
    calc budget (co o) (do_ o) n = co o * (n + 1) ^ do_ o := rfl
      _ ≤ (co 0 + co 1) * (n + 1) ^ D0 :=
        Nat.mul_le_mul hco (Nat.pow_le_pow_right (Nat.succ_pos n) hdo)
  have hmulT : ((oracles o).t + 1) * (3 * (n + budget (co o) (do_ o) n) + 5) ≤
      T * (3 * (n + budget (co o) (do_ o) n) + 5) :=
    Nat.mul_le_mul_right _ hoT
  have h3T : (3 * T + 2) * budget (co o) (do_ o) n ≤ (3 * T + 2) * (co 0 + co 1) * (n + 1) ^ D0 := by
    calc (3 * T + 2) * budget (co o) (do_ o) n
        ≤ (3 * T + 2) * ((co 0 + co 1) * (n + 1) ^ D0) := Nat.mul_le_mul_left _ hbud
      _ = (3 * T + 2) * (co 0 + co 1) * (n + 1) ^ D0 := by ring
  have hlin : (3 * T + 2) * n + (5 * T + 5) ≤ (8 * T + 7) * (n + 1) ^ D0 := by
    have ha : (3 * T + 2) * n ≤ (3 * T + 2) * (n + 1) ^ D0 := Nat.mul_le_mul_left _ (by omega)
    have hb : 5 * T + 5 ≤ (5 * T + 5) * (n + 1) ^ D0 := Nat.le_mul_of_pos_right _ (by omega)
    calc (3 * T + 2) * n + (5 * T + 5)
        ≤ (3 * T + 2) * (n + 1) ^ D0 + (5 * T + 5) * (n + 1) ^ D0 := Nat.add_le_add ha hb
      _ = (8 * T + 7) * (n + 1) ^ D0 := by ring
  calc callCost oracles co do_ o n
      = 1 + (2 * n + 3) + (2 * budget (co o) (do_ o) n + 1) +
        ((oracles o).t + 1) * (3 * (n + budget (co o) (do_ o) n) + 5) := rfl
    _ ≤ 1 + (2 * n + 3) + (2 * budget (co o) (do_ o) n + 1) +
        T * (3 * (n + budget (co o) (do_ o) n) + 5) := by omega
    _ = (3 * T + 2) * budget (co o) (do_ o) n + ((3 * T + 2) * n + (5 * T + 5)) := by ring
    _ ≤ (3 * T + 2) * (co 0 + co 1) * (n + 1) ^ D0 + (8 * T + 7) * (n + 1) ^ D0 :=
        Nat.add_le_add h3T hlin
    _ = budget C0 D0 n := by simp only [budget, C0]; ring

end H3Specs

end OMA.P_tcs500_6547_collision_resistant_hashing_from_one_way_R1_H3

open OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way
  OMA.P_tcs500_6547_collision_resistant_hashing_from_one_way_R1_H3 in
theorem OMA.solution : OMA.R_tcs500_6547_collision_resistant_hashing_from_one_way_R1.H3 := by
  intro F hF_feas hF_len
  obtain ⟨mF, cF, dF, hmF⟩ := hF_feas
  let oracles : Fin 2 → Machine := fun _ => mF
  let f : Fin 2 → Bits → Bits := fun _ => F
  let co : Fin 2 → Nat := fun _ => cF
  let do_ : Fin 2 → Nat := fun _ => dF
  let cf := callCost oracles co do_
  have horacles : ∀ o x,
      runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x) :=
    fun _ x => hmF x
  have hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b :=
    fun o _ _ hab => callCost_mono oracles co do_ o hab
  have hcf_poly : ∃ C0 D0, ∀ o n, cf o n ≤ budget C0 D0 n :=
    callCost_poly oracles co do_
  obtain ⟨C, D, hExec⟩ := cH3Prog_exec (f := f) (cf := cf) hF_len hcf_mono hcf_poly
  let Dfn : Bits → Bits := fun bs => (Classical.choose (hExec bs)).emitted
  have hD_feas : feasible Dfn := by
    refine Cmd.feasible_of_runs (by omega : 2 ≤ 24) cH3Prog
      oracles f co do_ horacles Dfn C D fun bs => ?_
    have hsp := Classical.choose_spec (hExec bs)
    obtain ⟨k, hk, hruns⟩ := hsp.1
    exact ⟨k, hk, Classical.choose (hExec bs), hruns, rfl⟩
  refine ⟨Dfn, hD_feas, fun n => ?_⟩
  dsimp only
  intro R x _
  exact (Classical.choose_spec (hExec (pack [ones n, (List.ofFn fun i => pack (List.ofFn (R i))).flatten, x]))).2 n R x rfl
