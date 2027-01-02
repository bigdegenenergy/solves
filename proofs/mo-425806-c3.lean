import OMAStatements.S_mo_425806_c3

/-!
Proof of the complexity classification for counting Latin squares (unary encoding):
1. `countLatinUnary` belongs to sharp-P, witnessed by a deterministic polynomial-time multi-tape
   verifier `latinTM` checking one-hot `n^3`-bit encodings of Latin squares.
2. Any function polynomial-time Turing-reducible to `countLatinUnary` lies in `FP/poly`, via a
   multi-tape simulator `simTM` supplied with polynomial-size advice tabulating
   `latinSquareCount 0, ..., latinSquareCount (p |x|)`.
3. Consequently, sharp-P-hardness of `countLatinUnary` implies sharp-P subset `FP/poly` and
   `NP` subset `P/poly`, so assuming `NP` is not contained in `P/poly`, `countLatinUnary` is not
   sharp-P-complete.
-/

namespace OMA.P_mo_425806_c3

open OMA.S_mo_425806_c3

-- Section 1: Basic TM and Nat.bits lemmas

lemma runFor_mono (M : TM) (x : BitString) :
    ∀ {t₁ t₂ : ℕ} (_h : t₁ ≤ t₂) (z : Config M) {r},
      runFor M x t₁ z = some r → runFor M x t₂ z = some r
  | 0, _, _, _, _, hr => by simp [runFor] at hr
  | t₁ + 1, t₂, h, z, r, hr => by
    obtain ⟨t₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₂ ≠ 0)
    simp only [runFor] at hr ⊢
    cases htab : M.table z.state (readInput x z.inputPos) (fun j => z.cells j (z.heads j)) with
    | finish ans => simpa [htab] using hr
    | proceed q dir write shift emit =>
      simp only [htab] at hr ⊢
      exact runFor_mono M x (by omega) _ hr

def stepCfg (M : TM) (x : BitString) (z : Config M) : Option (Config M) :=
  match M.table z.state (readInput x z.inputPos) (fun j => z.cells j (z.heads j)) with
  | .finish _ => none
  | .proceed q dir write shift emit =>
    let out := match emit with | none => z.outRev | some b => b :: z.outRev
    some ⟨q, moved z.inputPos dir, fun j => moved (z.heads j) (shift j),
      fun j i => if i = z.heads j then write j else z.cells j i, out⟩

lemma mk_step_eq {M : TM} {z₁ z₂ : Config M}
    (h1 : z₁.state = z₂.state) (h2 : z₁.inputPos = z₂.inputPos)
    (h3 : z₁.heads = z₂.heads) (h4 : z₁.cells = z₂.cells) (h5 : z₁.outRev = z₂.outRev) :
    some z₁ = some z₂ := by
  cases z₁; cases z₂; simp_all

lemma runFor_step_proceed (M : TM) (x : BitString) (t : ℕ) (z z' : Config M)
    (h : stepCfg M x z = some z') :
    runFor M x (t + 1) z = runFor M x t z' := by
  unfold stepCfg at h
  simp only [runFor]
  cases htab : M.table z.state (readInput x z.inputPos) (fun j => z.cells j (z.heads j)) with
  | finish ans => simp [htab] at h
  | proceed q dir write shift emit =>
    simp only [htab, Option.some.injEq] at h
    subst h
    rfl

def Reaches (M : TM) (x : BitString) : ℕ → Config M → Config M → Prop
  | 0, z₁, z₂ => z₁ = z₂
  | k + 1, z₁, z₂ => ∃ z', stepCfg M x z₁ = some z' ∧ Reaches M x k z' z₂

lemma Reaches.refl (M : TM) (x : BitString) (z : Config M) : Reaches M x 0 z z := rfl

lemma Reaches.step {M : TM} {x : BitString} {z₁ z₂ : Config M}
    (h : stepCfg M x z₁ = some z₂) : Reaches M x 1 z₁ z₂ :=
  ⟨z₂, h, rfl⟩

lemma Reaches.trans {M : TM} {x : BitString} :
    ∀ {k₁ k₂ : ℕ} {z₁ z₂ z₃ : Config M},
      Reaches M x k₁ z₁ z₂ → Reaches M x k₂ z₂ z₃ → Reaches M x (k₁ + k₂) z₁ z₃
  | 0, _, _, _, _, rfl, h₂ => by simpa using h₂
  | k₁ + 1, k₂, z₁, z₂, z₃, ⟨z', hs, hr⟩, h₂ => by
    rw [Nat.succ_add]
    exact ⟨z', hs, hr.trans h₂⟩

lemma Reaches.runFor_eq {M : TM} {x : BitString} :
    ∀ {k t : ℕ} {z₁ z₂ : Config M},
      Reaches M x k z₁ z₂ → runFor M x (k + t) z₁ = runFor M x t z₂
  | 0, _, _, _, rfl => by simp
  | k + 1, t, z₁, z₂, ⟨z', hs, hr⟩ => by
    rw [Nat.succ_add, runFor_step_proceed M x _ z₁ z' hs]
    exact hr.runFor_eq

lemma Reaches.runFor_le {M : TM} {x : BitString} {k t N : ℕ} {z₁ z₂ : Config M} {r}
    (hreach : Reaches M x k z₁ z₂) (hrun : runFor M x t z₂ = some r) (hle : k + t ≤ N) :
    runFor M x N z₁ = some r := by
  have h1 : runFor M x (k + t) z₁ = some r := by rw [hreach.runFor_eq, hrun]
  exact runFor_mono M x hle z₁ h1

def upd {k : ℕ} {α : Type*} (f : Fin k → α) (t : Fin k) (v : α) : Fin k → α :=
  fun j => if j.val = t.val then v else f j

lemma upd_eq_ite {k : ℕ} {α : Type*} (f : Fin k → α) (t j : Fin k) (v : α) :
    upd f t v j = if j = t then v else f j := by
  simp only [upd, Fin.ext_iff]

lemma upd_self {k : ℕ} {α : Type*} (f : Fin k → α) (t : Fin k) (v : α) :
    upd f t v t = v := by simp [upd]

lemma upd_ne {k : ℕ} {α : Type*} (f : Fin k → α) {t j : Fin k} (h : j ≠ t) (v : α) :
    upd f t v j = f j := by
  have hne : j.val ≠ t.val := fun hv => h (Fin.ext hv)
  simp [upd, hne]

lemma upd_idem {k : ℕ} {α : Type*} (f : Fin k → α) (t : Fin k) (v₁ v₂ : α) :
    upd (upd f t v₁) t v₂ = upd f t v₂ := by
  funext j; by_cases hj : j = t <;> simp [upd_eq_ite, hj]

lemma upd_eq_self {k : ℕ} {α : Type*} (f : Fin k → α) (t : Fin k) :
    upd f t (f t) = f := by
  funext j; by_cases hj : j = t
  · subst hj; simp [upd_eq_ite]
  · simp [upd_eq_ite, hj]

lemma bits_eq_nil_iff (n : ℕ) : Nat.bits n = [] ↔ n = 0 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b m _ =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : Nat.bit b m ≠ 0 := by
        cases b
        · simp [Nat.bit] at h ⊢; omega
        · simp [Nat.bit]
      rw [Nat.bits_append_bit m b (by rintro rfl; simp at h; exact h)]
      simp [hne]

lemma bits_length_le_of_lt : ∀ {k n : ℕ}, n < 2 ^ k → (Nat.bits n).length ≤ k
  | 0, n, h => by
    have hn : n = 0 := by simp at h; exact h
    subst hn; simp
  | k + 1, n, h => by
    induction n using Nat.binaryRec with
    | zero => simp
    | bit b m _ =>
      by_cases h0 : b = false ∧ m = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · rw [Nat.bits_append_bit m b (by rintro rfl; simp at h0; exact h0)]
        simp only [List.length_cons]
        have hm : m < 2 ^ k := by
          cases b <;> simp [Nat.bit, pow_succ] at h
          · omega
          · omega
        have := bits_length_le_of_lt hm
        omega

lemma latinSquareCount_le (n : ℕ) : latinSquareCount n ≤ n ^ (n * n) := by
  classical
  unfold latinSquareCount
  calc
    (Finset.univ.filter fun S : Fin n → Fin n → Fin n => IsLatinSquare S).card
      ≤ (Finset.univ : Finset (Fin n → Fin n → Fin n)).card := Finset.card_filter_le _ _
    _ = Fintype.card (Fin n → Fin n → Fin n) := Finset.card_univ
    _ = (n ^ n) ^ n := by simp
    _ = n ^ (n * n) := by rw [← pow_mul]

lemma latinSquareCount_lt_two_pow (n : ℕ) : latinSquareCount n < 2 ^ (n ^ 3 + 1) := by
  have h1 : latinSquareCount n ≤ n ^ (n * n) := latinSquareCount_le n
  have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h3 : n ^ (n * n) ≤ (2 ^ n) ^ (n * n) := Nat.pow_le_pow_left h2 _
  have h4 : (2 ^ n) ^ (n * n) = 2 ^ (n ^ 3) := by
    rw [← pow_mul]; congr 1; ring
  have h5 : 2 ^ (n ^ 3) < 2 ^ (n ^ 3 + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  omega

lemma bits_latinSquareCount_length (n : ℕ) :
    (Nat.bits (latinSquareCount n)).length ≤ n ^ 3 + 1 :=
  bits_length_le_of_lt (latinSquareCount_lt_two_pow n)

lemma inNP_to_inSharpP {L : BitString → Prop} (hL : InNP L) :
    ∃ f : BitString → ℕ, InSharpP f ∧ ∀ x, L x ↔ 0 < f x := by
  classical
  rcases hL with ⟨V, p, hV, hspec⟩
  refine ⟨fun x => (Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
      V (pair x (List.ofFn w))).card, ⟨V, p, hV, fun x => ?_⟩, fun x => ?_⟩
  · congr 1
  · rw [hspec x, Finset.card_pos]
    simp [Finset.Nonempty]

abbrev nzDecider (M : TM) : TM where
  Q := M.Q × Bool
  finQ := @instFintypeProd M.Q Bool M.finQ inferInstance
  init := (M.init, false)
  a := M.a
  k := M.k
  table := fun ⟨st, em⟩ inSym syms =>
    match M.table st inSym syms with
    | .finish _ => .finish em
    | .proceed q' dir write shift emit =>
      .proceed (q', em || emit.isSome) dir write shift emit

lemma nzDecider_runFor (M : TM) (y : BitString) :
    ∀ (t : ℕ) (z : Config M) (b : Bool) (out : BitString),
      runFor M y t z = some (b, out) →
      runFor (nzDecider M) y t
        ⟨(z.state, !z.outRev.isEmpty), z.inputPos, z.heads, z.cells, z.outRev⟩ =
        some (!out.isEmpty, out)
  | 0, _, _, _, h => by simp [runFor] at h
  | t + 1, z, b, out, h => by
    rw [runFor] at h ⊢
    dsimp only
    cases htab : M.table z.state (readInput y z.inputPos) (fun j => z.cells j (z.heads j)) with
    | finish ans =>
      simp only [htab, Option.some.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      simp [List.isEmpty_reverse]
    | proceed q' dir write shift emit =>
      simp only [htab] at h ⊢
      cases emit with
      | none =>
        simpa using nzDecider_runFor M y t
          ⟨q', moved z.inputPos dir, fun j => moved (z.heads j) (shift j),
            fun j i => if i = z.heads j then write j else z.cells j i, z.outRev⟩
          b out h
      | some bit =>
        simpa using nzDecider_runFor M y t
          ⟨q', moved z.inputPos dir, fun j => moved (z.heads j) (shift j),
            fun j i => if i = z.heads j then write j else z.cells j i, bit :: z.outRev⟩
          b out h

lemma inFPPoly_to_inPPoly {f : BitString → ℕ} {L : BitString → Prop}
    (hf : InFPPoly f) (hL : ∀ x, L x ↔ 0 < f x) : InPPoly L := by
  rcases hf with ⟨M, p, q, adv, hadv, hrun⟩
  refine ⟨nzDecider M, p, q, adv, hadv, fun x => ?_⟩
  rcases hrun x with ⟨b, hb⟩
  refine ⟨!(Nat.bits (f x)).isEmpty, Nat.bits (f x), ?_, ?_⟩
  · exact nzDecider_runFor M (pair x (adv x.length)) (q.eval x.length)
      ⟨M.init, 0, fun _ => 0, fun _ _ => 0, []⟩ b (Nat.bits (f x)) hb
  · rw [hL x]
    cases hbits : Nat.bits (f x) with
    | nil =>
      have h0 : f x = 0 := (bits_eq_nil_iff (f x)).mp hbits
      simp [h0]
    | cons hd tl =>
      have hne : f x ≠ 0 := by
        intro h0
        have := (bits_eq_nil_iff (f x)).mpr h0
        rw [hbits] at this
        cases this
      simp [Nat.pos_of_ne_zero hne]

-- Section 2: Oracle-to-advice simulation for countLatinUnary

def encodeBlock (bs : BitString) : BitString :=
  bs.flatMap (fun b => [true, b]) ++ [false]

lemma encodeBlock_length (bs : BitString) :
    (encodeBlock bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp [encodeBlock] at ih ⊢
    omega

noncomputable def advTable (p : Polynomial ℕ) (n : ℕ) : BitString :=
  (List.range (p.eval n + 1)).flatMap fun m => encodeBlock (Nat.bits (latinSquareCount m))

lemma flatMap_length_le {α β : Type*} (l : List α) (g : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ B) : (l.flatMap g).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (by simp [hx]))
    omega

lemma advTable_length_le (p : Polynomial ℕ) (n : ℕ) :
    (advTable p n).length ≤
      ((p + 1) * (Polynomial.C 2 * p ^ 3 + Polynomial.C 3)).eval n := by
  unfold advTable
  have h1 := flatMap_length_le (List.range (p.eval n + 1))
    (fun m => encodeBlock (Nat.bits (latinSquareCount m)))
    (2 * (p.eval n) ^ 3 + 3)
    (fun m hm => by
      have hmle : m ≤ p.eval n := by
        have := List.mem_range.mp hm
        omega
      rw [encodeBlock_length]
      have hbl := bits_latinSquareCount_length m
      have hpow : m ^ 3 ≤ (p.eval n) ^ 3 := Nat.pow_le_pow_left hmle 3
      omega)
  simp only [List.length_range, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow] at h1 ⊢
  exact h1

inductive SimQ (Q : Type) where
  | init
  | unpackXTag
  | unpackXBit
  | unpackSep
  | copyAdv
  | rewindInitIn
  | rewindInitAdv
  | sim (q : Q) (inSide ansSide : Bool)
  | clearAnsRewind (q : Q) (inSide ansSide : Bool)
  | clearAnsErase (q : Q) (inSide : Bool)
  | clearAnsBack (q : Q) (inSide : Bool)
  | scanQry (q : Q) (inSide allOnes : Bool)
  | skipBlockTag (q : Q) (inSide : Bool)
  | skipBlockBit (q : Q) (inSide : Bool)
  | copyAnsTag (q : Q) (inSide : Bool)
  | copyAnsBit (q : Q) (inSide : Bool)
  | rewindAns (q : Q) (inSide : Bool)
  | rewindAdv (q : Q) (inSide : Bool)

def simQEquiv (Q : Type) : SimQ Q ≃ Fin 7 ⊕ (Q × Bool × Fin 14) where
  toFun
    | .init => Sum.inl 0
    | .unpackXTag => Sum.inl 1
    | .unpackXBit => Sum.inl 2
    | .unpackSep => Sum.inl 3
    | .copyAdv => Sum.inl 4
    | .rewindInitIn => Sum.inl 5
    | .rewindInitAdv => Sum.inl 6
    | .sim q i false => Sum.inr (q, i, 0)
    | .sim q i true => Sum.inr (q, i, 1)
    | .clearAnsRewind q i false => Sum.inr (q, i, 2)
    | .clearAnsRewind q i true => Sum.inr (q, i, 3)
    | .clearAnsErase q i => Sum.inr (q, i, 4)
    | .clearAnsBack q i => Sum.inr (q, i, 5)
    | .scanQry q i false => Sum.inr (q, i, 6)
    | .scanQry q i true => Sum.inr (q, i, 7)
    | .skipBlockTag q i => Sum.inr (q, i, 8)
    | .skipBlockBit q i => Sum.inr (q, i, 9)
    | .copyAnsTag q i => Sum.inr (q, i, 10)
    | .copyAnsBit q i => Sum.inr (q, i, 11)
    | .rewindAns q i => Sum.inr (q, i, 12)
    | .rewindAdv q i => Sum.inr (q, i, 13)
  invFun
    | Sum.inl ⟨0, _⟩ => .init
    | Sum.inl ⟨1, _⟩ => .unpackXTag
    | Sum.inl ⟨2, _⟩ => .unpackXBit
    | Sum.inl ⟨3, _⟩ => .unpackSep
    | Sum.inl ⟨4, _⟩ => .copyAdv
    | Sum.inl ⟨5, _⟩ => .rewindInitIn
    | Sum.inl ⟨6, _⟩ => .rewindInitAdv
    | Sum.inr (q, i, ⟨0, _⟩) => .sim q i false
    | Sum.inr (q, i, ⟨1, _⟩) => .sim q i true
    | Sum.inr (q, i, ⟨2, _⟩) => .clearAnsRewind q i false
    | Sum.inr (q, i, ⟨3, _⟩) => .clearAnsRewind q i true
    | Sum.inr (q, i, ⟨4, _⟩) => .clearAnsErase q i
    | Sum.inr (q, i, ⟨5, _⟩) => .clearAnsBack q i
    | Sum.inr (q, i, ⟨6, _⟩) => .scanQry q i false
    | Sum.inr (q, i, ⟨7, _⟩) => .scanQry q i true
    | Sum.inr (q, i, ⟨8, _⟩) => .skipBlockTag q i
    | Sum.inr (q, i, ⟨9, _⟩) => .skipBlockBit q i
    | Sum.inr (q, i, ⟨10, _⟩) => .copyAnsTag q i
    | Sum.inr (q, i, ⟨11, _⟩) => .copyAnsBit q i
    | Sum.inr (q, i, ⟨12, _⟩) => .rewindAns q i
    | Sum.inr (q, i, ⟨13, _⟩) => .rewindAdv q i
  left_inv := by
    rintro (_ | _ | _ | _ | _ | _ | _ | ⟨q, i, b⟩ | ⟨q, i, b⟩ | _ | _ | ⟨q, i, b⟩ | _ | _ | _ | _ | _ | _) <;>
      first | rfl | (cases b <;> rfl)
  right_inv := by
    rintro (⟨v, hv⟩ | ⟨q, i, ⟨v, hv⟩⟩)
    · interval_cases v <;> rfl
    · interval_cases v <;> rfl

instance instFintypeSimQ (Q : Type) [Fintype Q] : Fintype (SimQ Q) :=
  Fintype.ofEquiv _ (simQEquiv Q).symm

section SimDefs

variable (M : OracleTM)

abbrev simA (M : OracleTM) : ℕ := max M.a 3
abbrev simK (M : OracleTM) : ℕ := M.k + 4

def tWork (j : Fin M.k) : Fin (simK M) := ⟨j.val, by unfold simK; omega⟩
def tIn : Fin (simK M) := ⟨M.k, by unfold simK; omega⟩
def tAdv : Fin (simK M) := ⟨M.k + 1, by unfold simK; omega⟩
def tQry : Fin (simK M) := ⟨M.k + 2, by unfold simK; omega⟩
def tAns : Fin (simK M) := ⟨M.k + 3, by unfold simK; omega⟩

def symBlank : Fin (simA M + 1) := ⟨0, by unfold simA; omega⟩
def sym0 : Fin (simA M + 1) := ⟨1, by unfold simA; omega⟩
def sym1 : Fin (simA M + 1) := ⟨2, by unfold simA; omega⟩
def symMark : Fin (simA M + 1) := ⟨3, by unfold simA; omega⟩
def symBit (b : Bool) : Fin (simA M + 1) := if b then sym1 M else sym0 M
def embedSym (c : Fin (M.a + 1)) : Fin (simA M + 1) := ⟨c.val, by unfold simA; omega⟩

def decodeTapeSym (c : Fin (simA M + 1)) (side : Bool) : InputSymbol :=
  if c.val = 3 then .beforeInput
  else if c.val = 1 then .digit false
  else if c.val = 2 then .digit true
  else if side then .afterInput else .beforeInput

def nextSide (c : Fin (simA M + 1)) (side : Bool) (d : Direction) : Bool :=
  if c.val = 3 then
    match d with | .back => false | .stay => side | .forward => true
  else if c.val = 1 ∨ c.val = 2 then true
  else side

def stayDirs : Fin (simK M) → Direction := fun _ => .stay

def simTable (st : SimQ M.Q) (inSym : InputSymbol)
    (syms : Fin (simK M) → Fin (simA M + 1)) : Action (SimQ M.Q) (simA M) (simK M) :=
  match st with
  | .init =>
    .proceed .unpackXTag .forward
      (fun j => if j.val < M.k then syms j else symMark M)
      (fun j => if j = tIn M ∨ j = tAdv M ∨ j = tQry M then .forward else .stay)
      none
  | .unpackXTag =>
    match inSym with
    | .digit true => .proceed .unpackXBit .forward syms (stayDirs M) none
    | .digit false => .proceed .unpackSep .forward syms (stayDirs M) none
    | _ => .finish false
  | .unpackXBit =>
    match inSym with
    | .digit b =>
      .proceed .unpackXTag .forward
        (upd syms (tIn M) (symBit M b))
        (upd (stayDirs M) (tIn M) .forward) none
    | _ => .finish false
  | .unpackSep =>
    match inSym with
    | .digit false => .proceed .copyAdv .forward syms (stayDirs M) none
    | _ => .finish false
  | .copyAdv =>
    match inSym with
    | .digit b =>
      .proceed .copyAdv .forward
        (upd syms (tAdv M) (symBit M b))
        (upd (stayDirs M) (tAdv M) .forward) none
    | .afterInput =>
      .proceed .rewindInitIn .stay syms
        (fun j => if j = tIn M ∨ j = tAdv M then .back else .stay) none
    | _ => .finish false
  | .rewindInitIn =>
    if syms (tIn M) = symMark M then
      .proceed .rewindInitAdv .stay syms (stayDirs M) none
    else
      .proceed .rewindInitIn .stay syms (upd (stayDirs M) (tIn M) .back) none
  | .rewindInitAdv =>
    if syms (tAdv M) = symMark M then
      .proceed (.sim M.init true true) .stay syms (stayDirs M) none
    else
      .proceed .rewindInitAdv .stay syms (upd (stayDirs M) (tAdv M) .back) none
  | .sim q inSide ansSide =>
    let inS := decodeTapeSym M (syms (tIn M)) inSide
    let ansS := decodeTapeSym M (syms (tAns M)) ansSide
    let wSyms : Fin M.k → Fin (M.a + 1) := fun j => ⟨min (syms (tWork M j)).val M.a, by omega⟩
    match M.table q inS ansS wSyms with
    | .finish ans => .finish ans
    | .proceed q' inDir ansDir write shift emit qbit =>
      let inSide' := nextSide M (syms (tIn M)) inSide inDir
      let ansSide' := nextSide M (syms (tAns M)) ansSide ansDir
      let wOut : Fin (simK M) → Fin (simA M + 1) := fun j =>
        if hj : j.val < M.k then embedSym M (write ⟨j.val, hj⟩)
        else if j = tQry M then
          match qbit with | none => syms j | some b => symBit M b
        else syms j
      let mOut : Fin (simK M) → Direction := fun j =>
        if hj : j.val < M.k then shift ⟨j.val, hj⟩
        else if j = tIn M then inDir
        else if j = tAns M then ansDir
        else if j = tQry M then
          match qbit with | none => .stay | some _ => .forward
        else .stay
      .proceed (.sim q' inSide' ansSide') .stay wOut mOut emit
    | .query q' =>
      .proceed (.clearAnsRewind q' inSide ansSide) .stay syms (stayDirs M) none
  | .clearAnsRewind q' inSide ansSide =>
    if syms (tAns M) = symMark M then
      .proceed (.clearAnsErase q' inSide) .stay syms
        (upd (stayDirs M) (tAns M) .forward) none
    else if ansSide then
      .proceed (.clearAnsRewind q' inSide true) .stay syms
        (upd (stayDirs M) (tAns M) .back) none
    else
      .proceed (.clearAnsRewind q' inSide false) .stay syms
        (upd (stayDirs M) (tAns M) .forward) none
  | .clearAnsErase q' inSide =>
    if syms (tAns M) = symBlank M then
      .proceed (.clearAnsBack q' inSide) .stay syms
        (upd (stayDirs M) (tAns M) .back) none
    else
      .proceed (.clearAnsErase q' inSide) .stay
        (upd syms (tAns M) (symBlank M))
        (upd (stayDirs M) (tAns M) .forward) none
  | .clearAnsBack q' inSide =>
    if syms (tAns M) = symMark M then
      .proceed (.scanQry q' inSide true) .stay syms
        (fun j => if j = tQry M then .back else if j = tAdv M then .forward else .stay) none
    else
      .proceed (.clearAnsBack q' inSide) .stay syms
        (upd (stayDirs M) (tAns M) .back) none
  | .scanQry q' inSide allOnes =>
    if syms (tQry M) = symMark M then
      if allOnes then
        .proceed (.copyAnsTag q' inSide) .stay syms
          (fun j => if j = tQry M ∨ j = tAns M then .forward else .stay) none
      else
        .proceed (.rewindAdv q' inSide) .stay syms
          (upd (stayDirs M) (tQry M) .forward) none
    else if syms (tQry M) = sym0 M then
      .proceed (.scanQry q' inSide false) .stay
        (upd syms (tQry M) (symBlank M))
        (upd (stayDirs M) (tQry M) .back) none
    else if syms (tQry M) = sym1 M then
      if allOnes then
        .proceed (.skipBlockTag q' inSide) .stay
          (upd syms (tQry M) (symBlank M))
          (upd (stayDirs M) (tQry M) .back) none
      else
        .proceed (.scanQry q' inSide false) .stay
          (upd syms (tQry M) (symBlank M))
          (upd (stayDirs M) (tQry M) .back) none
    else .finish false
  | .skipBlockTag q' inSide =>
    if syms (tAdv M) = sym1 M then
      .proceed (.skipBlockBit q' inSide) .stay syms
        (upd (stayDirs M) (tAdv M) .forward) none
    else if syms (tAdv M) = sym0 M then
      .proceed (.scanQry q' inSide true) .stay syms
        (upd (stayDirs M) (tAdv M) .forward) none
    else .finish false
  | .skipBlockBit q' inSide =>
    .proceed (.skipBlockTag q' inSide) .stay syms
      (upd (stayDirs M) (tAdv M) .forward) none
  | .copyAnsTag q' inSide =>
    if syms (tAdv M) = sym1 M then
      .proceed (.copyAnsBit q' inSide) .stay syms
        (upd (stayDirs M) (tAdv M) .forward) none
    else if syms (tAdv M) = sym0 M then
      .proceed (.rewindAns q' inSide) .stay syms
        (upd (stayDirs M) (tAns M) .back) none
    else .finish false
  | .copyAnsBit q' inSide =>
    .proceed (.copyAnsTag q' inSide) .stay
      (upd syms (tAns M) (syms (tAdv M)))
      (fun j => if j = tAns M ∨ j = tAdv M then .forward else .stay) none
  | .rewindAns q' inSide =>
    if syms (tAns M) = symMark M then
      .proceed (.rewindAdv q' inSide) .stay syms (stayDirs M) none
    else
      .proceed (.rewindAns q' inSide) .stay syms
        (upd (stayDirs M) (tAns M) .back) none
  | .rewindAdv q' inSide =>
    if syms (tAdv M) = symMark M then
      .proceed (.sim q' inSide true) .stay syms (stayDirs M) none
    else
      .proceed (.rewindAdv q' inSide) .stay syms
        (upd (stayDirs M) (tAdv M) .back) none

abbrev simTM : TM where
  Q := SimQ M.Q
  finQ := @instFintypeSimQ M.Q M.finQ
  init := .init
  a := simA M
  k := simK M
  table := simTable M

def HasTape (bs : BitString) (cell : ℤ → Fin (simA M + 1)) : Prop :=
  cell 0 = symMark M ∧
  (∀ i : ℤ, i < 0 → cell i = symBlank M) ∧
  (∀ (i : ℕ) (hi : i < bs.length), cell ((i : ℤ) + 1) = symBit M bs[i]) ∧
  (∀ i : ℤ, (bs.length : ℤ) < i → cell i = symBlank M)

def SideOK (pos : ℤ) (side : Bool) : Prop :=
  (pos < 0 → side = false) ∧ (0 < pos → side = true)

lemma sym_ne_01 : symBlank M ≠ sym0 M := by simp [symBlank, sym0, Fin.ext_iff]
lemma sym_ne_02 : symBlank M ≠ sym1 M := by simp [symBlank, sym1, Fin.ext_iff]
lemma sym_ne_03 : symBlank M ≠ symMark M := by simp [symBlank, symMark, Fin.ext_iff]
lemma sym_ne_12 : sym0 M ≠ sym1 M := by simp [sym0, sym1, Fin.ext_iff]
lemma sym_ne_13 : sym0 M ≠ symMark M := by simp [sym0, symMark, Fin.ext_iff]
lemma sym_ne_23 : sym1 M ≠ symMark M := by simp [sym1, symMark, Fin.ext_iff]

lemma symBit_ne_blank (b : Bool) : symBit M b ≠ symBlank M := by
  cases b <;> simp [symBit, sym0, sym1, symBlank, Fin.ext_iff]

lemma symBit_ne_mark (b : Bool) : symBit M b ≠ symMark M := by
  cases b <;> simp [symBit, sym0, sym1, symMark, Fin.ext_iff]

lemma decodeTapeSym_eq {bs : BitString} {cell : ℤ → Fin (simA M + 1)} {pos : ℤ} {side : Bool}
    (ht : HasTape M bs cell) (hs : SideOK pos side) :
    decodeTapeSym M (cell pos) side = readInput bs pos := by
  rcases ht with ⟨h0, hneg, hmid, hhi⟩
  rcases lt_trichotomy pos 0 with hlt | rfl | hgt
  · have hc := hneg pos hlt
    have hsf := hs.1 hlt
    simp [decodeTapeSym, hc, symBlank, hsf, readInput, hlt.le]
  · simp [decodeTapeSym, h0, symMark, readInput]
  · have hst := hs.2 hgt
    by_cases hle : pos ≤ bs.length
    · have hnat : pos.toNat - 1 < bs.length := by omega
      have hpos_eq : ((pos.toNat - 1 : ℕ) : ℤ) + 1 = pos := by omega
      have hc := hmid (pos.toNat - 1) hnat
      rw [hpos_eq] at hc
      have hget : bs[pos.toNat - 1]? = some bs[pos.toNat - 1] := List.getElem?_eq_getElem hnat
      rw [readInput, if_neg (by omega), hget]
      cases hb : bs[pos.toNat - 1] <;> simp [decodeTapeSym, hc, symBit, hb, sym0, sym1]
    · have hc := hhi pos (by omega)
      have hget : bs[pos.toNat - 1]? = none := List.getElem?_eq_none (by omega)
      rw [readInput, if_neg (by omega), hget]
      simp [decodeTapeSym, hc, symBlank, hst]

lemma nextSide_ok {bs : BitString} {cell : ℤ → Fin (simA M + 1)} {pos : ℤ} {side : Bool}
    (ht : HasTape M bs cell) (hs : SideOK pos side) (d : Direction) :
    SideOK (moved pos d) (nextSide M (cell pos) side d) := by
  rcases ht with ⟨h0, hneg, hmid, hhi⟩
  rcases lt_trichotomy pos 0 with hlt | rfl | hgt
  · have hc := hneg pos hlt
    have hsf := hs.1 hlt
    cases d <;> constructor <;> intro h <;>
      simp [nextSide, hc, symBlank, hsf, moved] at h ⊢ <;> omega
  · cases d <;> constructor <;> intro h <;>
      simp [nextSide, h0, symMark, moved] at h ⊢ <;> omega
  · have hst := hs.2 hgt
    by_cases hle : pos ≤ bs.length
    · have hnat : pos.toNat - 1 < bs.length := by omega
      have hpos_eq : ((pos.toNat - 1 : ℕ) : ℤ) + 1 = pos := by omega
      have hc := hmid (pos.toNat - 1) hnat
      rw [hpos_eq] at hc
      cases hb : bs[pos.toNat - 1] <;> cases d <;> constructor <;> intro h <;>
        simp [nextSide, hc, symBit, hb, sym0, sym1, moved] at h ⊢ <;> omega
    · have hc := hhi pos (by omega)
      cases d <;> constructor <;> intro h <;>
        simp [nextSide, hc, symBlank, hst, moved] at h ⊢ <;> omega

lemma hasTape_append_bit {bs : BitString} {cell : ℤ → Fin (simA M + 1)}
    (ht : HasTape M bs cell) (b : Bool) :
    HasTape M (bs ++ [b])
      (fun i => if i = (bs.length : ℤ) + 1 then symBit M b else cell i) := by
  rcases ht with ⟨h0, hneg, hmid, hhi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rw [if_neg (by omega)]; exact h0
  · intro i hi; dsimp only; rw [if_neg (by omega)]; exact hneg i hi
  · intro i hi
    dsimp only
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < bs.length
    · rw [if_neg (by omega), List.getElem_append_left hlt]
      exact hmid i hlt
    · have heq : i = bs.length := by omega
      subst heq
      rw [if_pos rfl]
      simp
  · intro i hi
    dsimp only
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hi
    rw [if_neg (by omega)]
    exact hhi i (by omega)

lemma hasTape_pop_bit {bs : BitString} {b : Bool} {cell : ℤ → Fin (simA M + 1)}
    (ht : HasTape M (bs ++ [b]) cell) :
    HasTape M bs
      (fun i => if i = (bs.length : ℤ) + 1 then symBlank M else cell i) := by
  rcases ht with ⟨h0, hneg, hmid, hhi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rw [if_neg (by omega)]; exact h0
  · intro i hi; dsimp only; rw [if_neg (by omega)]; exact hneg i hi
  · intro i hi
    dsimp only
    rw [if_neg (by omega)]
    have hlt : i < (bs ++ [b]).length := by simp; omega
    simpa [List.getElem_append_left hi] using hmid i hlt
  · intro i hi
    dsimp only
    by_cases heq : i = (bs.length : ℤ) + 1
    · rw [if_pos heq]
    · rw [if_neg heq]
      apply hhi i
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      omega

lemma hasTape_empty : HasTape M [] (fun i => if i = 0 then symMark M else symBlank M) := by
  refine ⟨by simp, fun i hi => by simp [show i ≠ 0 by omega], fun i hi => by simp at hi,
    fun i hi => by simp at hi; simp [show i ≠ 0 by omega]⟩

lemma cells_unchanged_sim (z : Config (simTM M)) :
    (fun j i => if i = z.heads j then z.cells j (z.heads j) else z.cells j i) = z.cells := by
  funext j i
  split_ifs with h
  · subst h; rfl
  · rfl

lemma cells_update_one_sim (z : Config (simTM M)) (t : Fin (simK M)) (v : Fin (simA M + 1)) :
    (fun j i => if i = z.heads j then upd (fun j => z.cells j (z.heads j)) t v j
      else z.cells j i) =
    upd z.cells t (fun i => if i = z.heads t then v else z.cells t i) := by
  funext j i
  by_cases hj : j.val = t.val
  · have hjeq : j = t := Fin.ext hj
    subst hjeq; simp [upd]
  · simp only [upd, if_neg hj]
    split_ifs with h
    · subst h; rfl
    · rfl

lemma heads_update_one_sim (z : Config (simTM M)) (t : Fin (simK M)) (d : Direction) :
    (fun j => moved (z.heads j) (upd (stayDirs M) t d j)) =
    upd z.heads t (moved (z.heads t) d) := by
  funext j
  by_cases hj : j.val = t.val
  · have hjeq : j = t := Fin.ext hj
    subst hjeq; simp [upd]
  · simp [upd, hj, stayDirs, moved]

lemma t_ne_in_adv : tIn M ≠ tAdv M := by simp [tIn, tAdv, Fin.ext_iff]
lemma t_ne_in_qry : tIn M ≠ tQry M := by simp [tIn, tQry, Fin.ext_iff]
lemma t_ne_in_ans : tIn M ≠ tAns M := by simp [tIn, tAns, Fin.ext_iff]
lemma t_ne_adv_qry : tAdv M ≠ tQry M := by simp [tAdv, tQry, Fin.ext_iff]
lemma t_ne_adv_ans : tAdv M ≠ tAns M := by simp [tAdv, tAns, Fin.ext_iff]
lemma t_ne_qry_ans : tQry M ≠ tAns M := by simp [tQry, tAns, Fin.ext_iff]
lemma t_ne_work_in (j : Fin M.k) : tWork M j ≠ tIn M := by simp [tWork, tIn, Fin.ext_iff]; omega
lemma t_ne_work_adv (j : Fin M.k) : tWork M j ≠ tAdv M := by simp [tWork, tAdv, Fin.ext_iff]; omega
lemma t_ne_work_qry (j : Fin M.k) : tWork M j ≠ tQry M := by simp [tWork, tQry, Fin.ext_iff]; omega
lemma t_ne_work_ans (j : Fin M.k) : tWork M j ≠ tAns M := by simp [tWork, tAns, Fin.ext_iff]; omega

lemma readInput_append_cons (pref : BitString) (b : Bool) (suff : BitString) :
    readInput (pref ++ b :: suff) ((pref.length : ℤ) + 1) = .digit b := by
  unfold readInput
  rw [if_neg (by omega)]
  have hidx : ((pref.length : ℤ) + 1).toNat - 1 = pref.length := by omega
  rw [hidx]
  have hlt : pref.length < (pref ++ b :: suff).length := by simp
  rw [List.getElem?_eq_getElem hlt]
  simp

lemma readInput_after (y : BitString) :
    readInput y ((y.length : ℤ) + 1) = .afterInput := by
  unfold readInput
  rw [if_neg (by omega)]
  have hidx : ((y.length : ℤ) + 1).toNat - 1 = y.length := by omega
  rw [hidx, List.getElem?_eq_none (by omega)]

lemma flatMap_pair_length (acc : BitString) :
    (acc.flatMap (fun b => [true, b])).length = 2 * acc.length := by
  induction acc with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons] at ih ⊢; omega

-- Phase 0: unpackX loop
lemma sim_unpackX (y : BitString) :
    ∀ (rem acc : BitString) (rest : BitString) (z : Config (simTM M)),
      y = acc.flatMap (fun b => [true, b]) ++ rem.flatMap (fun b => [true, b]) ++ rest →
      z.state = .unpackXTag →
      z.inputPos = (2 * acc.length : ℤ) + 1 →
      HasTape M acc (z.cells (tIn M)) →
      z.heads (tIn M) = (acc.length : ℤ) + 1 →
      ∃ cells' heads',
        Reaches (simTM M) y (2 * rem.length) z
          ⟨.unpackXTag, (2 * (acc ++ rem).length : ℤ) + 1, heads', cells', z.outRev⟩ ∧
        HasTape M (acc ++ rem) (cells' (tIn M)) ∧
        heads' (tIn M) = ((acc ++ rem).length : ℤ) + 1 ∧
        (∀ j, j ≠ tIn M → cells' j = z.cells j ∧ heads' j = z.heads j)
  | [], acc, rest, z, _, hst, hip, htap, hhd => by
    refine ⟨z.cells, z.heads, ?_, by simpa using htap, by simpa using hhd, fun _ _ => ⟨rfl, rfl⟩⟩
    cases z; simp only at hst hip; subst hst; subst hip; simp [Reaches]
  | b :: rem, acc, rest, z, hy, hst, hip, htap, hhd => by
    have hflat_len : ((acc.flatMap (fun b => [true, b])).length : ℤ) = 2 * (acc.length : ℤ) := by
      rw [flatMap_pair_length]; push_cast; rfl
    have hread1 : readInput y z.inputPos = .digit true := by
      rw [hy, hip, ← hflat_len]
      simpa [List.flatMap_cons, List.append_assoc] using
        readInput_append_cons (acc.flatMap (fun b => [true, b])) true
          (b :: rem.flatMap (fun b => [true, b]) ++ rest)
    let z1 : Config (simTM M) :=
      ⟨.unpackXBit, z.inputPos + 1, z.heads, z.cells, z.outRev⟩
    have hstep1 : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hread1, moved, stayDirs]
      exact mk_step_eq rfl rfl rfl (cells_unchanged_sim M z) rfl
    have hread2 : readInput y z1.inputPos = .digit b := by
      rw [hy]
      have hpos1 : z1.inputPos = ((acc.flatMap (fun b => [true, b]) ++ [true]).length : ℤ) + 1 := by
        simp only [z1, hip, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        omega
      rw [hpos1]
      have hy' : acc.flatMap (fun b => [true, b]) ++ (b :: rem).flatMap (fun b => [true, b]) ++ rest =
          (acc.flatMap (fun b => [true, b]) ++ [true]) ++ b :: (rem.flatMap (fun b => [true, b]) ++ rest) := by
        simp [List.flatMap_cons, List.append_assoc]
      rw [hy']
      exact readInput_append_cons _ b _
    let cells2 := upd z.cells (tIn M)
      (fun i => if i = (acc.length : ℤ) + 1 then symBit M b else z.cells (tIn M) i)
    let heads2 := upd z.heads (tIn M) ((acc.length : ℤ) + 2)
    let z2 : Config (simTM M) := ⟨.unpackXTag, z.inputPos + 2, heads2, cells2, z.outRev⟩
    have hstep2 : stepCfg (simTM M) y z1 = some z2 := by
      unfold stepCfg
      simp only [simTM, simTable, z1, hread2]
      refine mk_step_eq rfl (by dsimp only [z2, moved]; omega) ?_ ?_ rfl
      · have := heads_update_one_sim M z1 (tIn M) .forward
        simpa [z1, heads2, hhd, moved, add_assoc] using this
      · have := cells_update_one_sim M z1 (tIn M) (symBit M b)
        simpa [z1, cells2, hhd] using this
    have htap2 : HasTape M (acc ++ [b]) (cells2 (tIn M)) := by
      simp only [cells2, upd_self]
      exact hasTape_append_bit M htap b
    have hhd2 : heads2 (tIn M) = ((acc ++ [b]).length : ℤ) + 1 := by
      simp [heads2, upd_self]; omega
    have hy2 : y = (acc ++ [b]).flatMap (fun b => [true, b]) ++ rem.flatMap (fun b => [true, b]) ++ rest := by
      simpa [List.flatMap_append, List.flatMap_cons, List.append_assoc] using hy
    have hip2 : z2.inputPos = (2 * (acc ++ [b]).length : ℤ) + 1 := by
      simp [z2, hip]; omega
    obtain ⟨cells', heads', hreach, htap', hhd', hother⟩ :=
      sim_unpackX y rem (acc ++ [b]) rest z2 hy2 rfl hip2 htap2 hhd2
    refine ⟨cells', heads', ?_, by simpa [List.append_assoc] using htap',
      by simpa [List.append_assoc] using hhd', fun j hj => ?_⟩
    · have h12 : Reaches (simTM M) y 2 z z2 := (Reaches.step hstep1).trans (Reaches.step hstep2)
      have htot := h12.trans hreach
      have hlen : 2 + 2 * rem.length = 2 * (b :: rem).length := by simp; omega
      rw [hlen] at htot
      simpa [List.append_assoc] using htot
    · rcases hother j hj with ⟨hc, hh⟩
      exact ⟨by rw [hc]; simp [z2, cells2, upd_ne _ hj],
             by rw [hh]; simp [z2, heads2, upd_ne _ hj]⟩

-- Phase 0: copyAdv loop
lemma sim_copyAdv (y : BitString) :
    ∀ (rem acc pref : BitString) (z : Config (simTM M)),
      y = pref ++ acc ++ rem →
      z.state = .copyAdv →
      z.inputPos = ((pref ++ acc).length : ℤ) + 1 →
      HasTape M acc (z.cells (tAdv M)) →
      z.heads (tAdv M) = (acc.length : ℤ) + 1 →
      ∃ cells' heads',
        Reaches (simTM M) y rem.length z
          ⟨.copyAdv, ((pref ++ acc ++ rem).length : ℤ) + 1, heads', cells', z.outRev⟩ ∧
        HasTape M (acc ++ rem) (cells' (tAdv M)) ∧
        heads' (tAdv M) = ((acc ++ rem).length : ℤ) + 1 ∧
        (∀ j, j ≠ tAdv M → cells' j = z.cells j ∧ heads' j = z.heads j)
  | [], acc, pref, z, _, hst, hip, htap, hhd => by
    refine ⟨z.cells, z.heads, ?_, by simpa using htap, by simpa using hhd, fun _ _ => ⟨rfl, rfl⟩⟩
    cases z; simp only at hst hip; subst hst; subst hip; simp [Reaches]
  | b :: rem, acc, pref, z, hy, hst, hip, htap, hhd => by
    have hread : readInput y z.inputPos = .digit b := by
      rw [hy, hip]
      exact readInput_append_cons (pref ++ acc) b rem
    let cells1 := upd z.cells (tAdv M)
      (fun i => if i = (acc.length : ℤ) + 1 then symBit M b else z.cells (tAdv M) i)
    let heads1 := upd z.heads (tAdv M) ((acc.length : ℤ) + 2)
    let z1 : Config (simTM M) := ⟨.copyAdv, z.inputPos + 1, heads1, cells1, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hread]
      refine mk_step_eq rfl (by rfl) ?_ ?_ rfl
      · have := heads_update_one_sim M z (tAdv M) .forward
        simpa [heads1, hhd, moved, add_assoc] using this
      · have := cells_update_one_sim M z (tAdv M) (symBit M b)
        simpa [cells1, hhd] using this
    have htap1 : HasTape M (acc ++ [b]) (cells1 (tAdv M)) := by
      simp only [cells1, upd_self]
      exact hasTape_append_bit M htap b
    have hhd1 : heads1 (tAdv M) = ((acc ++ [b]).length : ℤ) + 1 := by
      simp [heads1, upd_self]; omega
    have hy1 : y = pref ++ (acc ++ [b]) ++ rem := by simpa [List.append_assoc] using hy
    have hip1 : z1.inputPos = ((pref ++ (acc ++ [b])).length : ℤ) + 1 := by
      simp [z1, hip]; omega
    obtain ⟨cells', heads', hreach, htap', hhd', hother⟩ :=
      sim_copyAdv y rem (acc ++ [b]) pref z1 hy1 rfl hip1 htap1 hhd1
    refine ⟨cells', heads', ?_, by simpa [List.append_assoc] using htap',
      by simpa [List.append_assoc] using hhd', fun j hj => ?_⟩
    · have htot := (Reaches.step hstep).trans hreach
      have hlen : 1 + rem.length = (b :: rem).length := by simp; omega
      rw [hlen] at htot
      simpa [List.append_assoc] using htot
    · rcases hother j hj with ⟨hc, hh⟩
      exact ⟨by rw [hc]; simp [z1, cells1, upd_ne _ hj],
             by rw [hh]; simp [z1, heads1, upd_ne _ hj]⟩

lemma sim_rewindInitIn (y : BitString) (x : BitString) :
    ∀ (k : ℕ) (z : Config (simTM M)),
      k ≤ x.length →
      z.state = .rewindInitIn →
      HasTape M x (z.cells (tIn M)) →
      z.heads (tIn M) = (k : ℤ) →
      Reaches (simTM M) y (k + 1) z
        ⟨.rewindInitAdv, z.inputPos, upd z.heads (tIn M) 0, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells (tIn M) (z.heads (tIn M)) = symMark M := by rw [hhd]; exact htap.1
    have hstep : stepCfg (simTM M) y z =
        some ⟨.rewindInitAdv, z.inputPos, upd z.heads (tIn M) 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true, stayDirs]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      funext j
      by_cases hj : j = tIn M
      · subst hj; simp [upd_eq_ite, moved, hhd]
      · simp [upd_eq_ite, hj, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hklt : k < x.length := by omega
    have hpos : z.heads (tIn M) = (k : ℤ) + 1 := by simp [hhd]
    have hc : z.cells (tIn M) (z.heads (tIn M)) = symBit M x[k] := by
      rw [hpos]; exact htap.2.2.1 k hklt
    have hne : z.cells (tIn M) (z.heads (tIn M)) ≠ symMark M := by
      rw [hc]; exact symBit_ne_mark M _
    let z1 : Config (simTM M) :=
      ⟨.rewindInitIn, z.inputPos, upd z.heads (tIn M) (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tIn M) .back
      simpa [hhd, moved] using this
    have ih := sim_rewindInitIn y x k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    simpa [z1, upd_idem] using htot

lemma sim_rewindInitAdv (y : BitString) (adv : BitString) :
    ∀ (k : ℕ) (z : Config (simTM M)),
      k ≤ adv.length →
      z.state = .rewindInitAdv →
      HasTape M adv (z.cells (tAdv M)) →
      z.heads (tAdv M) = (k : ℤ) →
      Reaches (simTM M) y (k + 1) z
        ⟨.sim M.init true true, z.inputPos, upd z.heads (tAdv M) 0, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells (tAdv M) (z.heads (tAdv M)) = symMark M := by rw [hhd]; exact htap.1
    have hstep : stepCfg (simTM M) y z =
        some ⟨.sim M.init true true, z.inputPos, upd z.heads (tAdv M) 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true, stayDirs]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      funext j
      by_cases hj : j = tAdv M
      · subst hj; simp [upd_eq_ite, moved, hhd]
      · simp [upd_eq_ite, hj, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hklt : k < adv.length := by omega
    have hpos : z.heads (tAdv M) = (k : ℤ) + 1 := by simp [hhd]
    have hc : z.cells (tAdv M) (z.heads (tAdv M)) = symBit M adv[k] := by
      rw [hpos]; exact htap.2.2.1 k hklt
    have hne : z.cells (tAdv M) (z.heads (tAdv M)) ≠ symMark M := by
      rw [hc]; exact symBit_ne_mark M _
    let z1 : Config (simTM M) :=
      ⟨.rewindInitAdv, z.inputPos, upd z.heads (tAdv M) (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAdv M) .back
      simpa [hhd, moved] using this
    have ih := sim_rewindInitAdv y adv k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    simpa [z1, upd_idem] using htot

lemma sim_phase0 (x adv : BitString) :
    ∃ cells heads ip,
      Reaches (simTM M) (pair x adv) (3 * x.length + 2 * adv.length + 6)
        ⟨.init, 0, fun _ => 0, fun _ _ => 0, []⟩
        ⟨.sim M.init true true, ip, heads, cells, []⟩ ∧
      HasTape M x (cells (tIn M)) ∧ heads (tIn M) = 0 ∧
      HasTape M adv (cells (tAdv M)) ∧ heads (tAdv M) = 0 ∧
      HasTape M [] (cells (tQry M)) ∧ heads (tQry M) = 1 ∧
      HasTape M [] (cells (tAns M)) ∧ heads (tAns M) = 0 ∧
      (∀ j : Fin M.k, (∀ i, cells (tWork M j) i = symBlank M) ∧ heads (tWork M j) = 0) := by
  let y := pair x adv
  let z0 : Config (simTM M) := ⟨.init, 0, fun _ => 0, fun _ _ => 0, []⟩
  let cells1 : Fin (simK M) → ℤ → Fin (simA M + 1) :=
    fun j i => if i = 0 then (if j.val < M.k then 0 else symMark M) else 0
  let heads1 : Fin (simK M) → ℤ :=
    fun j => if j = tIn M ∨ j = tAdv M ∨ j = tQry M then 1 else 0
  let z1 : Config (simTM M) := ⟨.unpackXTag, 1, heads1, cells1, []⟩
  have hstep0 : stepCfg (simTM M) y z0 = some z1 := by
    unfold stepCfg
    simp only [simTM, simTable, z0]
    refine mk_step_eq rfl (by simp [z1, moved]) ?_ ?_ rfl
    · funext j; simp only [z1, heads1]; split_ifs <;> rfl
    · funext j i; simp only [z1, cells1]
  have hy_unp : y = [].flatMap (fun b => [true, b]) ++ x.flatMap (fun b => [true, b]) ++ ([false, false] ++ adv) := by
    simp [y, pair, List.append_assoc]
  have htIn1 : HasTape M [] (cells1 (tIn M)) := by
    have : cells1 (tIn M) = fun i => if i = 0 then symMark M else symBlank M := by
      funext i; simp [cells1, tIn, symBlank]
    rw [this]; exact hasTape_empty M
  have hhIn1 : heads1 (tIn M) = (([]: BitString).length : ℤ) + 1 := by simp [heads1]
  obtain ⟨cells2, heads2, hr_unp, htIn2, hhIn2, hoth2⟩ :=
    sim_unpackX M y x [] ([false, false] ++ adv) z1 hy_unp rfl (by simp [z1]) htIn1 hhIn1
  simp only [List.nil_append] at hr_unp htIn2 hhIn2
  let z2 : Config (simTM M) := ⟨.unpackXTag, (2 * x.length : ℤ) + 1, heads2, cells2, []⟩
  have hflatx : ((x.flatMap (fun b => [true, b])).length : ℤ) = 2 * (x.length : ℤ) := by
    rw [flatMap_pair_length]; push_cast; rfl
  have hread_s1 : readInput y z2.inputPos = .digit false := by
    have hy' : y = x.flatMap (fun b => [true, b]) ++ false :: (false :: adv) := by
      simp [y, pair, List.append_assoc]
    rw [hy', show z2.inputPos = ((x.flatMap (fun b => [true, b])).length : ℤ) + 1 by dsimp only [z2]; rw [hflatx]]
    exact readInput_append_cons _ false _
  let z3 : Config (simTM M) := ⟨.unpackSep, (2 * x.length : ℤ) + 2, heads2, cells2, []⟩
  have hstep2 : stepCfg (simTM M) y z2 = some z3 := by
    unfold stepCfg
    simp only [simTM, simTable, z2, hread_s1, moved, stayDirs]
    exact mk_step_eq rfl (by dsimp only [z3]; omega) rfl (cells_unchanged_sim M z2) rfl
  have hread_s2 : readInput y z3.inputPos = .digit false := by
    have hy' : y = (x.flatMap (fun b => [true, b]) ++ [false]) ++ false :: adv := by
      simp [y, pair, List.append_assoc]
    rw [hy', show z3.inputPos = ((x.flatMap (fun b => [true, b]) ++ [false]).length : ℤ) + 1 by
      simp only [z3, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega]
    exact readInput_append_cons _ false _
  let z4 : Config (simTM M) := ⟨.copyAdv, (2 * x.length : ℤ) + 3, heads2, cells2, []⟩
  have hstep3 : stepCfg (simTM M) y z3 = some z4 := by
    unfold stepCfg
    simp only [simTM, simTable, z3, hread_s2, moved, stayDirs]
    exact mk_step_eq rfl (by dsimp only [z4]; omega) rfl (cells_unchanged_sim M z3) rfl
  let pref := x.flatMap (fun b => [true, b]) ++ [false, false]
  have hy_adv : y = pref ++ [] ++ adv := by simp [y, pair, pref]
  have hpref_len : (pref.length : ℤ) = 2 * (x.length : ℤ) + 2 := by
    simp only [pref, List.length_append, List.length_cons, List.length_nil, Nat.cast_add,
      Nat.cast_ofNat]; omega
  have htAdv2 : HasTape M [] (cells2 (tAdv M)) := by
    rw [(hoth2 (tAdv M) (t_ne_in_adv M).symm).1]
    have : z1.cells (tAdv M) = fun i => if i = 0 then symMark M else symBlank M := by
      funext i; simp [z1, cells1, tAdv, symBlank]
    rw [this]; exact hasTape_empty M
  have hhAdv2 : heads2 (tAdv M) = (([]: BitString).length : ℤ) + 1 := by
    rw [(hoth2 (tAdv M) (t_ne_in_adv M).symm).2]; simp [z1, heads1]
  obtain ⟨cells5, heads5, hr_adv, htAdv5, hhAdv5, hoth5⟩ :=
    sim_copyAdv M y adv [] pref z4 hy_adv rfl
      (by simp only [z4, List.append_nil]; omega) htAdv2 hhAdv2
  simp only [List.nil_append, List.append_nil] at hr_adv htAdv5 hhAdv5
  let z5 : Config (simTM M) := ⟨.copyAdv, ((pref ++ adv).length : ℤ) + 1, heads5, cells5, []⟩
  have hread_aft : readInput y z5.inputPos = .afterInput := by
    have : pref ++ adv = y := by simp [y, pair, pref]
    rw [show z5.inputPos = (y.length : ℤ) + 1 by simp [z5, ← this]]
    exact readInput_after y
  let heads6 : Fin (simK M) → ℤ :=
    fun j => moved (heads5 j) (if j = tIn M ∨ j = tAdv M then .back else .stay)
  let z6 : Config (simTM M) := ⟨.rewindInitIn, z5.inputPos, heads6, cells5, []⟩
  have hstep5 : stepCfg (simTM M) y z5 = some z6 := by
    unfold stepCfg
    simp only [simTM, simTable, z5, hread_aft]
    exact mk_step_eq rfl rfl rfl (cells_unchanged_sim M z5) rfl
  have htIn5 : HasTape M x (cells5 (tIn M)) := by
    rw [(hoth5 (tIn M) (t_ne_in_adv M)).1]; exact htIn2
  have hhIn6 : heads6 (tIn M) = (x.length : ℤ) := by
    simp only [heads6, true_or, ite_true, moved]
    rw [(hoth5 (tIn M) (t_ne_in_adv M)).2]; dsimp only [z4]; rw [hhIn2]; omega
  have hr_rewIn := sim_rewindInitIn M y x x.length z6 le_rfl rfl htIn5 hhIn6
  let z7 : Config (simTM M) :=
    ⟨.rewindInitAdv, z5.inputPos, upd heads6 (tIn M) 0, cells5, []⟩
  have hhAdv7 : z7.heads (tAdv M) = (adv.length : ℤ) := by
    simp only [z7, upd_ne _ (t_ne_in_adv M).symm, heads6, or_true, ite_true, moved, hhAdv5]
    omega
  have hr_rewAdv := sim_rewindInitAdv M y adv adv.length z7 le_rfl rfl htAdv5 hhAdv7
  let heads8 := upd (upd heads6 (tIn M) 0) (tAdv M) 0
  have htot : Reaches (simTM M) y
      (1 + 2 * x.length + 1 + 1 + adv.length + 1 + (x.length + 1) + (adv.length + 1))
      z0 ⟨.sim M.init true true, z5.inputPos, heads8, cells5, []⟩ :=
    (((((((Reaches.step hstep0).trans hr_unp).trans (Reaches.step hstep2)).trans
      (Reaches.step hstep3)).trans hr_adv).trans (Reaches.step hstep5)).trans hr_rewIn).trans hr_rewAdv
  have hlen : 1 + 2 * x.length + 1 + 1 + adv.length + 1 + (x.length + 1) + (adv.length + 1) =
      3 * x.length + 2 * adv.length + 6 := by omega
  rw [hlen] at htot
  refine ⟨cells5, heads8, z5.inputPos, htot, htIn5, ?_, htAdv5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [heads8, upd_ne _ (t_ne_in_adv M), upd_self]
  · simp [heads8, upd_self]
  · rw [(hoth5 (tQry M) (t_ne_adv_qry M).symm).1]; dsimp only [z4]
    rw [(hoth2 (tQry M) (t_ne_in_qry M).symm).1]
    have : z1.cells (tQry M) = fun i => if i = 0 then symMark M else symBlank M := by
      funext i; simp [z1, cells1, tQry, symBlank]
    rw [this]; exact hasTape_empty M
  · simp only [heads8, upd_ne _ (t_ne_adv_qry M).symm, upd_ne _ (t_ne_in_qry M).symm, heads6,
      show ¬ (tQry M = tIn M ∨ tQry M = tAdv M) by
        intro h; rcases h with h | h; exact (t_ne_in_qry M).symm h; exact (t_ne_adv_qry M).symm h,
      ite_false, moved]
    rw [(hoth5 (tQry M) (t_ne_adv_qry M).symm).2]; dsimp only [z4]
    rw [(hoth2 (tQry M) (t_ne_in_qry M).symm).2]; simp [z1, heads1]
  · rw [(hoth5 (tAns M) (t_ne_adv_ans M).symm).1]; dsimp only [z4]
    rw [(hoth2 (tAns M) (t_ne_in_ans M).symm).1]
    have : z1.cells (tAns M) = fun i => if i = 0 then symMark M else symBlank M := by
      funext i; simp [z1, cells1, tAns, symBlank]
    rw [this]; exact hasTape_empty M
  · simp only [heads8, upd_ne _ (t_ne_adv_ans M).symm, upd_ne _ (t_ne_in_ans M).symm, heads6,
      show ¬ (tAns M = tIn M ∨ tAns M = tAdv M) by
        intro h; rcases h with h | h; exact (t_ne_in_ans M).symm h; exact (t_ne_adv_ans M).symm h,
      ite_false, moved]
    rw [(hoth5 (tAns M) (t_ne_adv_ans M).symm).2]; dsimp only [z4]
    rw [(hoth2 (tAns M) (t_ne_in_ans M).symm).2]
    simp [z1, heads1, (t_ne_in_ans M).symm, (t_ne_adv_ans M).symm, (t_ne_qry_ans M).symm]
  · intro j
    constructor
    · intro i
      rw [(hoth5 (tWork M j) (t_ne_work_adv M j)).1]; dsimp only [z4]
      rw [(hoth2 (tWork M j) (t_ne_work_in M j)).1]
      simp [z1, cells1, tWork, symBlank]
    · simp only [heads8, upd_ne _ (t_ne_work_adv M j), upd_ne _ (t_ne_work_in M j), heads6,
        show ¬ (tWork M j = tIn M ∨ tWork M j = tAdv M) by
          intro h; rcases h with h | h; exact t_ne_work_in M j h; exact t_ne_work_adv M j h,
        ite_false, moved]
      rw [(hoth5 (tWork M j) (t_ne_work_adv M j)).2]; dsimp only [z4]
      rw [(hoth2 (tWork M j) (t_ne_work_in M j)).2]
      simp [z1, heads1, t_ne_work_in M j, t_ne_work_adv M j, t_ne_work_qry M j]

-- Phase 2: Oracle query subroutine lemmas

lemma cell_ne_mark_of_ne_zero {bs : BitString} {cell : ℤ → Fin (simA M + 1)} {pos : ℤ}
    (ht : HasTape M bs cell) (hne : pos ≠ 0) : cell pos ≠ symMark M := by
  rcases ht with ⟨_, hneg, hmid, hhi⟩
  rcases lt_trichotomy pos 0 with hlt | rfl | hgt
  · rw [hneg pos hlt]; exact sym_ne_03 M
  · exact absurd rfl hne
  · by_cases hle : pos ≤ bs.length
    · have hnat : pos.toNat - 1 < bs.length := by omega
      have hpos : ((pos.toNat - 1 : ℕ) : ℤ) + 1 = pos := by omega
      rw [← hpos, hmid _ hnat]
      exact symBit_ne_mark M _
    · rw [hhi pos (by omega)]; exact sym_ne_03 M

lemma sim_clearAnsRewind_pos (y : BitString) (ans : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (k : ℕ) (z : Config (simTM M)) (ansSide : Bool),
      z.state = .clearAnsRewind q' inSide ansSide →
      HasTape M ans (z.cells (tAns M)) →
      z.heads (tAns M) = (k : ℤ) →
      SideOK (z.heads (tAns M)) ansSide →
      Reaches (simTM M) y (k + 1) z
        ⟨.clearAnsErase q' inSide, z.inputPos, upd z.heads (tAns M) 1, z.cells, z.outRev⟩
  | 0, z, ansSide, hst, htap, hhd, _ => by
    have hc : z.cells (tAns M) (z.heads (tAns M)) = symMark M := by rw [hhd]; exact htap.1
    have hstep : stepCfg (simTM M) y z =
        some ⟨.clearAnsErase q' inSide, z.inputPos, upd z.heads (tAns M) 1, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAns M) .forward
      simpa [hhd, moved] using this
    exact Reaches.step hstep
  | k + 1, z, ansSide, hst, htap, hhd, hside => by
    have hst_true : ansSide = true := hside.2 (by omega)
    subst hst_true
    have hne : z.cells (tAns M) (z.heads (tAns M)) ≠ symMark M :=
      cell_ne_mark_of_ne_zero M htap (by omega)
    let z1 : Config (simTM M) :=
      ⟨.clearAnsRewind q' inSide true, z.inputPos, upd z.heads (tAns M) (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne, ite_true]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAns M) .back
      simpa [hhd, moved] using this
    have ih := sim_clearAnsRewind_pos y ans q' inSide k z1 true rfl htap (by simp [z1, upd_self])
      ⟨by intro h; simp [z1, upd_self] at h; omega, fun _ => rfl⟩
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    simpa [z1, upd_idem] using htot

lemma sim_clearAnsRewind_neg (y : BitString) (ans : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (k : ℕ) (z : Config (simTM M)) (ansSide : Bool),
      z.state = .clearAnsRewind q' inSide ansSide →
      HasTape M ans (z.cells (tAns M)) →
      z.heads (tAns M) = -(k : ℤ) →
      SideOK (z.heads (tAns M)) ansSide →
      Reaches (simTM M) y (k + 1) z
        ⟨.clearAnsErase q' inSide, z.inputPos, upd z.heads (tAns M) 1, z.cells, z.outRev⟩
  | 0, z, ansSide, hst, htap, hhd, hside => by
    exact sim_clearAnsRewind_pos M y ans q' inSide 0 z ansSide hst htap (by simpa using hhd) hside
  | k + 1, z, ansSide, hst, htap, hhd, hside => by
    have hst_false : ansSide = false := hside.1 (by omega)
    subst hst_false
    have hne : z.cells (tAns M) (z.heads (tAns M)) ≠ symMark M :=
      cell_ne_mark_of_ne_zero M htap (by omega)
    let z1 : Config (simTM M) :=
      ⟨.clearAnsRewind q' inSide false, z.inputPos, upd z.heads (tAns M) (-(k : ℤ)), z.cells, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne, Bool.false_eq_true, ite_false]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAns M) .forward
      have hmv : moved (z.heads (tAns M)) .forward = -(k : ℤ) := by rw [hhd]; dsimp only [moved]; omega
      simpa [hmv] using this
    have ih := sim_clearAnsRewind_neg y ans q' inSide k z1 false rfl htap (by simp [z1, upd_self])
      ⟨fun _ => rfl, by intro h; simp [z1, upd_self] at h; omega⟩
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    simpa [z1, upd_idem] using htot

lemma sim_clearAnsRewind (y : BitString) (ans : BitString) (q' : M.Q) (inSide ansSide : Bool)
    (z : Config (simTM M))
    (hst : z.state = .clearAnsRewind q' inSide ansSide)
    (htap : HasTape M ans (z.cells (tAns M)))
    (hside : SideOK (z.heads (tAns M)) ansSide) :
    Reaches (simTM M) y ((z.heads (tAns M)).natAbs + 1) z
      ⟨.clearAnsErase q' inSide, z.inputPos, upd z.heads (tAns M) 1, z.cells, z.outRev⟩ := by
  by_cases hnonneg : 0 ≤ z.heads (tAns M)
  · have heq : z.heads (tAns M) = ((z.heads (tAns M)).natAbs : ℤ) := by omega
    exact sim_clearAnsRewind_pos M y ans q' inSide (z.heads (tAns M)).natAbs z ansSide hst htap heq hside
  · have heq : z.heads (tAns M) = -((z.heads (tAns M)).natAbs : ℤ) := by omega
    exact sim_clearAnsRewind_neg M y ans q' inSide (z.heads (tAns M)).natAbs z ansSide hst htap heq hside

def HasTapeTail (bs : BitString) (k : ℕ) (cell : ℤ → Fin (simA M + 1)) : Prop :=
  cell 0 = symMark M ∧
  (∀ i : ℤ, i < 0 → cell i = symBlank M) ∧
  (∀ i : ℕ, i < k → cell ((i : ℤ) + 1) = symBlank M) ∧
  (∀ (i : ℕ) (hi : i < bs.length), k ≤ i → cell ((i : ℤ) + 1) = symBit M bs[i]) ∧
  (∀ i : ℤ, (bs.length : ℤ) < i → cell i = symBlank M)

lemma hasTape_to_tail {bs : BitString} {cell : ℤ → Fin (simA M + 1)} (ht : HasTape M bs cell) :
    HasTapeTail M bs 0 cell :=
  ⟨ht.1, ht.2.1, fun _ hi => by omega, fun i hi _ => ht.2.2.1 i hi, ht.2.2.2⟩

lemma tail_full_to_empty {bs : BitString} {cell : ℤ → Fin (simA M + 1)}
    (ht : HasTapeTail M bs bs.length cell) : HasTape M [] cell := by
  rcases ht with ⟨h0, hneg, hpre, _, hhi⟩
  refine ⟨h0, hneg, fun i hi => by simp at hi, fun i hi => ?_⟩
  simp only [List.length_nil, Nat.cast_zero] at hi
  by_cases hle : i ≤ bs.length
  · have hnat : i.toNat - 1 < bs.length := by omega
    have hpos : ((i.toNat - 1 : ℕ) : ℤ) + 1 = i := by omega
    rw [← hpos]; exact hpre _ hnat
  · exact hhi i (by omega)

lemma sim_clearAnsErase (y : BitString) (ans : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (rem k : ℕ) (z : Config (simTM M)),
      k + rem = ans.length →
      z.state = .clearAnsErase q' inSide →
      HasTapeTail M ans k (z.cells (tAns M)) →
      z.heads (tAns M) = (k : ℤ) + 1 →
      ∃ cell',
        Reaches (simTM M) y (rem + 1) z
          ⟨.clearAnsBack q' inSide, z.inputPos,
            upd z.heads (tAns M) (ans.length : ℤ),
            upd z.cells (tAns M) cell', z.outRev⟩ ∧
        HasTape M [] cell'
  | 0, k, z, hlen, hst, htail, hhd => by
    have hk : k = ans.length := by omega
    subst hk
    have hc : z.cells (tAns M) (z.heads (tAns M)) = symBlank M := by
      rw [hhd]; exact htail.2.2.2.2 _ (by omega)
    have hstep : stepCfg (simTM M) y z =
        some ⟨.clearAnsBack q' inSide, z.inputPos,
          upd z.heads (tAns M) (ans.length : ℤ),
          upd z.cells (tAns M) (z.cells (tAns M)), z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · have := heads_update_one_sim M z (tAns M) .back
        simpa [hhd, moved] using this
      · rw [upd_eq_self]; exact cells_unchanged_sim M z
    exact ⟨z.cells (tAns M), Reaches.step hstep, tail_full_to_empty M htail⟩
  | rem + 1, k, z, hlen, hst, htail, hhd => by
    have hklt : k < ans.length := by omega
    have hc : z.cells (tAns M) (z.heads (tAns M)) = symBit M ans[k] := by
      rw [hhd]; exact htail.2.2.2.1 k hklt le_rfl
    have hne : z.cells (tAns M) (z.heads (tAns M)) ≠ symBlank M := by
      rw [hc]; exact symBit_ne_blank M _
    let cell1 := fun i => if i = (k : ℤ) + 1 then symBlank M else z.cells (tAns M) i
    let z1 : Config (simTM M) :=
      ⟨.clearAnsErase q' inSide, z.inputPos,
        upd z.heads (tAns M) (((k + 1 : ℕ) : ℤ) + 1),
        upd z.cells (tAns M) cell1, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · have := heads_update_one_sim M z (tAns M) .forward
        have hmv : moved (z.heads (tAns M)) .forward = ((k + 1 : ℕ) : ℤ) + 1 := by
          rw [hhd]; dsimp only [moved]; omega
        dsimp only [z1]; rw [this, hmv]
      · have := cells_update_one_sim M z (tAns M) (symBlank M)
        simpa [cell1, hhd] using this
    have htail1 : HasTapeTail M ans (k + 1) (z1.cells (tAns M)) := by
      simp only [z1, upd_self]
      rcases htail with ⟨h0, hneg, hpre, hmid, hhi⟩
      refine ⟨by dsimp [cell1]; rw [if_neg (by omega)]; exact h0,
        fun i hi => by dsimp [cell1]; rw [if_neg (by omega)]; exact hneg i hi,
        fun i hi => by
          dsimp [cell1]
          by_cases heq : i = k
          · subst heq; rw [if_pos rfl]
          · rw [if_neg (by omega)]; exact hpre i (by omega),
        fun i hi hki => by
          dsimp [cell1]; rw [if_neg (by omega)]; exact hmid i hi (by omega),
        fun i hi => by dsimp [cell1]; rw [if_neg (by omega)]; exact hhi i hi⟩
    obtain ⟨cell', hreach, hemp⟩ :=
      sim_clearAnsErase y ans q' inSide rem (k + 1) z1 (by omega) rfl htail1 (by simp [z1, upd_self])
    refine ⟨cell', ?_, hemp⟩
    have htot := (Reaches.step hstep).trans hreach
    have hlen' : 1 + (rem + 1) = rem + 1 + 1 := by omega
    rw [hlen'] at htot
    simpa [z1, upd_idem] using htot

lemma sim_clearAnsBack (y : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (k : ℕ) (z : Config (simTM M)),
      z.state = .clearAnsBack q' inSide →
      HasTape M [] (z.cells (tAns M)) →
      z.heads (tAns M) = (k : ℤ) →
      Reaches (simTM M) y (k + 1) z
        ⟨.scanQry q' inSide true, z.inputPos,
          upd (upd (upd z.heads (tAns M) 0) (tQry M) (z.heads (tQry M) - 1))
            (tAdv M) (z.heads (tAdv M) + 1),
          z.cells, z.outRev⟩
  | 0, z, hst, htap, hhd => by
    have hc : z.cells (tAns M) (z.heads (tAns M)) = symMark M := by rw [hhd]; exact htap.1
    have hstep : stepCfg (simTM M) y z =
        some ⟨.scanQry q' inSide true, z.inputPos,
          upd (upd (upd z.heads (tAns M) 0) (tQry M) (z.heads (tQry M) - 1))
            (tAdv M) (z.heads (tAdv M) + 1),
          z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      funext j
      by_cases hj1 : j = tAdv M
      · subst hj1; simp [upd_eq_ite, t_ne_adv_qry M, moved]
      · by_cases hj2 : j = tQry M
        · subst hj2; simp [upd_eq_ite, hj1, moved]
        · by_cases hj3 : j = tAns M
          · subst hj3; simp [upd_eq_ite, hj1, hj2, hhd, moved]
          · simp [upd_eq_ite, hj1, hj2, hj3, moved]
    exact Reaches.step hstep
  | k + 1, z, hst, htap, hhd => by
    have hne : z.cells (tAns M) (z.heads (tAns M)) ≠ symMark M :=
      cell_ne_mark_of_ne_zero M htap (by omega)
    let z1 : Config (simTM M) :=
      ⟨.clearAnsBack q' inSide, z.inputPos, upd z.heads (tAns M) (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAns M) .back
      simpa [hhd, moved] using this
    have ih := sim_clearAnsBack y q' inSide k z1 rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    simpa [z1, upd_idem, upd_ne _ (t_ne_qry_ans M), upd_ne _ (t_ne_adv_ans M)] using htot

lemma sim_skipBlock (y : BitString) (adv : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (bs pref suff : BitString) (z : Config (simTM M)),
      adv = pref ++ encodeBlock bs ++ suff →
      z.state = .skipBlockTag q' inSide →
      HasTape M adv (z.cells (tAdv M)) →
      z.heads (tAdv M) = (pref.length : ℤ) + 1 →
      Reaches (simTM M) y (2 * bs.length + 1) z
        ⟨.scanQry q' inSide true, z.inputPos,
          upd z.heads (tAdv M) (((pref ++ encodeBlock bs).length : ℤ) + 1),
          z.cells, z.outRev⟩
  | [], pref, suff, z, hadv, hst, htap, hhd => by
    have hlt : pref.length < adv.length := by rw [hadv]; simp [encodeBlock]
    have hbit : adv[pref.length] = false := by simp [hadv, encodeBlock]
    have hc : z.cells (tAdv M) (z.heads (tAdv M)) = sym0 M := by
      rw [hhd, htap.2.2.1 pref.length hlt, hbit]; rfl
    have hstep : stepCfg (simTM M) y z =
        some ⟨.scanQry q' inSide true, z.inputPos,
          upd z.heads (tAdv M) (((pref ++ encodeBlock []).length : ℤ) + 1),
          z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, if_neg (sym_ne_12 M), ite_true]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAdv M) .forward
      have hmv : moved (z.heads (tAdv M)) .forward = ((pref ++ encodeBlock []).length : ℤ) + 1 := by
        rw [hhd]; simp [moved, encodeBlock]
      simpa [hmv] using this
    simpa using Reaches.step hstep
  | b :: bs, pref, suff, z, hadv, hst, htap, hhd => by
    have hadv' : adv = pref ++ true :: b :: (encodeBlock bs ++ suff) := by
      simpa [encodeBlock, List.flatMap_cons, List.append_assoc] using hadv
    have hlt1 : pref.length < adv.length := by rw [hadv']; simp
    have hbit1 : adv[pref.length] = true := by simp [hadv']
    have hc1 : z.cells (tAdv M) (z.heads (tAdv M)) = sym1 M := by
      rw [hhd, htap.2.2.1 pref.length hlt1, hbit1]; rfl
    let z1 : Config (simTM M) :=
      ⟨.skipBlockBit q' inSide, z.inputPos,
        upd z.heads (tAdv M) ((pref.length : ℤ) + 2), z.cells, z.outRev⟩
    have hstep1 : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc1, ite_true]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAdv M) .forward
      simpa [hhd, moved, add_assoc] using this
    let z2 : Config (simTM M) :=
      ⟨.skipBlockTag q' inSide, z.inputPos,
        upd z.heads (tAdv M) (((pref ++ [true, b]).length : ℤ) + 1), z.cells, z.outRev⟩
    have hstep2 : stepCfg (simTM M) y z1 = some z2 := by
      unfold stepCfg
      simp only [simTM, simTable, z1]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z1) rfl
      have := heads_update_one_sim M z1 (tAdv M) .forward
      have hmv : moved (z1.heads (tAdv M)) .forward = ((pref ++ [true, b]).length : ℤ) + 1 := by
        simp [z1, upd_self, moved]
      dsimp only [z2]; rw [this, hmv]; simp [z1, upd_idem]
    have hadv2 : adv = (pref ++ [true, b]) ++ encodeBlock bs ++ suff := by
      simpa [List.append_assoc] using hadv'
    have ih := sim_skipBlock y adv q' inSide bs (pref ++ [true, b]) suff z2 hadv2 rfl htap (by simp [z2, upd_self])
    have htot := ((Reaches.step hstep1).trans (Reaches.step hstep2)).trans ih
    have hlen : 1 + 1 + (2 * bs.length + 1) = 2 * (b :: bs).length + 1 := by simp; omega
    have hpos : ((pref ++ [true, b] ++ encodeBlock bs).length : ℤ) + 1 =
        ((pref ++ encodeBlock (b :: bs)).length : ℤ) + 1 := by
      simp [encodeBlock, List.flatMap_cons]
    rw [hlen, hpos] at htot
    simpa [z2, upd_idem] using htot

lemma sim_copyAns (y : BitString) (adv : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (bs acc pref suff : BitString) (z : Config (simTM M)),
      adv = pref ++ encodeBlock bs ++ suff →
      z.state = .copyAnsTag q' inSide →
      HasTape M adv (z.cells (tAdv M)) →
      z.heads (tAdv M) = (pref.length : ℤ) + 1 →
      HasTape M acc (z.cells (tAns M)) →
      z.heads (tAns M) = (acc.length : ℤ) + 1 →
      ∃ cellAns',
        Reaches (simTM M) y (2 * bs.length + 1) z
          ⟨.rewindAns q' inSide, z.inputPos,
            upd (upd z.heads (tAdv M) ((pref.length + 2 * bs.length : ℤ) + 1))
              (tAns M) ((acc ++ bs).length : ℤ),
            upd z.cells (tAns M) cellAns', z.outRev⟩ ∧
        HasTape M (acc ++ bs) cellAns'
  | [], acc, pref, suff, z, hadv, hst, htapAdv, hhdAdv, htapAns, hhdAns => by
    have hlt : pref.length < adv.length := by rw [hadv]; simp [encodeBlock]
    have hbit : adv[pref.length] = false := by simp [hadv, encodeBlock]
    have hc : z.cells (tAdv M) (z.heads (tAdv M)) = sym0 M := by
      rw [hhdAdv, htapAdv.2.2.1 pref.length hlt, hbit]; rfl
    have hstep : stepCfg (simTM M) y z =
        some ⟨.rewindAns q' inSide, z.inputPos,
          upd (upd z.heads (tAdv M) ((pref.length + 2 * 0 : ℤ) + 1))
            (tAns M) ((acc ++ []).length : ℤ),
          upd z.cells (tAns M) (z.cells (tAns M)), z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, if_neg (sym_ne_12 M), ite_true]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · have := heads_update_one_sim M z (tAns M) .back
        rw [this]
        funext j
        by_cases hj : j = tAns M
        · subst hj; simp [upd_eq_ite, hhdAns, moved]
        · by_cases hj2 : j = tAdv M
          · subst hj2; simp [upd_eq_ite, hj, hhdAdv]
          · simp [upd_eq_ite, hj, hj2]
      · rw [upd_eq_self]; exact cells_unchanged_sim M z
    exact ⟨z.cells (tAns M), by simpa using Reaches.step hstep, by simpa using htapAns⟩
  | b :: bs, acc, pref, suff, z, hadv, hst, htapAdv, hhdAdv, htapAns, hhdAns => by
    have hadv' : adv = pref ++ true :: b :: (encodeBlock bs ++ suff) := by
      simpa [encodeBlock, List.flatMap_cons, List.append_assoc] using hadv
    have hlt1 : pref.length < adv.length := by rw [hadv']; simp
    have hbit1 : adv[pref.length] = true := by simp [hadv']
    have hc1 : z.cells (tAdv M) (z.heads (tAdv M)) = sym1 M := by
      rw [hhdAdv, htapAdv.2.2.1 pref.length hlt1, hbit1]; rfl
    let z1 : Config (simTM M) :=
      ⟨.copyAnsBit q' inSide, z.inputPos,
        upd z.heads (tAdv M) ((pref.length : ℤ) + 2), z.cells, z.outRev⟩
    have hstep1 : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc1, ite_true]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAdv M) .forward
      simpa [hhdAdv, moved, add_assoc] using this
    have hlt2 : pref.length + 1 < adv.length := by rw [hadv']; simp
    have hbit2 : adv[pref.length + 1] = b := by
      have : adv = (pref ++ [true]) ++ b :: (encodeBlock bs ++ suff) := by
        simpa [List.append_assoc] using hadv'
      simp [this]
    have hc2 : z1.cells (tAdv M) (z1.heads (tAdv M)) = symBit M b := by
      have hpos2 : z1.heads (tAdv M) = ((pref.length + 1 : ℕ) : ℤ) + 1 := by simp [z1, upd_self, moved]; omega
      rw [hpos2]; simpa [z1, hbit2] using htapAdv.2.2.1 (pref.length + 1) hlt2
    let cellAns2 := fun i => if i = (acc.length : ℤ) + 1 then symBit M b else z.cells (tAns M) i
    let heads2 := upd (upd z.heads (tAdv M) (((pref ++ [true, b]).length : ℤ) + 1))
      (tAns M) (((acc ++ [b]).length : ℤ) + 1)
    let z2 : Config (simTM M) :=
      ⟨.copyAnsTag q' inSide, z.inputPos, heads2, upd z.cells (tAns M) cellAns2, z.outRev⟩
    have hstep2 : stepCfg (simTM M) y z1 = some z2 := by
      unfold stepCfg
      simp only [simTM, simTable, z1]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · funext j
        dsimp only [z2, z1]
        by_cases hj1 : j = tAns M
        · subst hj1
          simp only [heads2, upd_self, upd_ne _ (t_ne_adv_ans M).symm, hhdAns,
            true_or, ite_true, moved, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        · by_cases hj2 : j = tAdv M
          · subst hj2
            simp only [heads2, upd_ne _ hj1, upd_self, or_true, ite_true, moved,
              List.length_append, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_ofNat]
            omega
          · simp [heads2, upd_eq_ite, hj1, hj2, moved]
      · dsimp only [z2]
        have hstep_c := cells_update_one_sim M z1 (tAns M) (z1.cells (tAdv M) (z1.heads (tAdv M)))
        change (fun j i => if i = z1.heads j then upd (fun j => z1.cells j (z1.heads j)) (tAns M)
            (z1.cells (tAdv M) (z1.heads (tAdv M))) j else z1.cells j i) = upd z.cells (tAns M) cellAns2
        rw [hstep_c, hc2]
        dsimp only [z1]
        congr 1; funext i
        simp only [cellAns2, upd_ne _ (t_ne_adv_ans M).symm, hhdAns]
    have hadv2 : adv = (pref ++ [true, b]) ++ encodeBlock bs ++ suff := by
      simpa [List.append_assoc] using hadv'
    have htapAdv2 : HasTape M adv (z2.cells (tAdv M)) := by
      simp [z2, upd_ne _ (t_ne_adv_ans M), htapAdv]
    have hhdAdv2 : z2.heads (tAdv M) = ((pref ++ [true, b]).length : ℤ) + 1 := by
      simp [z2, heads2, upd_ne _ (t_ne_adv_ans M), upd_self]
    have htapAns2 : HasTape M (acc ++ [b]) (z2.cells (tAns M)) := by
      simp only [z2, upd_self]
      exact hasTape_append_bit M htapAns b
    have hhdAns2 : z2.heads (tAns M) = ((acc ++ [b]).length : ℤ) + 1 := by
      simp [z2, heads2, upd_self]
    obtain ⟨cellAns', hreach, htap'⟩ :=
      sim_copyAns y adv q' inSide bs (acc ++ [b]) (pref ++ [true, b]) suff z2
        hadv2 rfl htapAdv2 hhdAdv2 htapAns2 hhdAns2
    refine ⟨cellAns', ?_, by simpa [List.append_assoc] using htap'⟩
    have htot := ((Reaches.step hstep1).trans (Reaches.step hstep2)).trans hreach
    have hlen : 1 + 1 + (2 * bs.length + 1) = 2 * (b :: bs).length + 1 := by simp; omega
    rw [hlen] at htot
    dsimp only [z2] at htot
    convert htot using 2
    · funext j
      by_cases hj1 : j = tAns M
      · subst hj1; simp [upd_eq_ite, List.length_append]
      · by_cases hj2 : j = tAdv M
        · subst hj2; simp [upd_eq_ite, hj1, List.length_append]; omega
        · simp [heads2, upd_eq_ite, hj1, hj2]
    · rw [upd_idem]

lemma sim_rewindAns (y : BitString) (ans : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (k : ℕ) (z : Config (simTM M)),
      k ≤ ans.length →
      z.state = .rewindAns q' inSide →
      HasTape M ans (z.cells (tAns M)) →
      z.heads (tAns M) = (k : ℤ) →
      Reaches (simTM M) y (k + 1) z
        ⟨.rewindAdv q' inSide, z.inputPos, upd z.heads (tAns M) 0, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells (tAns M) (z.heads (tAns M)) = symMark M := by rw [hhd]; exact htap.1
    have hstep : stepCfg (simTM M) y z =
        some ⟨.rewindAdv q' inSide, z.inputPos, upd z.heads (tAns M) 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true, stayDirs]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      funext j
      by_cases hj : j = tAns M
      · subst hj; simp [upd_eq_ite, moved, hhd]
      · simp [upd_eq_ite, hj, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells (tAns M) (z.heads (tAns M)) ≠ symMark M :=
      cell_ne_mark_of_ne_zero M htap (by omega)
    let z1 : Config (simTM M) :=
      ⟨.rewindAns q' inSide, z.inputPos, upd z.heads (tAns M) (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAns M) .back
      simpa [hhd, moved] using this
    have ih := sim_rewindAns y ans q' inSide k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    simpa [z1, upd_idem] using htot

lemma sim_rewindAdv (y : BitString) (adv : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (k : ℕ) (z : Config (simTM M)),
      z.state = .rewindAdv q' inSide →
      HasTape M adv (z.cells (tAdv M)) →
      z.heads (tAdv M) = (k : ℤ) →
      Reaches (simTM M) y (k + 1) z
        ⟨.sim q' inSide true, z.inputPos, upd z.heads (tAdv M) 0, z.cells, z.outRev⟩
  | 0, z, hst, htap, hhd => by
    have hc : z.cells (tAdv M) (z.heads (tAdv M)) = symMark M := by rw [hhd]; exact htap.1
    have hstep : stepCfg (simTM M) y z =
        some ⟨.sim q' inSide true, z.inputPos, upd z.heads (tAdv M) 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true, stayDirs]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      funext j
      by_cases hj : j = tAdv M
      · subst hj; simp [upd_eq_ite, moved, hhd]
      · simp [upd_eq_ite, hj, moved]
    exact Reaches.step hstep
  | k + 1, z, hst, htap, hhd => by
    have hne : z.cells (tAdv M) (z.heads (tAdv M)) ≠ symMark M :=
      cell_ne_mark_of_ne_zero M htap (by omega)
    let z1 : Config (simTM M) :=
      ⟨.rewindAdv q' inSide, z.inputPos, upd z.heads (tAdv M) (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      have := heads_update_one_sim M z (tAdv M) .back
      simpa [hhd, moved] using this
    have ih := sim_rewindAdv y adv q' inSide k z1 rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    simpa [z1, upd_idem] using htot

lemma sim_scanQry_false (y : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (q : BitString) (z : Config (simTM M)),
      z.state = .scanQry q' inSide false →
      HasTape M q (z.cells (tQry M)) →
      z.heads (tQry M) = (q.length : ℤ) →
      ∃ cellQry',
        Reaches (simTM M) y (q.length + 1) z
          ⟨.rewindAdv q' inSide, z.inputPos,
            upd z.heads (tQry M) 1,
            upd z.cells (tQry M) cellQry', z.outRev⟩ ∧
        HasTape M [] cellQry' := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro z hst htap hhd
    have hc : z.cells (tQry M) (z.heads (tQry M)) = symMark M := by
      simp only [List.length_nil, Nat.cast_zero] at hhd; rw [hhd]; exact htap.1
    have hstep : stepCfg (simTM M) y z =
        some ⟨.rewindAdv q' inSide, z.inputPos,
          upd z.heads (tQry M) 1,
          upd z.cells (tQry M) (z.cells (tQry M)), z.outRev⟩ := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true, Bool.false_eq_true, ite_false]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · have := heads_update_one_sim M z (tQry M) .forward
        simp only [List.length_nil, Nat.cast_zero] at hhd
        simpa [hhd, moved] using this
      · rw [upd_eq_self]; exact cells_unchanged_sim M z
    exact ⟨z.cells (tQry M), by simpa using Reaches.step hstep, htap⟩
  | append_singleton q0 b ih =>
    intro z hst htap hhd
    have hpos : z.heads (tQry M) = (q0.length : ℤ) + 1 := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hhd
      exact hhd
    have hlt : q0.length < (q0 ++ [b]).length := by simp
    have hc : z.cells (tQry M) (z.heads (tQry M)) = symBit M b := by
      rw [hpos]; simpa using htap.2.2.1 q0.length hlt
    let cell1 := fun i => if i = (q0.length : ℤ) + 1 then symBlank M else z.cells (tQry M) i
    let z1 : Config (simTM M) :=
      ⟨.scanQry q' inSide false, z.inputPos,
        upd z.heads (tQry M) (q0.length : ℤ),
        upd z.cells (tQry M) cell1, z.outRev⟩
    have hstep : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      cases b with
      | false =>
        simp only [symBit, Bool.false_eq_true, ite_false] at hc
        simp only [simTM, simTable, hst, hc, if_neg (sym_ne_13 M), ite_true]
        refine mk_step_eq rfl rfl ?_ ?_ rfl
        · have := heads_update_one_sim M z (tQry M) .back
          simpa [hpos, moved] using this
        · have := cells_update_one_sim M z (tQry M) (symBlank M)
          simpa [cell1, hpos] using this
      | true =>
        simp only [symBit, ite_true] at hc
        simp only [simTM, simTable, hst, hc, if_neg (sym_ne_23 M),
          if_neg (sym_ne_12 M).symm, ite_true, Bool.false_eq_true, ite_false]
        refine mk_step_eq rfl rfl ?_ ?_ rfl
        · have := heads_update_one_sim M z (tQry M) .back
          simpa [hpos, moved] using this
        · have := cells_update_one_sim M z (tQry M) (symBlank M)
          simpa [cell1, hpos] using this
    have htap1 : HasTape M q0 (z1.cells (tQry M)) := by
      simp only [z1, upd_self]
      exact hasTape_pop_bit M htap
    obtain ⟨cellQry', hreach, hemp⟩ := ih z1 rfl htap1 (by simp [z1, upd_self])
    refine ⟨cellQry', ?_, hemp⟩
    have htot := (Reaches.step hstep).trans hreach
    have hlen : 1 + (q0.length + 1) = (q0 ++ [b]).length + 1 := by simp; omega
    rw [hlen] at htot
    simpa [z1, upd_idem] using htot

noncomputable def prefixBlocks (m : ℕ) : BitString :=
  (List.range m).flatMap fun i => encodeBlock (Nat.bits (latinSquareCount i))

noncomputable def suffixBlocks (T m : ℕ) : BitString :=
  ((List.range (T + 1)).drop m).flatMap fun i => encodeBlock (Nat.bits (latinSquareCount i))

lemma advTable_split (p : Polynomial ℕ) (n m : ℕ) (hm : m ≤ p.eval n) :
    advTable p n =
      prefixBlocks m ++ encodeBlock (Nat.bits (latinSquareCount m)) ++
        suffixBlocks (p.eval n) (m + 1) := by
  unfold advTable prefixBlocks suffixBlocks
  have h1 : List.range (p.eval n + 1) =
      List.range m ++ m :: (List.range (p.eval n + 1)).drop (m + 1) := by
    have htake : (List.range (p.eval n + 1)).take m = List.range m := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; simp
    have hdrop : (List.range (p.eval n + 1)).drop m =
        m :: (List.range (p.eval n + 1)).drop (m + 1) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      cases i with
      | zero => simp
      | succ i => simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_range]; omega
    conv_lhs => rw [← List.take_append_drop m (List.range (p.eval n + 1)), htake, hdrop]
  conv_lhs => rw [h1]
  simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]

lemma prefixBlocks_succ (m : ℕ) :
    prefixBlocks (m + 1) = prefixBlocks m ++ encodeBlock (Nat.bits (latinSquareCount m)) := by
  unfold prefixBlocks
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

lemma prefixBlocks_length_le (p : Polynomial ℕ) (n m : ℕ) (hm : m ≤ p.eval n) :
    (prefixBlocks m).length ≤ (advTable p n).length := by
  rw [advTable_split p n m hm]
  simp only [List.length_append]; omega

lemma sim_scanQry_true (p : Polynomial ℕ) (n : ℕ) (y : BitString) (q' : M.Q) (inSide : Bool) :
    ∀ (q : BitString) (m : ℕ) (z : Config (simTM M)),
      m + q.length ≤ p.eval n →
      z.state = .scanQry q' inSide true →
      HasTape M q (z.cells (tQry M)) →
      z.heads (tQry M) = (q.length : ℤ) →
      HasTape M (advTable p n) (z.cells (tAdv M)) →
      z.heads (tAdv M) = ((prefixBlocks m).length : ℤ) + 1 →
      HasTape M [] (z.cells (tAns M)) →
      z.heads (tAns M) = 0 →
      ∃ (steps : ℕ) (cellQry' cellAns' : ℤ → Fin (simA M + 1)),
        steps ≤ 2 * q.length + ((advTable p n).length - (prefixBlocks m).length) +
          (advTable p n).length +
          3 * (Nat.bits (latinSquareCount (m + q.length))).length + 10 ∧
        Reaches (simTM M) y steps z
          ⟨.sim q' inSide true, z.inputPos,
            upd (upd (upd z.heads (tQry M) 1) (tAns M) 0) (tAdv M) 0,
            upd (upd z.cells (tQry M) cellQry') (tAns M) cellAns',
            z.outRev⟩ ∧
        HasTape M [] cellQry' ∧
        HasTape M (if q.all (· = true) then Nat.bits (latinSquareCount (m + q.length)) else []) cellAns' := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro m z hm hst htapQ hhdQ htapAdv hhdAdv htapAns hhdAns
    have hc : z.cells (tQry M) (z.heads (tQry M)) = symMark M := by
      simp only [List.length_nil, Nat.cast_zero] at hhdQ; rw [hhdQ]; exact htapQ.1
    let heads1 := upd (upd z.heads (tQry M) 1) (tAns M) 1
    let z1 : Config (simTM M) := ⟨.copyAnsTag q' inSide, z.inputPos, heads1, z.cells, z.outRev⟩
    have hstep1 : stepCfg (simTM M) y z = some z1 := by
      unfold stepCfg
      simp only [simTM, simTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ (cells_unchanged_sim M z) rfl
      funext j
      dsimp only [z1]
      by_cases hj1 : j = tAns M
      · subst hj1; simp [heads1, upd_eq_ite, hhdAns, moved]
      · by_cases hj2 : j = tQry M
        · subst hj2
          simp only [List.length_nil, Nat.cast_zero] at hhdQ
          simp [heads1, upd_eq_ite, hj1, hhdQ, moved]
        · simp [heads1, upd_eq_ite, hj1, hj2, moved]
    have hsplit := advTable_split p n m (by simpa using hm)
    let bs := Nat.bits (latinSquareCount m)
    obtain ⟨cellAns', hr_copy, htapAns'⟩ :=
      sim_copyAns M y (advTable p n) q' inSide bs [] (prefixBlocks m) (suffixBlocks (p.eval n) (m + 1))
        z1 hsplit rfl htapAdv (by simp [z1, heads1, upd_ne _ (t_ne_adv_ans M),
          upd_ne _ (t_ne_adv_qry M), hhdAdv]) htapAns (by simp [z1, heads1, upd_self])
    simp only [List.nil_append] at hr_copy htapAns'
    let z2 : Config (simTM M) :=
      ⟨.rewindAns q' inSide, z.inputPos,
        upd (upd heads1 (tAdv M) (((prefixBlocks m).length + 2 * bs.length : ℤ) + 1))
          (tAns M) (bs.length : ℤ),
        upd z.cells (tAns M) cellAns', z.outRev⟩
    have hr_rewAns := sim_rewindAns M y bs q' inSide bs.length z2 le_rfl rfl
      (by simp [z2, upd_self, htapAns']) (by simp [z2, upd_self])
    let z3 : Config (simTM M) :=
      ⟨.rewindAdv q' inSide, z.inputPos, upd z2.heads (tAns M) 0, z2.cells, z.outRev⟩
    have hadvPos : z3.heads (tAdv M) = (((prefixBlocks m).length + 2 * bs.length + 1 : ℕ) : ℤ) := by
      simp [z3, z2, upd_ne _ (t_ne_adv_ans M), upd_self]
    have hr_rewAdv := sim_rewindAdv M y (advTable p n) q' inSide
      ((prefixBlocks m).length + 2 * bs.length + 1) z3 rfl
      (by simp [z3, z2, upd_ne _ (t_ne_adv_ans M), htapAdv]) hadvPos
    have htot := (((Reaches.step hstep1).trans hr_copy).trans hr_rewAns).trans hr_rewAdv
    have hlen_bound : (prefixBlocks m).length + 2 * bs.length + 1 ≤ (advTable p n).length := by
      rw [hsplit]
      simp only [List.length_append, encodeBlock_length, bs]
      omega
    have hpre_le := prefixBlocks_length_le p n m (by simpa using hm)
    refine ⟨1 + (2 * bs.length + 1) + (bs.length + 1) + ((prefixBlocks m).length + 2 * bs.length + 1 + 1),
      z.cells (tQry M), cellAns', ?_, ?_, htapQ, by simpa [bs] using htapAns'⟩
    · simp only [List.length_nil, Nat.add_zero]
      dsimp only [bs] at hlen_bound ⊢
      omega
    · convert htot using 2
      · simp only [z3, z2, heads1]
        funext j
        by_cases hj1 : j = tAdv M
        · subst hj1; simp [upd]
        · by_cases hj2 : j = tAns M
          · subst hj2; simp [upd_eq_ite, hj1, moved]
          · by_cases hj3 : j = tQry M
            · subst hj3; simp [upd_eq_ite, hj1, hj2]
            · simp [upd_eq_ite, hj1, hj2, hj3, moved]
      · simp only [z3, z2]
        funext j
        by_cases hj1 : j = tAns M
        · subst hj1; simp [upd]
        · by_cases hj2 : j = tQry M
          · subst hj2; simp [upd_eq_ite, hj1, moved]
          · simp [upd_eq_ite, hj1, hj2]
  | append_singleton q0 b ih =>
    intro m z hm hst htapQ hhdQ htapAdv hhdAdv htapAns hhdAns
    have hpos : z.heads (tQry M) = (q0.length : ℤ) + 1 := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hhdQ
      exact hhdQ
    have hlt : q0.length < (q0 ++ [b]).length := by simp
    have hc : z.cells (tQry M) (z.heads (tQry M)) = symBit M b := by
      rw [hpos]; simpa using htapQ.2.2.1 q0.length hlt
    let cellQ1 := fun i => if i = (q0.length : ℤ) + 1 then symBlank M else z.cells (tQry M) i
    cases b with
    | false =>
      simp only [symBit, Bool.false_eq_true, ite_false] at hc
      let z1 : Config (simTM M) :=
        ⟨.scanQry q' inSide false, z.inputPos,
          upd z.heads (tQry M) (q0.length : ℤ),
          upd z.cells (tQry M) cellQ1, z.outRev⟩
      have hstep1 : stepCfg (simTM M) y z = some z1 := by
        unfold stepCfg
        simp only [simTM, simTable, hst, hc, if_neg (sym_ne_13 M), ite_true]
        refine mk_step_eq rfl rfl ?_ ?_ rfl
        · have := heads_update_one_sim M z (tQry M) .back
          simpa [hpos, moved] using this
        · have := cells_update_one_sim M z (tQry M) (symBlank M)
          simpa [cellQ1, hpos] using this
      have htapQ1 : HasTape M q0 (z1.cells (tQry M)) := by
        simp only [z1, upd_self]; exact hasTape_pop_bit M htapQ
      obtain ⟨cellQry', hr_false, hempQ⟩ :=
        sim_scanQry_false M y q' inSide q0 z1 rfl htapQ1 (by simp [z1, upd_self])
      let z2 : Config (simTM M) :=
        ⟨.rewindAdv q' inSide, z.inputPos,
          upd z1.heads (tQry M) 1,
          upd z1.cells (tQry M) cellQry', z.outRev⟩
      have hadvPos : z2.heads (tAdv M) = (((prefixBlocks m).length + 1 : ℕ) : ℤ) := by
        simp [z2, z1, upd_ne _ (t_ne_adv_qry M), hhdAdv]
      have hr_rewAdv := sim_rewindAdv M y (advTable p n) q' inSide ((prefixBlocks m).length + 1)
        z2 rfl (by simp [z2, z1, upd_ne _ (t_ne_adv_qry M), htapAdv]) hadvPos
      have htot := ((Reaches.step hstep1).trans hr_false).trans hr_rewAdv
      have hpre_le : (prefixBlocks m).length ≤ (advTable p n).length :=
        prefixBlocks_length_le p n m (by simp at hm; omega)
      refine ⟨1 + (q0.length + 1) + ((prefixBlocks m).length + 1 + 1), cellQry', z.cells (tAns M),
        ?_, ?_, hempQ, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · convert htot using 2
        · simp only [z2, z1]
          funext j
          by_cases hj1 : j = tAdv M
          · subst hj1; simp [upd]
          · by_cases hj2 : j = tAns M
            · subst hj2; simp [upd_eq_ite, hj1, (t_ne_qry_ans M).symm, hhdAns]
            · by_cases hj3 : j = tQry M
              · subst hj3; simp [upd_eq_ite, hj1, hj2]
              · simp [upd_eq_ite, hj1, hj2, hj3, moved]
        · simp only [z2, z1]
          funext j
          by_cases hj1 : j = tAns M
          · subst hj1; simp [upd_eq_ite, (t_ne_qry_ans M).symm]
          · by_cases hj2 : j = tQry M
            · subst hj2; simp [upd_eq_ite, hj1, moved]
            · simp [upd_eq_ite, hj1, hj2]
      · simp [htapAns]
    | true =>
      simp only [symBit, ite_true] at hc
      let z1 : Config (simTM M) :=
        ⟨.skipBlockTag q' inSide, z.inputPos,
          upd z.heads (tQry M) (q0.length : ℤ),
          upd z.cells (tQry M) cellQ1, z.outRev⟩
      have hstep1 : stepCfg (simTM M) y z = some z1 := by
        unfold stepCfg
        simp only [simTM, simTable, hst, hc, if_neg (sym_ne_23 M),
          if_neg (sym_ne_12 M).symm, ite_true]
        refine mk_step_eq rfl rfl ?_ ?_ rfl
        · have := heads_update_one_sim M z (tQry M) .back
          simpa [hpos, moved] using this
        · have := cells_update_one_sim M z (tQry M) (symBlank M)
          simpa [cellQ1, hpos] using this
      have hm_le : m ≤ p.eval n := by simp at hm; omega
      have hsplit := advTable_split p n m hm_le
      let bsm := Nat.bits (latinSquareCount m)
      have hr_skip := sim_skipBlock M y (advTable p n) q' inSide bsm (prefixBlocks m)
        (suffixBlocks (p.eval n) (m + 1)) z1 hsplit rfl
        (by simp [z1, upd_ne _ (t_ne_adv_qry M), htapAdv])
        (by simp [z1, upd_ne _ (t_ne_adv_qry M), hhdAdv])
      let z2 : Config (simTM M) :=
        ⟨.scanQry q' inSide true, z.inputPos,
          upd z1.heads (tAdv M) (((prefixBlocks (m + 1)).length : ℤ) + 1),
          z1.cells, z.outRev⟩
      have hskip_eq : ((prefixBlocks m ++ encodeBlock bsm).length : ℤ) + 1 =
          ((prefixBlocks (m + 1)).length : ℤ) + 1 := by
        rw [prefixBlocks_succ]
      rw [hskip_eq] at hr_skip
      have htapQ2 : HasTape M q0 (z2.cells (tQry M)) := by
        simp only [z2, z1, upd_self]; exact hasTape_pop_bit M htapQ
      have hhdQ2 : z2.heads (tQry M) = (q0.length : ℤ) := by
        simp [z2, z1, upd_ne _ (t_ne_adv_qry M).symm, upd_self]
      have htapAdv2 : HasTape M (advTable p n) (z2.cells (tAdv M)) := by
        simp [z2, z1, upd_ne _ (t_ne_adv_qry M), htapAdv]
      have htapAns2 : HasTape M [] (z2.cells (tAns M)) := by
        simp [z2, z1, upd_ne _ (t_ne_qry_ans M).symm, htapAns]
      have hhdAns2 : z2.heads (tAns M) = 0 := by
        simp [z2, z1, upd_ne _ (t_ne_adv_ans M).symm, upd_ne _ (t_ne_qry_ans M).symm, hhdAns]
      have hm1 : m + 1 + q0.length ≤ p.eval n := by simp at hm; omega
      obtain ⟨steps_ih, cellQry', cellAns', hst_ih, hr_ih, hempQ, htapAns'⟩ :=
        ih (m + 1) z2 hm1 rfl htapQ2 hhdQ2 htapAdv2 (by simp [z2, upd_self]) htapAns2 hhdAns2
      have htot := ((Reaches.step hstep1).trans hr_skip).trans hr_ih
      have hlen_succ : (prefixBlocks (m + 1)).length = (prefixBlocks m).length + (2 * bsm.length + 1) := by
        dsimp only [bsm]; rw [prefixBlocks_succ, List.length_append, encodeBlock_length]
      have hpre1_le : (prefixBlocks (m + 1)).length ≤ (advTable p n).length := by
        rw [hsplit, hlen_succ, List.length_append, List.length_append, encodeBlock_length]
        dsimp only [bsm]; omega
      have hidx_eq : m + 1 + q0.length = m + (q0 ++ [true]).length := by simp; omega
      refine ⟨1 + (2 * bsm.length + 1) + steps_ih, cellQry', cellAns', ?_, ?_, hempQ, ?_⟩
      · rw [hidx_eq] at hst_ih
        have hpre_le := prefixBlocks_length_le p n m hm_le
        dsimp only [bsm] at hlen_succ hpre1_le ⊢
        simp only [List.length_append, List.length_singleton] at hst_ih ⊢
        omega
      · convert htot using 2
        · simp only [z2, z1]
          funext j
          by_cases hj1 : j = tAdv M
          · subst hj1; simp [upd]
          · by_cases hj2 : j = tAns M
            · subst hj2; simp [upd_eq_ite, hj1, moved]
            · by_cases hj3 : j = tQry M
              · subst hj3; simp [upd_eq_ite, hj1, hj2]
              · simp [upd_eq_ite, hj1, hj2, hj3, moved]
        · simp only [z2, z1]
          funext j
          by_cases hj1 : j = tAns M
          · subst hj1; simp [upd]
          · by_cases hj2 : j = tQry M
            · subst hj2; simp [upd_eq_ite, hj1, moved]
            · simp [upd_eq_ite, hj1, hj2]
      · have hall_eq : (q0 ++ [true]).all (· = true) = q0.all (· = true) := by simp
        rw [hall_eq, ← hidx_eq]
        exact htapAns'

-- Main simulation invariant
def SimInv (p : Polynomial ℕ) (x : BitString) (T elapsed : ℕ)
    (zO : OracleConfig M) (zS : Config (simTM M)) (inSide ansSide : Bool) : Prop :=
  zS.state = .sim zO.state inSide ansSide ∧
  HasTape M x (zS.cells (tIn M)) ∧ zS.heads (tIn M) = zO.inputPos ∧ SideOK zO.inputPos inSide ∧
  HasTape M (advTable p x.length) (zS.cells (tAdv M)) ∧ zS.heads (tAdv M) = 0 ∧
  HasTape M zO.queryRev.reverse (zS.cells (tQry M)) ∧
    zS.heads (tQry M) = (zO.queryRev.length : ℤ) + 1 ∧ zO.queryRev.length ≤ elapsed ∧
  HasTape M zO.ansTape (zS.cells (tAns M)) ∧ zS.heads (tAns M) = zO.ansPos ∧
    SideOK zO.ansPos ansSide ∧ zO.ansPos.natAbs ≤ elapsed ∧ zO.ansTape.length ≤ T ^ 3 + 1 ∧
  (∀ j : Fin M.k, zS.heads (tWork M j) = zO.heads j ∧
    ∀ i, zS.cells (tWork M j) i = embedSym M (zO.cells j i)) ∧
  zS.outRev = zO.outRev

lemma simTM_simulates (p : Polynomial ℕ) (x : BitString) :
    let T := p.eval x.length
    let B := 3 * T + 5 * T ^ 3 + 2 * (advTable p x.length).length + 40
    ∀ (t elapsed : ℕ) (zO : OracleConfig M) (zS : Config (simTM M))
      (inSide ansSide : Bool) (r : Bool × BitString),
      elapsed + t ≤ T →
      SimInv M p x T elapsed zO zS inSide ansSide →
      runOracleFor M countLatinUnary x t zO = some r →
      runFor (simTM M) (pair x (advTable p x.length)) (t * B + 1) zS = some r := by
  intro T B t
  induction t with
  | zero =>
    intro _ _ _ _ _ _ _ _ hr
    simp [runOracleFor] at hr
  | succ t ih =>
    intro elapsed zO zS inSide ansSide r hle hinv hr
    rcases hinv with ⟨hst, htIn, hhIn, hsIn, htAdv, hhAdv, htQry, hhQry, hqLen,
      htAns, hhAns, hsAns, haPos, haLen, hwork, hout⟩
    have hdecIn : decodeTapeSym M (zS.cells (tIn M) (zS.heads (tIn M))) inSide =
        readInput x zO.inputPos := by
      rw [hhIn]; exact decodeTapeSym_eq M htIn hsIn
    have hdecAns : decodeTapeSym M (zS.cells (tAns M) (zS.heads (tAns M))) ansSide =
        readInput zO.ansTape zO.ansPos := by
      rw [hhAns]; exact decodeTapeSym_eq M htAns hsAns
    have hwSyms : (fun j : Fin M.k => (⟨min (zS.cells (tWork M j) (zS.heads (tWork M j))).val M.a, by omega⟩ : Fin (M.a + 1))) =
        (fun j : Fin M.k => zO.cells j (zO.heads j)) := by
      funext j
      rcases hwork j with ⟨hjh, hjc⟩
      ext
      dsimp only
      rw [hjh, hjc]
      simp [embedSym, Nat.min_eq_left (Nat.le_of_lt_succ (zO.cells j (zO.heads j)).isLt)]
    rw [runOracleFor] at hr
    cases htab : M.table zO.state (readInput x zO.inputPos) (readInput zO.ansTape zO.ansPos)
        (fun j => zO.cells j (zO.heads j)) with
    | finish ans =>
      simp only [htab] at hr
      have hfin : runFor (simTM M) (pair x (advTable p x.length)) 1 zS =
          some (ans, zO.outRev.reverse) := by
        simp only [runFor, simTM, simTable, hst, hdecIn, hdecAns, hwSyms, htab, hout]
      rw [hr] at hfin
      exact runFor_mono (simTM M) _ (by omega) zS hfin
    | proceed q' inDir ansDir write shift emit qbit =>
      simp only [htab] at hr
      let out' : BitString := Option.casesOn emit zO.outRev (fun b => b :: zO.outRev)
      let qry' : BitString := Option.casesOn qbit zO.queryRev (fun b => b :: zO.queryRev)
      let zO' : OracleConfig M :=
        ⟨q', moved zO.inputPos inDir, moved zO.ansPos ansDir,
          fun j => moved (zO.heads j) (shift j),
          fun j i => if i = zO.heads j then write j else zO.cells j i,
          zO.ansTape, qry', out'⟩
      let inSide' := nextSide M (zS.cells (tIn M) (zS.heads (tIn M))) inSide inDir
      let ansSide' := nextSide M (zS.cells (tAns M) (zS.heads (tAns M))) ansSide ansDir
      let wOut : Fin (simK M) → Fin (simA M + 1) := fun j =>
        if hj : j.val < M.k then embedSym M (write ⟨j.val, hj⟩)
        else if j = tQry M then
          Option.casesOn qbit (zS.cells j (zS.heads j)) (fun b => symBit M b)
        else zS.cells j (zS.heads j)
      let mOut : Fin (simK M) → Direction := fun j =>
        if hj : j.val < M.k then shift ⟨j.val, hj⟩
        else if j = tIn M then inDir
        else if j = tAns M then ansDir
        else if j = tQry M then
          Option.casesOn qbit .stay (fun _ => .forward)
        else .stay
      let zS' : Config (simTM M) :=
        ⟨.sim q' inSide' ansSide', zS.inputPos,
          fun j => moved (zS.heads j) (mOut j),
          fun j i => if i = zS.heads j then wOut j else zS.cells j i, out'⟩
      have hstep : stepCfg (simTM M) (pair x (advTable p x.length)) zS = some zS' := by
        unfold stepCfg
        simp only [simTM, simTable, hst, hdecIn, hdecAns, hwSyms, htab, hout]
        refine mk_step_eq rfl rfl ?_ ?_ ?_
        · funext j; dsimp only [zS', mOut]; cases qbit <;> rfl
        · funext j i; dsimp only [zS', wOut]; cases qbit <;> rfl
        · dsimp only [zS', out']; cases emit <;> rfl
      have hinv' : SimInv M p x T (elapsed + 1) zO' zS' inSide' ansSide' := by
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haLen, ?_, rfl⟩
        · have hce : zS'.cells (tIn M) = zS.cells (tIn M) := by
            funext i
            have hnk : ¬ (tIn M).val < M.k := by simp [tIn]
            simp only [zS', wOut, hnk, dite_false, t_ne_in_qry M, ite_false]
            split_ifs with h
            · subst h; rfl
            · rfl
          rw [hce]; exact htIn
        · have hnk : ¬ (tIn M).val < M.k := by simp [tIn]
          simp [zS', zO', mOut, hnk, hhIn]
        · dsimp only [inSide']; rw [hhIn]; exact nextSide_ok M htIn hsIn inDir
        · have hce : zS'.cells (tAdv M) = zS.cells (tAdv M) := by
            funext i
            have hnk : ¬ (tAdv M).val < M.k := by simp [tAdv]
            simp only [zS', wOut, hnk, dite_false, t_ne_adv_qry M, ite_false]
            split_ifs with h
            · subst h; rfl
            · rfl
          rw [hce]; exact htAdv
        · have hnk : ¬ (tAdv M).val < M.k := by simp [tAdv]
          simp [zS', mOut, hnk, (t_ne_in_adv M).symm, t_ne_adv_ans M, t_ne_adv_qry M, moved, hhAdv]
        · cases qbit with
          | none =>
            have hce : zS'.cells (tQry M) = zS.cells (tQry M) := by
              funext i
              have hnk : ¬ (tQry M).val < M.k := by simp [tQry]
              simp only [zS', wOut, hnk, dite_false, ite_true]
              split_ifs with h
              · subst h; rfl
              · rfl
            rw [hce]; exact htQry
          | some b =>
            have hce : zS'.cells (tQry M) =
                fun i => if i = (zO.queryRev.reverse.length : ℤ) + 1 then symBit M b else zS.cells (tQry M) i := by
              funext i
              have hnk : ¬ (tQry M).val < M.k := by simp [tQry]
              simp only [zS', wOut, hnk, dite_false, ite_true, hhQry, List.length_reverse]
            rw [hce]
            simpa [zO', qry', List.reverse_cons] using hasTape_append_bit M htQry b
        · have hnk : ¬ (tQry M).val < M.k := by simp [tQry]
          cases qbit with
          | none =>
            simp [zS', zO', qry', mOut, hnk, (t_ne_in_qry M).symm, t_ne_qry_ans M, moved, hhQry]
          | some b =>
            simp [zS', zO', qry', mOut, hnk, (t_ne_in_qry M).symm, t_ne_qry_ans M, moved, hhQry]
        · cases qbit <;> (simp [zO', qry']; omega)
        · have hce : zS'.cells (tAns M) = zS.cells (tAns M) := by
            funext i
            have hnk : ¬ (tAns M).val < M.k := by simp [tAns]
            simp only [zS', wOut, hnk, dite_false, (t_ne_qry_ans M).symm, ite_false]
            split_ifs with h
            · subst h; rfl
            · rfl
          rw [hce]; exact htAns
        · have hnk : ¬ (tAns M).val < M.k := by simp [tAns]
          simp [zS', zO', mOut, hnk, (t_ne_in_ans M).symm, hhAns]
        · dsimp only [ansSide']; rw [hhAns]; exact nextSide_ok M htAns hsAns ansDir
        · cases ansDir <;> (simp [zO', moved]; omega)
        · intro j
          rcases hwork j with ⟨hjh, hjc⟩
          have hlt : (tWork M j).val < M.k := j.isLt
          have heta : (⟨(tWork M j).val, hlt⟩ : Fin M.k) = j := Fin.ext rfl
          refine ⟨by simp only [zS', zO', mOut, hlt, dite_true, heta, hjh], fun i => ?_⟩
          simp only [zS', zO', wOut, hlt, dite_true, heta, hjh]
          split_ifs with h
          · rfl
          · exact hjc i
      have hr' : runOracleFor M countLatinUnary x t zO' = some r := by
        cases emit <;> cases qbit <;> exact hr
      have hih := ih (elapsed + 1) zO' zS' inSide' ansSide' r (by omega) hinv' hr'
      have hB : 1 ≤ B := by dsimp [B]; omega
      exact (Reaches.step hstep).runFor_le hih (by nlinarith)
    | query q' =>
      simp only [htab] at hr
      let y := pair x (advTable p x.length)
      let z1 : Config (simTM M) := ⟨.clearAnsRewind q' inSide ansSide, zS.inputPos, zS.heads, zS.cells, zS.outRev⟩
      have hstep0 : stepCfg (simTM M) y zS = some z1 := by
        unfold stepCfg
        simp only [simTM, simTable, hst, hdecIn, hdecAns, hwSyms, htab, stayDirs]
        exact mk_step_eq rfl rfl rfl (cells_unchanged_sim M zS) rfl
      have hr1 := sim_clearAnsRewind M y zO.ansTape q' inSide ansSide z1 rfl htAns (by rw [hhAns]; exact hsAns)
      let z2 : Config (simTM M) :=
        ⟨.clearAnsErase q' inSide, zS.inputPos, upd zS.heads (tAns M) 1, zS.cells, zS.outRev⟩
      obtain ⟨cellAns0, hr2, htapAns0⟩ :=
        sim_clearAnsErase M y zO.ansTape q' inSide zO.ansTape.length 0 z2 (by omega) rfl
          (hasTape_to_tail M htAns) (by simp [z2, upd_self])
      let z3 : Config (simTM M) :=
        ⟨.clearAnsBack q' inSide, zS.inputPos,
          upd z2.heads (tAns M) (zO.ansTape.length : ℤ),
          upd z2.cells (tAns M) cellAns0, zS.outRev⟩
      have hr3 := sim_clearAnsBack M y q' inSide zO.ansTape.length z3 rfl
        (by simp [z3, upd_self, htapAns0]) (by simp [z3, upd_self])
      let z4 : Config (simTM M) :=
        ⟨.scanQry q' inSide true, zS.inputPos,
          upd (upd (upd z3.heads (tAns M) 0) (tQry M) (z3.heads (tQry M) - 1))
            (tAdv M) (z3.heads (tAdv M) + 1),
          z3.cells, zS.outRev⟩
      have hq_le_T : zO.queryRev.reverse.length ≤ p.eval x.length := by
        simp only [List.length_reverse]; omega
      have hhdQ4 : z4.heads (tQry M) = (zO.queryRev.reverse.length : ℤ) := by
        simp only [z4, z3, z2, upd_ne _ (t_ne_adv_qry M).symm, upd_self,
          upd_ne _ (t_ne_qry_ans M), hhQry, List.length_reverse]; omega
      have hhdAdv4 : z4.heads (tAdv M) = ((prefixBlocks 0).length : ℤ) + 1 := by
        simp [z4, z3, z2, upd_self, upd_ne _ (t_ne_adv_ans M), hhAdv, prefixBlocks]
      obtain ⟨steps_sq, cellQry', cellAns', hst_sq, hr4, hempQ, htapAns'⟩ :=
        sim_scanQry_true M p x.length y q' inSide zO.queryRev.reverse 0 z4
          (by simpa using hq_le_T) rfl
          (by simp [z4, z3, z2, upd_ne _ (t_ne_qry_ans M), htQry]) hhdQ4
          (by simp [z4, z3, z2, upd_ne _ (t_ne_adv_ans M), htAdv]) hhdAdv4
          (by simp [z4, z3, upd_self, htapAns0])
          (by simp [z4, upd_ne _ (t_ne_adv_ans M).symm, upd_ne _ (t_ne_qry_ans M).symm, upd_self])
      let zS' : Config (simTM M) :=
        ⟨.sim q' inSide true, zS.inputPos,
          upd (upd (upd z4.heads (tQry M) 1) (tAns M) 0) (tAdv M) 0,
          upd (upd z4.cells (tQry M) cellQry') (tAns M) cellAns', zS.outRev⟩
      have hreach_q := ((((Reaches.step hstep0).trans hr1).trans hr2).trans hr3).trans hr4
      let newAns := Nat.bits (countLatinUnary zO.queryRev.reverse)
      have hnewAns_eq :
          (if zO.queryRev.reverse.all (· = true) then
            Nat.bits (latinSquareCount (0 + zO.queryRev.reverse.length))
          else []) = newAns := by
        simp only [newAns, countLatinUnary, Nat.zero_add]
        split_ifs <;> simp
      rw [hnewAns_eq] at htapAns'
      let zO' : OracleConfig M :=
        ⟨q', zO.inputPos, 0, zO.heads, zO.cells, newAns, [], zO.outRev⟩
      have hnewAns_len : newAns.length ≤ T ^ 3 + 1 := by
        simp only [newAns, countLatinUnary]
        split_ifs
        · have h1 := bits_latinSquareCount_length zO.queryRev.reverse.length
          have h2 : zO.queryRev.reverse.length ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hq_le_T 3
          omega
        · simp
      have hinv' : SimInv M p x T (elapsed + 1) zO' zS' inSide true := by
        refine ⟨rfl, ?_, ?_, hsIn, ?_, ?_, ?_, ?_, by simp [zO'], ?_, ?_,
          ⟨fun h => by simp [zO'] at h, fun _ => rfl⟩, by simp [zO'], hnewAns_len, ?_, hout⟩
        · simp [zS', z4, z3, z2, upd_ne _ (t_ne_in_ans M), upd_ne _ (t_ne_in_qry M), htIn]
        · simp [zS', z4, z3, z2, zO', upd_ne _ (t_ne_in_adv M), upd_ne _ (t_ne_in_ans M),
            upd_ne _ (t_ne_in_qry M), hhIn]
        · simp [zS', z4, z3, z2, upd_ne _ (t_ne_adv_ans M), upd_ne _ (t_ne_adv_qry M), htAdv]
        · simp [zS', upd_self]
        · simp [zS', zO', upd_ne _ (t_ne_qry_ans M), upd_self, hempQ]
        · simp [zS', zO', upd_ne _ (t_ne_adv_qry M).symm, upd_ne _ (t_ne_qry_ans M), upd_self]
        · simp [zS', zO', upd_self, htapAns']
        · simp [zS', zO', upd_ne _ (t_ne_adv_ans M).symm, upd_self]
        · intro j
          rcases hwork j with ⟨hjh, hjc⟩
          refine ⟨?_, ?_⟩
          · simp [zS', z4, z3, z2, zO', upd_ne _ (t_ne_work_adv M j), upd_ne _ (t_ne_work_ans M j),
              upd_ne _ (t_ne_work_qry M j), hjh]
          · intro i
            simp [zS', z4, z3, z2, zO', upd_ne _ (t_ne_work_ans M j), upd_ne _ (t_ne_work_qry M j), hjc i]
      have hih := ih (elapsed + 1) zO' zS' inSide true r (by omega) hinv' hr
      have hbits_le : (Nat.bits (latinSquareCount (0 + zO.queryRev.reverse.length))).length ≤ T ^ 3 + 1 := by
        have h1 := bits_latinSquareCount_length zO.queryRev.reverse.length
        have h2 : zO.queryRev.reverse.length ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hq_le_T 3
        simp only [Nat.zero_add]; omega
      have htot_le :
          (1 + ((z1.heads (tAns M)).natAbs + 1) + (zO.ansTape.length + 1) + (zO.ansTape.length + 1) + steps_sq) +
            (t * B + 1) ≤ (t + 1) * B + 1 := by
        have hz1a : (z1.heads (tAns M)).natAbs ≤ T := by simp [z1, hhAns]; omega
        have hqlen' : zO.queryRev.reverse.length ≤ T := hq_le_T
        have hstep_le :
            1 + ((z1.heads (tAns M)).natAbs + 1) + (zO.ansTape.length + 1) + (zO.ansTape.length + 1) + steps_sq ≤ B := by
          simp only [B]
          omega
        nlinarith
      exact hreach_q.runFor_le hih htot_le

lemma polyTuringReduces_countLatinUnary_inFPPoly {f : BitString → ℕ}
    (hred : PolyTuringReduces f countLatinUnary) : InFPPoly f := by
  rcases hred with ⟨M, p, hM⟩
  let pAdv : Polynomial ℕ := (p + 1) * (Polynomial.C 2 * p ^ 3 + Polynomial.C 3)
  let qTime : Polynomial ℕ :=
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * pAdv + Polynomial.C 10) +
    (p * (Polynomial.C 3 * p + Polynomial.C 5 * p ^ 3 + Polynomial.C 2 * pAdv + Polynomial.C 40) + 1)
  refine ⟨simTM M, pAdv, qTime, advTable p, advTable_length_le p, fun x => ?_⟩
  rcases hM x with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  obtain ⟨cells, heads, ip, hr0, htIn, hhIn, htAdv, hhAdv, htQry, hhQry, htAns, hhAns, hwork⟩ :=
    sim_phase0 M x (advTable p x.length)
  let zO0 : OracleConfig M := ⟨M.init, 0, 0, fun _ => 0, fun _ _ => 0, [], [], []⟩
  let zS0 : Config (simTM M) := ⟨.sim M.init true true, ip, heads, cells, []⟩
  have hinv0 : SimInv M p x (p.eval x.length) 0 zO0 zS0 true true := by
    refine ⟨rfl, htIn, hhIn, ⟨fun h => by simp [zO0] at h, fun _ => rfl⟩, htAdv, hhAdv,
      by simpa [zO0] using htQry, by simpa [zO0] using hhQry, by simp [zO0],
      htAns, hhAns, ⟨fun h => by simp [zO0] at h, fun _ => rfl⟩, by simp [zO0], by simp [zO0],
      fun j => ⟨(hwork j).2, fun i => by dsimp only [zS0, zO0]; rw [(hwork j).1 i]; rfl⟩, rfl⟩
  have hsim := simTM_simulates M p x (p.eval x.length) 0 zO0 zS0 true true (b, Nat.bits (f x))
    (by omega) hinv0 hb
  have hadv_le : (advTable p x.length).length ≤ pAdv.eval x.length := advTable_length_le p x.length
  have htime_le :
      (3 * x.length + 2 * (advTable p x.length).length + 6) +
        (p.eval x.length * (3 * p.eval x.length + 5 * (p.eval x.length) ^ 3 +
          2 * (advTable p x.length).length + 40) + 1) ≤ qTime.eval x.length := by
    simp only [qTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    nlinarith
  exact hr0.runFor_le hsim htime_le

end SimDefs

-- Section 3: InSharpP countLatinUnary
-- ============================================================

-- 3A. Pure combinatorics: one-hot Latin square witness
def IsValidLatinBits (n : ℕ) (w : BitString) : Prop :=
  w.length = n ^ 3 ∧
  (∀ r c : Fin n, ∃! v : Fin n, w.getD (r.val * (n * n) + c.val * n + v.val) false = true) ∧
  (∀ r c₁ c₂ v : Fin n,
    w.getD (r.val * (n * n) + c₁.val * n + v.val) false = true →
    w.getD (r.val * (n * n) + c₂.val * n + v.val) false = true → c₁ = c₂) ∧
  (∀ r₁ r₂ c v : Fin n,
    w.getD (r₁.val * (n * n) + c.val * n + v.val) false = true →
    w.getD (r₂.val * (n * n) + c.val * n + v.val) false = true → r₁ = r₂)

lemma idx3_lt {n : ℕ} (r c v : Fin n) : r.val * (n * n) + c.val * n + v.val < n ^ 3 := by
  have h1 : c.val * n + v.val < n * n := by nlinarith [c.isLt, v.isLt]
  have h2 : r.val * (n * n) + (c.val * n + v.val) < n * (n * n) := by nlinarith [r.isLt]
  have h3 : n ^ 3 = n * (n * n) := by ring
  omega

lemma idx3_div_mod {n : ℕ} (r c v : Fin n) :
    (r.val * (n * n) + c.val * n + v.val) / (n * n) = r.val ∧
    ((r.val * (n * n) + c.val * n + v.val) / n) % n = c.val ∧
    (r.val * (n * n) + c.val * n + v.val) % n = v.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r)
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  have hcv : c.val * n + v.val < n * n := by nlinarith [c.isLt, v.isLt]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_assoc, mul_comm r.val (n * n), Nat.mul_add_div hnn, Nat.div_eq_of_lt hcv, add_zero]
  · have h1 : (r.val * (n * n) + c.val * n + v.val) / n = r.val * n + c.val := by
      have heq : r.val * (n * n) + c.val * n + v.val = n * (r.val * n + c.val) + v.val := by ring
      rw [heq, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, add_zero]
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  · have heq : r.val * (n * n) + c.val * n + v.val = (r.val * n + c.val) * n + v.val := by ring
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]

def encodeLatinSquare {n : ℕ} (S : Fin n → Fin n → Fin n) (idx : Fin (n ^ 3)) : Bool :=
  if hn : 0 < n then
    have hr : idx.val / (n * n) < n := by
      have h3 : n ^ 3 = n * (n * n) := by ring
      have hlt : idx.val < n * (n * n) := h3 ▸ idx.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)
    decide (S ⟨idx.val / (n * n), hr⟩ ⟨(idx.val / n) % n, Nat.mod_lt _ hn⟩ = ⟨idx.val % n, Nat.mod_lt _ hn⟩)
  else false

lemma encodeLatinSquare_getD {n : ℕ} (S : Fin n → Fin n → Fin n) (r c v : Fin n) :
    (List.ofFn (encodeLatinSquare S)).getD (r.val * (n * n) + c.val * n + v.val) false =
      decide (S r c = v) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r)
  have hlt := idx3_lt r c v
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
  unfold encodeLatinSquare
  simp only [dif_pos hn]
  rcases idx3_div_mod r c v with ⟨hd1, hd2, hd3⟩
  congr 1; congr 1
  · exact congrArg₂ S (Fin.ext hd1) (Fin.ext hd2)
  · exact Fin.ext hd3

open Classical in
lemma card_validLatinBits (n : ℕ) :
    (Finset.univ.filter fun w : Fin (n ^ 3) → Bool => IsValidLatinBits n (List.ofFn w)).card =
      latinSquareCount n := by
  classical
  unfold latinSquareCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨w, hw⟩ =>
        ⟨fun r c => Classical.choose (hw.2.1 r c),
         ⟨fun r c₁ c₂ h => by
            dsimp only at h
            have h1 := (Classical.choose_spec (hw.2.1 r c₁)).1
            have h2 := (Classical.choose_spec (hw.2.1 r c₂)).1
            rw [h] at h1
            exact hw.2.2.1 r c₁ c₂ _ h1 h2,
          fun c r₁ r₂ h => by
            dsimp only at h
            have h1 := (Classical.choose_spec (hw.2.1 r₁ c)).1
            have h2 := (Classical.choose_spec (hw.2.1 r₂ c)).1
            rw [h] at h1
            exact hw.2.2.2 r₁ r₂ c _ h1 h2⟩⟩
      invFun := fun ⟨S, hS⟩ =>
        ⟨encodeLatinSquare S,
         ⟨by simp,
          fun r c => ⟨S r c, by dsimp only; rw [encodeLatinSquare_getD]; simp,
            fun v hv => by dsimp only at hv; rw [encodeLatinSquare_getD] at hv; exact (of_decide_eq_true hv).symm⟩,
          fun r c₁ c₂ v h1 h2 => by
            rw [encodeLatinSquare_getD] at h1 h2
            exact hS.1 r ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm),
          fun r₁ r₂ c v h1 h2 => by
            rw [encodeLatinSquare_getD] at h1 h2
            exact hS.2 c ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)⟩⟩
      left_inv := by
        rintro ⟨w, hw⟩
        ext idx
        have hn : 0 < n := Nat.pos_of_ne_zero (by
          intro h; subst h; simp at idx; exact Fin.elim0 idx)
        have h3 : n ^ 3 = n * (n * n) := by ring
        have hlt : idx.val < n * (n * n) := h3 ▸ idx.isLt
        have hr : idx.val / (n * n) < n := Nat.div_lt_of_lt_mul (by linarith)
        let r : Fin n := ⟨idx.val / (n * n), hr⟩
        let c : Fin n := ⟨(idx.val / n) % n, Nat.mod_lt _ hn⟩
        let v : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
        have hidx : r.val * (n * n) + c.val * n + v.val = idx.val := by
          have h1 := Nat.div_add_mod idx.val n
          have h2 := Nat.div_add_mod (idx.val / n) n
          have h3' : (idx.val / n) / n = idx.val / (n * n) := Nat.div_div_eq_div_mul idx.val n n
          dsimp [r, c, v]; nlinarith
        have hgetw : (List.ofFn w).getD (r.val * (n * n) + c.val * n + v.val) false = w idx := by
          rw [hidx, List.getD_eq_getElem _ _ (by simp [idx.isLt]), List.getElem_ofFn]
        dsimp only [encodeLatinSquare]
        rw [dif_pos hn]
        cases hwb : w idx with
        | true =>
          have hv_eq : v = Classical.choose (hw.2.1 r c) :=
            (Classical.choose_spec (hw.2.1 r c)).2 v (by dsimp only; rw [hgetw]; exact hwb)
          exact decide_eq_true (by simpa [r, c, v] using hv_eq.symm)
        | false =>
          apply decide_eq_false
          intro heq
          have hspec := (Classical.choose_spec (hw.2.1 r c)).1
          change Classical.choose (hw.2.1 r c) = v at heq
          rw [heq, hgetw, hwb] at hspec
          cases hspec
      right_inv := by
        rintro ⟨S, hS⟩
        ext r c
        dsimp only
        generalize_proofs hpf
        have h1 := (Classical.choose_spec hpf).1
        rw [encodeLatinSquare_getD] at h1
        exact congrArg Fin.val (of_decide_eq_true h1).symm }

lemma getD_cons_zero' (b : Bool) (l : BitString) : (b :: l).getD 0 false = b := rfl
lemma getD_cons_succ' (b : Bool) (l : BitString) (i : ℕ) : (b :: l).getD (i + 1) false = l.getD i false := rfl

-- 3B. Pure functional step-mirror of M_latin

def stepCell (n c : ℕ) : ℕ → List Bool → List Bool → Bool → BitString →
    Option (List Bool × List Bool × BitString)
  | 0, row, grid, seenOne, rem =>
    if seenOne then some (row, grid, rem) else none
  | vRem + 1, row, grid, seenOne, [] => none
  | vRem + 1, row, grid, seenOne, false :: rem =>
    stepCell n c vRem row grid seenOne rem
  | vRem + 1, row, grid, seenOne, true :: rem =>
    let v := n - (vRem + 1)
    if seenOne || row.getD v false || grid.getD (c * n + v) false then none
    else stepCell n c vRem (row.set v true) (grid.set (c * n + v) true) true rem

def stepRow (n : ℕ) : ℕ → List Bool → List Bool → BitString → Option (List Bool × BitString)
  | 0, _, grid, rem => some (grid, rem)
  | cRem + 1, row, grid, rem =>
    let c := n - (cRem + 1)
    match stepCell n c n row grid false rem with
    | none => none
    | some (row', grid', rem') => stepRow n cRem row' grid' rem'

def stepAllRows (n : ℕ) : ℕ → List Bool → BitString → Bool
  | 0, _, rem => rem.isEmpty
  | rRem + 1, grid, rem =>
    match stepRow n n (List.replicate n false) grid rem with
    | none => false
    | some (grid', rem') => stepAllRows n rRem grid' rem'

-- Characterization of stepCell, stepRow, stepAllRows
lemma stepCell_spec (n c : ℕ) :
    ∀ (vRem : ℕ) (row grid : List Bool) (seenOne : Bool) (rem : BitString)
      (row' grid' : List Bool) (rem' : BitString),
      vRem ≤ n → row.length = n → grid.length = n * n → c < n →
      (stepCell n c vRem row grid seenOne rem = some (row', grid', rem') ↔
        ∃ chunk : BitString,
          chunk.length = vRem ∧ rem = chunk ++ rem' ∧
          (seenOne = true → ∀ j : ℕ, j < vRem → chunk.getD j false = false) ∧
          (seenOne = false → ∃! j : ℕ, j < vRem ∧ chunk.getD j false = true) ∧
          (∀ j : ℕ, j < vRem → chunk.getD j false = true →
            row.getD (n - vRem + j) false = false ∧
            grid.getD (c * n + (n - vRem + j)) false = false) ∧
          row'.length = n ∧ grid'.length = n * n ∧
          (∀ v : ℕ, v < n → row'.getD v false =
            (row.getD v false || (decide (n - vRem ≤ v) && chunk.getD (v - (n - vRem)) false))) ∧
          (∀ idx : ℕ, idx < n * n → grid'.getD idx false =
            (grid.getD idx false ||
              (decide (c * n + (n - vRem) ≤ idx ∧ idx < c * n + n) &&
                chunk.getD (idx - (c * n + (n - vRem))) false))))
  | 0, row, grid, seenOne, rem, row', grid', rem', hv, hrl, hgl, hc => by
    cases seenOne with
    | false =>
      simp only [stepCell, Bool.false_eq_true, ite_false]
      constructor
      · intro h; cases h
      · rintro ⟨chunk, _, _, _, hf, _⟩; rcases hf trivial with ⟨j, ⟨hj, _⟩, _⟩; omega
    | true =>
      simp only [stepCell, ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        refine ⟨[], rfl, rfl, (fun _ _ hj => by omega), (fun h => by cases h),
          (fun _ hj _ => by omega), hrl, hgl, fun v hv' => ?_, fun idx hidx => ?_⟩
        · have : ¬ (n - 0 ≤ v) := by omega
          simp [this]
        · have : ¬ (c * n + (n - 0) ≤ idx ∧ idx < c * n + n) := by omega
          simp [this]
      · rintro ⟨chunk, hcl, hrem, _, _, _, hrl', hgl', hrow', hgrid'⟩
        have hce : chunk = [] := List.eq_nil_of_length_eq_zero hcl
        subst hce
        refine ⟨?_, ?_, by simpa using hrem⟩
        · apply List.ext_getElem (by omega)
          intro v hv1 _
          have h1 := hrow' v (by omega)
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
          have : ¬ (n - 0 ≤ v) := by omega
          simp [this] at h1
          exact h1.symm
        · apply List.ext_getElem (by omega)
          intro idx hidx1 _
          have h1 := hgrid' idx (by omega)
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
          have : ¬ (c * n + (n - 0) ≤ idx ∧ idx < c * n + n) := by omega
          simp [this] at h1
          exact h1.symm
  | vRem + 1, row, grid, seenOne, rem, row', grid', rem', hv, hrl, hgl, hc => by
    cases rem with
    | nil =>
      simp only [stepCell]
      constructor
      · intro h; cases h
      · rintro ⟨chunk, hcl, hrem, _⟩
        have := congrArg List.length hrem
        simp [hcl] at this; omega
    | cons b rem0 =>
      cases b with
      | false =>
        simp only [stepCell]
        rw [stepCell_spec n c vRem row grid seenOne rem0 row' grid' rem' (by omega) hrl hgl hc]
        constructor
        · rintro ⟨ch, hcl, hrem, ht, hf, hnc, hrl', hgl', hrow', hgrid'⟩
          refine ⟨false :: ch, by simp [hcl], by simp [hrem], ?_, ?_, ?_, hrl', hgl', ?_, ?_⟩
          · intro hso j hj
            cases j with
            | zero => rfl
            | succ j => exact ht hso j (by omega)
          · intro hso
            rcases hf hso with ⟨j, ⟨hj, hjb⟩, huniq⟩
            refine ⟨j + 1, ⟨by omega, hjb⟩, fun j' ⟨hj', hjb'⟩ => ?_⟩
            cases j' with
            | zero => simp at hjb'
            | succ j' => exact congrArg Nat.succ (huniq j' ⟨by omega, hjb'⟩)
          · intro j hj hjb
            cases j with
            | zero => simp at hjb
            | succ j =>
              have hidx : n - (vRem + 1) + (j + 1) = n - vRem + j := by omega
              rw [hidx]; exact hnc j (by omega) hjb
          · intro v hv'
            rw [hrow' v hv']
            by_cases hlt : v < n - (vRem + 1)
            · have h1 : ¬ (n - vRem ≤ v) := by omega
              have h2 : ¬ (n - (vRem + 1) ≤ v) := by omega
              simp [h1, h2]
            · by_cases heq : v = n - (vRem + 1)
              · subst heq
                have h1 : ¬ (n - vRem ≤ n - (vRem + 1)) := by omega
                simp only [h1, decide_false, Bool.false_and, Bool.and_false, Bool.or_false, le_refl, decide_true, Bool.true_and, Nat.sub_self, getD_cons_zero']
              · have h1 : n - vRem ≤ v := by omega
                have h2 : n - (vRem + 1) ≤ v := by omega
                have hsub : v - (n - (vRem + 1)) = (v - (n - vRem)) + 1 := by omega
                simp only [h1, h2, decide_true, Bool.true_and]; rw [hsub]; rfl
          · intro idx hidx
            rw [hgrid' idx hidx]
            by_cases hlt : idx < c * n + (n - (vRem + 1)) ∨ c * n + n ≤ idx
            · have h1 : ¬ (c * n + (n - vRem) ≤ idx ∧ idx < c * n + n) := by omega
              have h2 : ¬ (c * n + (n - (vRem + 1)) ≤ idx ∧ idx < c * n + n) := by omega
              simp [h1, h2]
            · by_cases heq : idx = c * n + (n - (vRem + 1))
              · subst heq
                have h1 : ¬ (c * n + (n - vRem) ≤ c * n + (n - (vRem + 1))) := by omega
                have h2 : c * n + (n - (vRem + 1)) < c * n + n := by omega
                simp only [h1, h2, false_and, le_refl, and_self, decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.or_false, Nat.sub_self, getD_cons_zero']
              · have h1 : c * n + (n - vRem) ≤ idx ∧ idx < c * n + n := by omega
                have h2 : c * n + (n - (vRem + 1)) ≤ idx ∧ idx < c * n + n := by omega
                have hsub : idx - (c * n + (n - (vRem + 1))) = (idx - (c * n + (n - vRem))) + 1 := by omega
                simp only [h1, h2, decide_true, Bool.true_and]; rw [hsub]; rfl
        · rintro ⟨ch, hcl, hrem, ht, hf, hnc, hrl', hgl', hrow', hgrid'⟩
          cases ch with
          | nil => simp at hcl
          | cons b0 ch0 =>
            simp only [List.cons_append, List.cons.injEq] at hrem
            rcases hrem with ⟨rfl, rfl⟩
            refine ⟨ch0, by simp at hcl; omega, rfl,
              fun hso j hj => ht hso (j + 1) (by omega), ?_, ?_, hrl', hgl', ?_, ?_⟩
            · intro hso
              rcases hf hso with ⟨j, ⟨hj, hjb⟩, huniq⟩
              cases j with
              | zero => simp at hjb
              | succ j =>
                refine ⟨j, ⟨by omega, hjb⟩, fun j' ⟨hj', hjb'⟩ => ?_⟩
                have := huniq (j' + 1) ⟨by omega, hjb'⟩
                omega
            · intro j hj hjb
              have hidx : n - (vRem + 1) + (j + 1) = n - vRem + j := by omega
              simpa [hidx] using hnc (j + 1) (by omega) hjb
            · intro v hv'
              rw [hrow' v hv']
              by_cases hlt : v < n - (vRem + 1)
              · have h1 : ¬ (n - vRem ≤ v) := by omega
                have h2 : ¬ (n - (vRem + 1) ≤ v) := by omega
                simp [h1, h2]
              · by_cases heq : v = n - (vRem + 1)
                · subst heq
                  have h1 : ¬ (n - vRem ≤ n - (vRem + 1)) := by omega
                  simp only [h1, decide_false, Bool.false_and, Bool.and_false, Bool.or_false, le_refl, decide_true, Bool.true_and, Nat.sub_self, getD_cons_zero']
                · have h1 : n - vRem ≤ v := by omega
                  have h2 : n - (vRem + 1) ≤ v := by omega
                  have hsub : v - (n - (vRem + 1)) = (v - (n - vRem)) + 1 := by omega
                  simp only [h1, h2, decide_true, Bool.true_and]; rw [hsub]; rfl
            · intro idx hidx
              rw [hgrid' idx hidx]
              by_cases hlt : idx < c * n + (n - (vRem + 1)) ∨ c * n + n ≤ idx
              · have h1 : ¬ (c * n + (n - vRem) ≤ idx ∧ idx < c * n + n) := by omega
                have h2 : ¬ (c * n + (n - (vRem + 1)) ≤ idx ∧ idx < c * n + n) := by omega
                simp [h1, h2]
              · by_cases heq : idx = c * n + (n - (vRem + 1))
                · subst heq
                  have h1 : ¬ (c * n + (n - vRem) ≤ c * n + (n - (vRem + 1))) := by omega
                  have h2 : c * n + (n - (vRem + 1)) < c * n + n := by omega
                  simp only [h1, h2, false_and, le_refl, and_self, decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.or_false, Nat.sub_self, getD_cons_zero']
                · have h1 : c * n + (n - vRem) ≤ idx ∧ idx < c * n + n := by omega
                  have h2 : c * n + (n - (vRem + 1)) ≤ idx ∧ idx < c * n + n := by omega
                  have hsub : idx - (c * n + (n - (vRem + 1))) = (idx - (c * n + (n - vRem))) + 1 := by omega
                  simp only [h1, h2, decide_true, Bool.true_and]; rw [hsub]; rfl
      | true =>
        simp only [stepCell]
        set v0 := n - (vRem + 1)
        have hv0 : v0 < n := by omega
        have hgv0 : c * n + v0 < n * n := by nlinarith
        by_cases hbad : (seenOne || row.getD v0 false || grid.getD (c * n + v0) false) = true
        · rw [if_pos hbad]
          constructor
          · intro h; cases h
          · rintro ⟨ch, hcl, hrem, ht, hf, hnc, _⟩
            cases ch with
            | nil => simp at hcl
            | cons b0 ch0 =>
              simp only [List.cons_append, List.cons.injEq] at hrem
              rcases hrem with ⟨rfl, rfl⟩
              simp only [Bool.or_eq_true] at hbad
              rcases hbad with (hso | hr0) | hg0
              · have := ht hso 0 (by omega); simp at this
              · have := (hnc 0 (by omega) rfl).1
                simp only [v0, Nat.add_zero] at hr0 this; rw [hr0] at this; cases this
              · have := (hnc 0 (by omega) rfl).2
                simp only [v0, Nat.add_zero] at hg0 this; rw [hg0] at this; cases this
        · rw [if_neg hbad]
          have hbad' : seenOne = false ∧ row.getD v0 false = false ∧ grid.getD (c * n + v0) false = false := by
            cases seenOne <;> cases h1 : row.getD v0 false <;> cases h2 : grid.getD (c * n + v0) false <;>
              (rw [h1, h2] at hbad; simp at hbad ⊢)
          rcases hbad' with ⟨hso, hr0, hg0⟩
          have hrl1 : (row.set v0 true).length = n := by simp [hrl]
          have hgl1 : (grid.set (c * n + v0) true).length = n * n := by simp [hgl]
          rw [stepCell_spec n c vRem (row.set v0 true) (grid.set (c * n + v0) true) true rem0 row' grid' rem'
            (by omega) hrl1 hgl1 hc]
          have hsetRow : ∀ v : ℕ, v < n → (row.set v0 true).getD v false =
              if v = v0 then true else row.getD v false := by
            intro v hv'
            rw [List.getD_eq_getElem _ _ (by simp [hrl, hv']), List.getElem_set]
            by_cases heq : v = v0
            · subst heq; simp
            · have hne : v0 ≠ v := Ne.symm heq
              rw [if_neg hne, if_neg heq, List.getD_eq_getElem _ _ (by omega)]
          have hsetGrid : ∀ idx : ℕ, idx < n * n → (grid.set (c * n + v0) true).getD idx false =
              if idx = c * n + v0 then true else grid.getD idx false := by
            intro idx hidx'
            rw [List.getD_eq_getElem _ _ (by simp [hgl, hidx']), List.getElem_set]
            by_cases heq : idx = c * n + v0
            · subst heq; simp
            · have hne : c * n + v0 ≠ idx := Ne.symm heq
              rw [if_neg hne, if_neg heq, List.getD_eq_getElem _ _ (by omega)]
          constructor
          · rintro ⟨ch, hcl, hrem, ht, _, _, hrl', hgl', hrow', hgrid'⟩
            refine ⟨true :: ch, by simp [hcl], by simp [hrem],
              (fun h => by rw [hso] at h; cases h), ?_, ?_, hrl', hgl', ?_, ?_⟩
            · intro _
              refine ⟨0, ⟨by omega, rfl⟩, fun j' ⟨hj', hjb'⟩ => ?_⟩
              cases j' with
              | zero => rfl
              | succ j' =>
                have := ht rfl j' (by omega)
                rw [getD_cons_succ', this] at hjb'; cases hjb'
            · intro j hj hjb
              cases j with
              | zero => simpa [v0] using ⟨hr0, hg0⟩
              | succ j =>
                have := ht rfl j (by omega)
                rw [getD_cons_succ', this] at hjb; cases hjb
            · intro v hv'
              rw [hrow' v hv', hsetRow v hv']
              by_cases hlt : v < v0
              · have h1 : ¬ (n - vRem ≤ v) := by omega
                have h2 : ¬ (v0 ≤ v) := by omega
                have hne : v ≠ v0 := by omega
                simp [h1, h2, hne, v0]
              · by_cases heq : v = v0
                · subst heq
                  simp only [v0, le_refl, decide_true, Bool.true_and, Nat.sub_self, ite_true, getD_cons_zero', Bool.or_true, Bool.true_or]
                · have h1 : n - vRem ≤ v := by omega
                  have h2 : v0 ≤ v := by omega
                  have hsub : v - v0 = (v - (n - vRem)) + 1 := by omega
                  simp only [h1, h2, heq, decide_true, Bool.true_and, ite_false]; rw [hsub]; rfl
            · intro idx hidx
              rw [hgrid' idx hidx, hsetGrid idx hidx]
              by_cases hlt : idx < c * n + v0 ∨ c * n + n ≤ idx
              · have h1 : ¬ (c * n + (n - vRem) ≤ idx ∧ idx < c * n + n) := by omega
                have h2 : ¬ (c * n + v0 ≤ idx ∧ idx < c * n + n) := by omega
                have hne : idx ≠ c * n + v0 := by omega
                simp [h1, h2, hne, v0]
              · by_cases heq : idx = c * n + v0
                · subst heq
                  have h1 : c * n + v0 < c * n + n := by omega
                  simp only [v0, h1, le_refl, and_true, decide_true, Bool.true_and, Nat.sub_self, ite_true, getD_cons_zero', Bool.or_true, Bool.true_or]
                · have h1 : c * n + (n - vRem) ≤ idx ∧ idx < c * n + n := by omega
                  have h2 : c * n + v0 ≤ idx ∧ idx < c * n + n := by omega
                  have hsub : idx - (c * n + v0) = (idx - (c * n + (n - vRem))) + 1 := by omega
                  simp only [h1, h2, heq, decide_true, Bool.true_and, ite_false]; rw [hsub]; rfl
          · rintro ⟨ch, hcl, hrem, _, hf, _, hrl', hgl', hrow', hgrid'⟩
            cases ch with
            | nil => simp at hcl
            | cons b0 ch0 =>
              simp only [List.cons_append, List.cons.injEq] at hrem
              rcases hrem with ⟨rfl, rfl⟩
              have hall0 : ∀ j < vRem, ch0.getD j false = false := by
                intro j hj
                cases hjb : ch0.getD j false with
                | false => rfl
                | true =>
                  rcases hf hso with ⟨jstar, _, huniq⟩
                  have h0 := huniq 0 ⟨by omega, rfl⟩
                  have h1 := huniq (j + 1) ⟨by omega, hjb⟩
                  omega
              refine ⟨ch0, by simp at hcl; omega, rfl, fun _ => hall0, (fun h => by cases h),
                (fun j hj hjb => by rw [hall0 j hj] at hjb; cases hjb), hrl', hgl', ?_, ?_⟩
              · intro v hv'
                rw [hrow' v hv', hsetRow v hv']
                by_cases hlt : v < v0
                · have h1 : ¬ (n - vRem ≤ v) := by omega
                  have h2 : ¬ (v0 ≤ v) := by omega
                  have hne : v ≠ v0 := by omega
                  simp [h1, h2, hne, v0]
                · by_cases heq : v = v0
                  · subst heq
                    simp only [v0, le_refl, decide_true, Bool.true_and, Nat.sub_self, ite_true, getD_cons_zero', Bool.or_true, Bool.true_or]
                  · have h1 : n - vRem ≤ v := by omega
                    have h2 : v0 ≤ v := by omega
                    have hsub : v - v0 = (v - (n - vRem)) + 1 := by omega
                    simp only [h1, h2, heq, decide_true, Bool.true_and, ite_false]; rw [hsub]; rfl
              · intro idx hidx
                rw [hgrid' idx hidx, hsetGrid idx hidx]
                by_cases hlt : idx < c * n + v0 ∨ c * n + n ≤ idx
                · have h1 : ¬ (c * n + (n - vRem) ≤ idx ∧ idx < c * n + n) := by omega
                  have h2 : ¬ (c * n + v0 ≤ idx ∧ idx < c * n + n) := by omega
                  have hne : idx ≠ c * n + v0 := by omega
                  simp [h1, h2, hne, v0]
                · by_cases heq : idx = c * n + v0
                  · subst heq
                    have h1 : c * n + v0 < c * n + n := by omega
                    simp only [v0, h1, le_refl, and_true, decide_true, Bool.true_and, Nat.sub_self, ite_true, getD_cons_zero', Bool.or_true, Bool.true_or]
                  · have h1 : c * n + (n - vRem) ≤ idx ∧ idx < c * n + n := by omega
                    have h2 : c * n + v0 ≤ idx ∧ idx < c * n + n := by omega
                    have hsub : idx - (c * n + v0) = (idx - (c * n + (n - vRem))) + 1 := by omega
                    simp only [h1, h2, heq, decide_true, Bool.true_and, ite_false]; rw [hsub]; rfl

lemma stepRow_spec (n : ℕ) :
    ∀ (cRem : ℕ) (row grid : List Bool) (rem : BitString) (grid' : List Bool) (rem' : BitString),
      cRem ≤ n → row.length = n → grid.length = n * n →
      (stepRow n cRem row grid rem = some (grid', rem') ↔
        ∃ chunk : BitString,
          chunk.length = cRem * n ∧ rem = chunk ++ rem' ∧
          (∀ dc : ℕ, dc < cRem → ∃! v : ℕ, v < n ∧ chunk.getD (dc * n + v) false = true) ∧
          (∀ dc v : ℕ, dc < cRem → v < n → chunk.getD (dc * n + v) false = true →
            row.getD v false = false ∧ grid.getD ((n - cRem + dc) * n + v) false = false) ∧
          (∀ dc₁ dc₂ v : ℕ, dc₁ < cRem → dc₂ < cRem → v < n →
            chunk.getD (dc₁ * n + v) false = true → chunk.getD (dc₂ * n + v) false = true → dc₁ = dc₂) ∧
          grid'.length = n * n ∧
          (∀ idx : ℕ, idx < n * n → grid'.getD idx false =
            (grid.getD idx false ||
              (decide ((n - cRem) * n ≤ idx) && chunk.getD (idx - (n - cRem) * n) false))))
  | 0, row, grid, rem, grid', rem', hc, hrl, hgl => by
    simp only [stepRow, Option.some.injEq, Prod.mk.injEq, Nat.zero_mul]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨[], rfl, rfl, (fun _ h => by omega), (fun _ _ h => by omega),
        (fun _ _ _ h => by omega), hgl, fun idx hidx => ?_⟩
      have : ¬ ((n - 0) * n ≤ idx) := by simp; omega
      simp [this]
    · rintro ⟨chunk, hcl, hrem, _, _, _, hgl', hgrid'⟩
      have hce : chunk = [] := List.eq_nil_of_length_eq_zero hcl
      subst hce
      refine ⟨?_, by simpa using hrem⟩
      apply List.ext_getElem (by omega)
      intro idx hidx1 _
      have h1 := hgrid' idx (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
      have : ¬ ((n - 0) * n ≤ idx) := by simp; omega
      simp [this] at h1
      exact h1.symm
  | cRem + 1, row, grid, rem, grid', rem', hc, hrl, hgl => by
    simp only [stepRow]
    set c0 := n - (cRem + 1)
    have hc0 : c0 < n := by omega
    constructor
    · intro h
      cases hcell : stepCell n c0 n row grid false rem with
      | none => simp [hcell] at h
      | some res =>
        rcases res with ⟨row1, grid1, rem1⟩
        simp only [hcell] at h
        have hspec1 := (stepCell_spec n c0 n row grid false rem row1 grid1 rem1 le_rfl hrl hgl hc0).mp hcell
        rcases hspec1 with ⟨ch0, hcl0, hrem0, _, hf0, hnc0, hrl1, hgl1, hrow1, hgrid1⟩
        have hspec2 := (stepRow_spec n cRem row1 grid1 rem1 grid' rem' (by omega) hrl1 hgl1).mp h
        rcases hspec2 with ⟨ch1, hcl1, hrem1, huniq1, hnc1, hrowcol1, hgl', hgrid'⟩
        have hget_append : ∀ i : ℕ, (ch0 ++ ch1).getD i false =
            if i < n then ch0.getD i false else ch1.getD (i - n) false := by
          intro i
          by_cases hi : i < n
          · rw [if_pos hi, List.getD_eq_getElem _ _ (by simp [hcl0]; omega),
              List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
          · rw [if_neg hi]
            by_cases hi2 : i < n + ch1.length
            · rw [List.getD_eq_getElem _ _ (by simp [hcl0]; omega),
                List.getElem_append_right (by omega)]
              simp only [hcl0]
              rw [List.getD_eq_getElem _ _ (by omega)]
            · rw [List.getD_eq_default _ _ (by simp [hcl0]; omega),
                List.getD_eq_default _ _ (by omega)]
        refine ⟨ch0 ++ ch1, by simp [hcl0, hcl1]; ring, by rw [hrem0, hrem1, List.append_assoc],
          ?_, ?_, ?_, hgl', ?_⟩
        · intro dc hdc
          cases dc with
          | zero =>
            rcases hf0 rfl with ⟨v, ⟨hv, hvb⟩, hu⟩
            refine ⟨v, ⟨hv, ?_⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
            · rw [Nat.zero_mul, Nat.zero_add, hget_append, if_pos hv]; exact hvb
            · rw [Nat.zero_mul, Nat.zero_add, hget_append, if_pos hv'] at hvb'; exact hu v' ⟨hv', hvb'⟩
          | succ dc =>
            rcases huniq1 dc (by omega) with ⟨v, ⟨hv, hvb⟩, hu⟩
            have hge : ¬ ((dc + 1) * n + v < n) := by nlinarith
            have hsub : (dc + 1) * n + v - n = dc * n + v := by
              rw [Nat.succ_mul]; omega
            refine ⟨v, ⟨hv, ?_⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
            · rw [hget_append, if_neg hge, hsub]; exact hvb
            · have hge' : ¬ ((dc + 1) * n + v' < n) := by nlinarith
              have hsub' : (dc + 1) * n + v' - n = dc * n + v' := by
                rw [Nat.succ_mul]; omega
              rw [hget_append, if_neg hge', hsub'] at hvb'
              exact hu v' ⟨hv', hvb'⟩
        · intro dc v hdc hv hbit
          cases dc with
          | zero =>
            rw [Nat.zero_mul, Nat.zero_add, hget_append, if_pos hv] at hbit
            have h0 := hnc0 v hv hbit
            simpa [c0] using h0
          | succ dc =>
            have hge : ¬ ((dc + 1) * n + v < n) := by nlinarith
            have hsub : (dc + 1) * n + v - n = dc * n + v := by rw [Nat.succ_mul]; omega
            rw [hget_append, if_neg hge, hsub] at hbit
            have h1 := hnc1 dc v (by omega) hv hbit
            have hr1 := hrow1 v hv
            rw [h1.1] at hr1
            have hrv : row.getD v false = false := by
              cases h : row.getD v false with | false => rfl | true => rw [h] at hr1; simp at hr1
            have hidx_eq : (n - cRem + dc) * n + v = (n - (cRem + 1) + (dc + 1)) * n + v := by
              congr 1; congr 1; omega
            have hidx_lt : (n - cRem + dc) * n + v < n * n := by
              have : n - cRem + dc < n := by omega
              nlinarith
            have hg1 := hgrid1 ((n - cRem + dc) * n + v) hidx_lt
            rw [h1.2] at hg1
            have hgv : grid.getD ((n - cRem + dc) * n + v) false = false := by
              cases h : grid.getD ((n - cRem + dc) * n + v) false with | false => rfl | true => rw [h] at hg1; simp at hg1
            rw [hidx_eq] at hgv
            exact ⟨hrv, hgv⟩
        · intro dc₁ dc₂ v hdc₁ hdc₂ hv hb₁ hb₂
          cases dc₁ with
          | zero =>
            cases dc₂ with
            | zero => rfl
            | succ dc₂ =>
              rw [Nat.zero_mul, Nat.zero_add, hget_append, if_pos hv] at hb₁
              have hge : ¬ ((dc₂ + 1) * n + v < n) := by nlinarith
              have hsub : (dc₂ + 1) * n + v - n = dc₂ * n + v := by rw [Nat.succ_mul]; omega
              rw [hget_append, if_neg hge, hsub] at hb₂
              have h1 := (hnc1 dc₂ v (by omega) hv hb₂).1
              have hr1 := hrow1 v hv
              simp only [Nat.sub_self, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and] at hr1; rw [hb₁, Bool.or_true] at hr1; rw [hr1] at h1; cases h1
          | succ dc₁ =>
            cases dc₂ with
            | zero =>
              rw [Nat.zero_mul, Nat.zero_add, hget_append, if_pos hv] at hb₂
              have hge : ¬ ((dc₁ + 1) * n + v < n) := by nlinarith
              have hsub : (dc₁ + 1) * n + v - n = dc₁ * n + v := by rw [Nat.succ_mul]; omega
              rw [hget_append, if_neg hge, hsub] at hb₁
              have h1 := (hnc1 dc₁ v (by omega) hv hb₁).1
              have hr1 := hrow1 v hv
              simp only [Nat.sub_self, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and] at hr1; rw [hb₂, Bool.or_true] at hr1; rw [hr1] at h1; cases h1
            | succ dc₂ =>
              have hge1 : ¬ ((dc₁ + 1) * n + v < n) := by nlinarith
              have hsub1 : (dc₁ + 1) * n + v - n = dc₁ * n + v := by rw [Nat.succ_mul]; omega
              have hge2 : ¬ ((dc₂ + 1) * n + v < n) := by nlinarith
              have hsub2 : (dc₂ + 1) * n + v - n = dc₂ * n + v := by rw [Nat.succ_mul]; omega
              rw [hget_append, if_neg hge1, hsub1] at hb₁
              rw [hget_append, if_neg hge2, hsub2] at hb₂
              exact congrArg Nat.succ (hrowcol1 dc₁ dc₂ v (by omega) (by omega) hv hb₁ hb₂)
        · intro idx hidx
          rw [hgrid' idx hidx, hgrid1 idx hidx]
          have hcn_eq : (n - cRem) * n = c0 * n + n := by
            have : n - cRem = c0 + 1 := by omega
            rw [this, Nat.succ_mul]
          by_cases hlt1 : idx < c0 * n
          · have h1 : ¬ ((n - cRem) * n ≤ idx) := by omega
            have h2 : ¬ (c0 * n + (n - n) ≤ idx ∧ idx < c0 * n + n) := by omega
            have h3 : ¬ (c0 * n ≤ idx) := by omega
            simp only [h1, h2, h3, c0, false_and, and_false, decide_false, Bool.false_and, Bool.or_false]
          · by_cases hlt2 : idx < c0 * n + n
            · have h1 : ¬ ((n - cRem) * n ≤ idx) := by omega
              have h2 : c0 * n + (n - n) ≤ idx ∧ idx < c0 * n + n := by omega
              have h3 : c0 * n ≤ idx := by omega
              have hsub : idx - c0 * n < n := by omega
              simp only [h1, h2, h3, hget_append, hsub, c0, Nat.sub_self, Nat.add_zero, true_and, and_true, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, ite_true, Bool.or_assoc]
            · have h1 : (n - cRem) * n ≤ idx := by omega
              have h2 : ¬ (c0 * n + (n - n) ≤ idx ∧ idx < c0 * n + n) := by omega
              have h3 : c0 * n ≤ idx := by omega
              have hge : ¬ (idx - c0 * n < n) := by omega
              have hsub : idx - c0 * n - n = idx - (n - cRem) * n := by omega
              simp only [h1, h2, h3, hget_append, hge, hsub, c0, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, ite_false]
    · rintro ⟨chunk, hcl, hrem, huniq, hnc, hrowcol, hgl', hgrid'⟩
      let ch0 := chunk.take n
      let ch1 := chunk.drop n
      have hcl0 : ch0.length = n := by
        simp only [ch0, List.length_take]
        have : n ≤ chunk.length := by rw [hcl, Nat.succ_mul]; omega
        omega
      have hcl1 : ch1.length = cRem * n := by
        simp only [ch1, List.length_drop, hcl, Nat.succ_mul]; omega
      have hsplit : chunk = ch0 ++ ch1 := (List.take_append_drop n chunk).symm
      have hch0_get : ∀ v : ℕ, v < n → ch0.getD v false = chunk.getD v false := by
        intro v hv
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [hcl, Nat.succ_mul]; omega)]
        simp [ch0]
      have hch1_get : ∀ i : ℕ, ch1.getD i false = chunk.getD (n + i) false := by
        intro i
        by_cases hi : i < ch1.length
        · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rw [hcl, Nat.succ_mul]; omega)]
          simp [ch1]
        · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [hcl, Nat.succ_mul]; omega)]
      let row1 : List Bool := List.ofFn fun v : Fin n => row.getD v.val false || ch0.getD v.val false
      let grid1 : List Bool := List.ofFn fun idx : Fin (n * n) =>
        grid.getD idx.val false || (decide (c0 * n ≤ idx.val ∧ idx.val < c0 * n + n) && ch0.getD (idx.val - c0 * n) false)
      have hcell : stepCell n c0 n row grid false rem = some (row1, grid1, ch1 ++ rem') := by
        rw [stepCell_spec n c0 n row grid false rem row1 grid1 (ch1 ++ rem') le_rfl hrl hgl hc0]
        refine ⟨ch0, hcl0, by rw [hrem, hsplit, List.append_assoc], (fun h => by cases h), ?_, ?_,
          by simp [row1], by simp [grid1], ?_, ?_⟩
        · intro _
          rcases huniq 0 (by omega) with ⟨v, ⟨hv, hvb⟩, hu⟩
          refine ⟨v, ⟨hv, by rw [hch0_get v hv]; simpa using hvb⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
          rw [hch0_get v' hv'] at hvb'
          exact hu v' ⟨hv', by simpa using hvb'⟩
        · intro j hj hjb
          rw [hch0_get j hj] at hjb
          simpa [c0] using hnc 0 j (by omega) hj (by simpa using hjb)
        · intro v hv
          rw [List.getD_eq_getElem _ _ (by simp [row1, hv])]
          simp [row1]
        · intro idx hidx
          rw [List.getD_eq_getElem _ _ (by simp [grid1, hidx])]
          simp [grid1]
      rw [hcell]
      rw [stepRow_spec n cRem row1 grid1 (ch1 ++ rem') grid' rem' (by omega) (by simp [row1]) (by simp [grid1])]
      refine ⟨ch1, hcl1, rfl, ?_, ?_, ?_, hgl', ?_⟩
      · intro dc hdc
        rcases huniq (dc + 1) (by omega) with ⟨v, ⟨hv, hvb⟩, hu⟩
        have hidx : n + (dc * n + v) = (dc + 1) * n + v := by rw [Nat.succ_mul]; omega
        refine ⟨v, ⟨hv, by rw [hch1_get, hidx]; exact hvb⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
        have hidx' : n + (dc * n + v') = (dc + 1) * n + v' := by rw [Nat.succ_mul]; omega
        rw [hch1_get, hidx'] at hvb'
        exact hu v' ⟨hv', hvb'⟩
      · intro dc v hdc hv hbit
        have hidx : n + (dc * n + v) = (dc + 1) * n + v := by rw [Nat.succ_mul]; omega
        rw [hch1_get, hidx] at hbit
        have hbase := hnc (dc + 1) v (by omega) hv hbit
        constructor
        · rw [List.getD_eq_getElem _ _ (by simp [row1, hv])]
          simp only [row1, List.getElem_ofFn, hbase.1, Bool.false_or]
          cases h0 : ch0.getD v false with
          | false => rfl
          | true =>
            rw [hch0_get v hv] at h0
            have := hrowcol 0 (dc + 1) v (by omega) (by omega) hv (by simpa using h0) hbit
            omega
        · have hgi_lt : (n - cRem + dc) * n + v < n * n := by
            have : n - cRem + dc < n := by omega
            nlinarith
          have hgrid1_get : grid1.getD ((n - cRem + dc) * n + v) false =
              (grid.getD ((n - cRem + dc) * n + v) false ||
                (decide (c0 * n ≤ (n - cRem + dc) * n + v ∧ (n - cRem + dc) * n + v < c0 * n + n) &&
                  ch0.getD ((n - cRem + dc) * n + v - c0 * n) false)) := by
            rw [List.getD_eq_getElem _ _ (by simp [grid1, hgi_lt])]; simp [grid1]
          rw [hgrid1_get]
          have hge : ¬ ((n - cRem + dc) * n + v < c0 * n + n) := by
            have hmul : (c0 + 1) * n ≤ (n - cRem + dc) * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at hmul; omega
          have heq_idx : (n - cRem + dc) * n + v = (n - (cRem + 1) + (dc + 1)) * n + v := by
            congr 1; congr 1; omega
          simp only [hge, and_false, decide_false, Bool.false_and, Bool.or_false]
          rw [heq_idx]; exact hbase.2
      · intro dc₁ dc₂ v hdc₁ hdc₂ hv hb₁ hb₂
        have hidx1 : n + (dc₁ * n + v) = (dc₁ + 1) * n + v := by rw [Nat.succ_mul]; omega
        have hidx2 : n + (dc₂ * n + v) = (dc₂ + 1) * n + v := by rw [Nat.succ_mul]; omega
        rw [hch1_get, hidx1] at hb₁
        rw [hch1_get, hidx2] at hb₂
        have := hrowcol (dc₁ + 1) (dc₂ + 1) v (by omega) (by omega) hv hb₁ hb₂
        omega
      · intro idx hidx
        have hgrid1_get : grid1.getD idx false =
            (grid.getD idx false ||
              (decide (c0 * n ≤ idx ∧ idx < c0 * n + n) && ch0.getD (idx - c0 * n) false)) := by
          rw [List.getD_eq_getElem _ _ (by simp [grid1, hidx])]; simp [grid1]
        rw [hgrid' idx hidx, hgrid1_get]
        have hcn_eq : (n - cRem) * n = c0 * n + n := by
          have : n - cRem = c0 + 1 := by omega
          rw [this, Nat.succ_mul]
        by_cases hlt1 : idx < c0 * n
        · have h1 : ¬ (c0 * n ≤ idx ∧ idx < c0 * n + n) := by omega
          have h2 : ¬ ((n - cRem) * n ≤ idx) := by omega
          have h3 : ¬ (c0 * n ≤ idx) := by omega
          simp only [h1, h2, h3, c0, false_and, and_false, decide_false, Bool.false_and, Bool.or_false]
        · by_cases hlt2 : idx < c0 * n + n
          · have h1 : c0 * n ≤ idx ∧ idx < c0 * n + n := by omega
            have h2 : ¬ ((n - cRem) * n ≤ idx) := by omega
            have h3 : c0 * n ≤ idx := by omega
            have hsub : idx - c0 * n < n := by omega
            simp only [h1, h2, h3, hch0_get _ hsub, c0, true_and, and_true, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
          · have h1 : ¬ (idx < c0 * n + n) := by omega
            have h2 : (n - cRem) * n ≤ idx := by omega
            have h3 : c0 * n ≤ idx := by omega
            have hsub : n + (idx - (n - cRem) * n) = idx - c0 * n := by omega
            simp only [h1, h2, h3, hch1_get, hsub, c0, true_and, and_false, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]

lemma stepAllRows_spec (n : ℕ) :
    ∀ (rRem : ℕ) (grid : List Bool) (rem : BitString),
      grid.length = n * n →
      (stepAllRows n rRem grid rem = true ↔
        rem.length = rRem * (n * n) ∧
        (∀ dr c : ℕ, dr < rRem → c < n → ∃! v : ℕ, v < n ∧ rem.getD (dr * (n * n) + c * n + v) false = true) ∧
        (∀ dr c₁ c₂ v : ℕ, dr < rRem → c₁ < n → c₂ < n → v < n →
          rem.getD (dr * (n * n) + c₁ * n + v) false = true →
          rem.getD (dr * (n * n) + c₂ * n + v) false = true → c₁ = c₂) ∧
        (∀ dr₁ dr₂ c v : ℕ, dr₁ < rRem → dr₂ < rRem → c < n → v < n →
          rem.getD (dr₁ * (n * n) + c * n + v) false = true →
          rem.getD (dr₂ * (n * n) + c * n + v) false = true → dr₁ = dr₂) ∧
        (∀ dr c v : ℕ, dr < rRem → c < n → v < n →
          rem.getD (dr * (n * n) + c * n + v) false = true → grid.getD (c * n + v) false = false))
  | 0, grid, rem, hgl => by
    simp only [stepAllRows, Nat.zero_mul, List.isEmpty_iff]
    constructor
    · rintro rfl; exact ⟨rfl, (fun _ _ h => by omega), (fun _ _ _ _ h => by omega),
        (fun _ _ _ _ h => by omega), fun _ _ _ h => by omega⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | rRem + 1, grid, rem, hgl => by
    simp only [stepAllRows]
    constructor
    · intro h
      cases hrow : stepRow n n (List.replicate n false) grid rem with
      | none => simp [hrow] at h
      | some res =>
        rcases res with ⟨grid1, rem1⟩
        simp only [hrow] at h
        have hspec1 := (stepRow_spec n n (List.replicate n false) grid rem grid1 rem1 le_rfl (by simp) hgl).mp hrow
        rcases hspec1 with ⟨ch0, hcl0, hrem0, huniq0, hnc0, hrowcol0, hgl1, hgrid1⟩
        have hspec2 := (stepAllRows_spec n rRem grid1 rem1 hgl1).mp h
        rcases hspec2 with ⟨hlen1, huniq1, hrowcol1, hcol1, hnc1⟩
        have hget_app : ∀ i : ℕ, rem.getD i false =
            if i < n * n then ch0.getD i false else rem1.getD (i - n * n) false := by
          intro i
          rw [hrem0]
          by_cases hi : i < n * n
          · rw [if_pos hi, List.getD_eq_getElem _ _ (by simp [hcl0]; omega),
              List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
          · rw [if_neg hi]
            by_cases hi2 : i < n * n + rem1.length
            · rw [List.getD_eq_getElem _ _ (by simp [hcl0]; omega),
                List.getElem_append_right (by omega)]
              simp only [hcl0]; rw [List.getD_eq_getElem _ _ (by omega)]
            · rw [List.getD_eq_default _ _ (by simp [hcl0]; omega),
                List.getD_eq_default _ _ (by omega)]
        refine ⟨by rw [hrem0, List.length_append, hcl0, hlen1, Nat.succ_mul]; omega, ?_, ?_, ?_, ?_⟩
        · intro dr c hdr hc
          cases dr with
          | zero =>
            rcases huniq0 c hc with ⟨v, ⟨hv, hvb⟩, hu⟩
            refine ⟨v, ⟨hv, ?_⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
            · have hlt : c * n + v < n * n := by nlinarith
              rw [Nat.zero_mul, Nat.zero_add, hget_app, if_pos hlt]; exact hvb
            · have hlt : c * n + v' < n * n := by nlinarith
              rw [Nat.zero_mul, Nat.zero_add, hget_app, if_pos hlt] at hvb'
              exact hu v' ⟨hv', hvb'⟩
          | succ dr =>
            rcases huniq1 dr c (by omega) hc with ⟨v, ⟨hv, hvb⟩, hu⟩
            have hge : ¬ ((dr + 1) * (n * n) + c * n + v < n * n) := by nlinarith
            have hsub : (dr + 1) * (n * n) + c * n + v - n * n = dr * (n * n) + c * n + v := by
              rw [Nat.succ_mul]; omega
            refine ⟨v, ⟨hv, ?_⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
            · rw [hget_app, if_neg hge, hsub]; exact hvb
            · have hge' : ¬ ((dr + 1) * (n * n) + c * n + v' < n * n) := by nlinarith
              have hsub' : (dr + 1) * (n * n) + c * n + v' - n * n = dr * (n * n) + c * n + v' := by
                rw [Nat.succ_mul]; omega
              rw [hget_app, if_neg hge', hsub'] at hvb'
              exact hu v' ⟨hv', hvb'⟩
        · intro dr c₁ c₂ v hdr hc₁ hc₂ hv hb₁ hb₂
          cases dr with
          | zero =>
            have hlt1 : c₁ * n + v < n * n := by nlinarith
            have hlt2 : c₂ * n + v < n * n := by nlinarith
            rw [Nat.zero_mul, Nat.zero_add, hget_app, if_pos hlt1] at hb₁
            rw [Nat.zero_mul, Nat.zero_add, hget_app, if_pos hlt2] at hb₂
            exact hrowcol0 c₁ c₂ v hc₁ hc₂ hv hb₁ hb₂
          | succ dr =>
            have hge1 : ¬ ((dr + 1) * (n * n) + c₁ * n + v < n * n) := by nlinarith
            have hge2 : ¬ ((dr + 1) * (n * n) + c₂ * n + v < n * n) := by nlinarith
            have hsub1 : (dr + 1) * (n * n) + c₁ * n + v - n * n = dr * (n * n) + c₁ * n + v := by
              rw [Nat.succ_mul]; omega
            have hsub2 : (dr + 1) * (n * n) + c₂ * n + v - n * n = dr * (n * n) + c₂ * n + v := by
              rw [Nat.succ_mul]; omega
            rw [hget_app, if_neg hge1, hsub1] at hb₁
            rw [hget_app, if_neg hge2, hsub2] at hb₂
            exact hrowcol1 dr c₁ c₂ v (by omega) hc₁ hc₂ hv hb₁ hb₂
        · intro dr₁ dr₂ c v hdr₁ hdr₂ hc hv hb₁ hb₂
          have hlt : c * n + v < n * n := by nlinarith
          cases dr₁ with
          | zero =>
            cases dr₂ with
            | zero => rfl
            | succ dr₂ =>
              rw [Nat.zero_mul, Nat.zero_add, hget_app, if_pos hlt] at hb₁
              have hge : ¬ ((dr₂ + 1) * (n * n) + c * n + v < n * n) := by nlinarith
              have hsub : (dr₂ + 1) * (n * n) + c * n + v - n * n = dr₂ * (n * n) + c * n + v := by
                rw [Nat.succ_mul]; omega
              rw [hget_app, if_neg hge, hsub] at hb₂
              have h1 := hnc1 dr₂ c v (by omega) hc hv hb₂
              have hg1 := hgrid1 (c * n + v) hlt
              simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and] at hg1; rw [hb₁, Bool.or_true] at hg1; rw [hg1] at h1; cases h1
          | succ dr₁ =>
            cases dr₂ with
            | zero =>
              rw [Nat.zero_mul, Nat.zero_add, hget_app, if_pos hlt] at hb₂
              have hge : ¬ ((dr₁ + 1) * (n * n) + c * n + v < n * n) := by nlinarith
              have hsub : (dr₁ + 1) * (n * n) + c * n + v - n * n = dr₁ * (n * n) + c * n + v := by
                rw [Nat.succ_mul]; omega
              rw [hget_app, if_neg hge, hsub] at hb₁
              have h1 := hnc1 dr₁ c v (by omega) hc hv hb₁
              have hg1 := hgrid1 (c * n + v) hlt
              simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and] at hg1; rw [hb₂, Bool.or_true] at hg1; rw [hg1] at h1; cases h1
            | succ dr₂ =>
              have hge1 : ¬ ((dr₁ + 1) * (n * n) + c * n + v < n * n) := by nlinarith
              have hge2 : ¬ ((dr₂ + 1) * (n * n) + c * n + v < n * n) := by nlinarith
              have hsub1 : (dr₁ + 1) * (n * n) + c * n + v - n * n = dr₁ * (n * n) + c * n + v := by
                rw [Nat.succ_mul]; omega
              have hsub2 : (dr₂ + 1) * (n * n) + c * n + v - n * n = dr₂ * (n * n) + c * n + v := by
                rw [Nat.succ_mul]; omega
              rw [hget_app, if_neg hge1, hsub1] at hb₁
              rw [hget_app, if_neg hge2, hsub2] at hb₂
              exact congrArg Nat.succ (hcol1 dr₁ dr₂ c v (by omega) (by omega) hc hv hb₁ hb₂)
        · intro dr c v hdr hc hv hb
          have hlt : c * n + v < n * n := by nlinarith
          cases dr with
          | zero =>
            rw [Nat.zero_mul, Nat.zero_add, hget_app, if_pos hlt] at hb
            simpa using (hnc0 c v hc hv hb).2
          | succ dr =>
            have hge : ¬ ((dr + 1) * (n * n) + c * n + v < n * n) := by nlinarith
            have hsub : (dr + 1) * (n * n) + c * n + v - n * n = dr * (n * n) + c * n + v := by
              rw [Nat.succ_mul]; omega
            rw [hget_app, if_neg hge, hsub] at hb
            have h1 := hnc1 dr c v (by omega) hc hv hb
            have hg1 := hgrid1 (c * n + v) hlt
            rw [h1] at hg1
            cases h : grid.getD (c * n + v) false with | false => rfl | true => rw [h] at hg1; simp at hg1
    · rintro ⟨hlen, huniq, hrowcol, hcol, hnc⟩
      let ch0 := rem.take (n * n)
      let rem1 := rem.drop (n * n)
      have hcl0 : ch0.length = n * n := by
        simp only [ch0, List.length_take, hlen, Nat.succ_mul]; omega
      have hlen1 : rem1.length = rRem * (n * n) := by
        simp only [rem1, List.length_drop, hlen, Nat.succ_mul]; omega
      have hch0_get : ∀ i : ℕ, i < n * n → ch0.getD i false = rem.getD i false := by
        intro i hi
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [hlen, Nat.succ_mul]; omega)]
        simp [ch0]
      have hrem1_get : ∀ i : ℕ, rem1.getD i false = rem.getD (n * n + i) false := by
        intro i
        by_cases hi : i < rem1.length
        · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rw [hlen, Nat.succ_mul]; omega)]
          simp [rem1]
        · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [hlen, Nat.succ_mul]; omega)]
      let grid1 : List Bool := List.ofFn fun idx : Fin (n * n) =>
        grid.getD idx.val false || ch0.getD idx.val false
      have hrow : stepRow n n (List.replicate n false) grid rem = some (grid1, rem1) := by
        rw [stepRow_spec n n (List.replicate n false) grid rem grid1 rem1 le_rfl (by simp) hgl]
        refine ⟨ch0, hcl0, (List.take_append_drop (n * n) rem).symm, ?_, ?_, ?_, by simp [grid1], ?_⟩
        · intro c hc
          rcases huniq 0 c (by omega) hc with ⟨v, ⟨hv, hvb⟩, hu⟩
          have hlt : c * n + v < n * n := by nlinarith
          refine ⟨v, ⟨hv, by rw [hch0_get _ hlt]; simpa using hvb⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
          have hlt' : c * n + v' < n * n := by nlinarith
          rw [hch0_get _ hlt'] at hvb'
          exact hu v' ⟨hv', by simpa using hvb'⟩
        · intro c v hc hv hb
          have hlt : c * n + v < n * n := by nlinarith
          rw [hch0_get _ hlt] at hb
          refine ⟨?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
          · simpa using hnc 0 c v (by omega) hc hv (by simpa using hb)
        · intro c₁ c₂ v hc₁ hc₂ hv hb₁ hb₂
          have hlt1 : c₁ * n + v < n * n := by nlinarith
          have hlt2 : c₂ * n + v < n * n := by nlinarith
          rw [hch0_get _ hlt1] at hb₁
          rw [hch0_get _ hlt2] at hb₂
          exact hrowcol 0 c₁ c₂ v (by omega) hc₁ hc₂ hv (by simpa using hb₁) (by simpa using hb₂)
        · intro idx hidx
          rw [List.getD_eq_getElem _ _ (by simp [grid1, hidx])]
          simp [grid1]
      rw [hrow]
      rw [stepAllRows_spec n rRem grid1 rem1 (by simp [grid1])]
      refine ⟨hlen1, ?_, ?_, ?_, ?_⟩
      · intro dr c hdr hc
        rcases huniq (dr + 1) c (by omega) hc with ⟨v, ⟨hv, hvb⟩, hu⟩
        have hidx : n * n + (dr * (n * n) + c * n + v) = (dr + 1) * (n * n) + c * n + v := by
          rw [Nat.succ_mul]; omega
        refine ⟨v, ⟨hv, by rw [hrem1_get, hidx]; exact hvb⟩, fun v' ⟨hv', hvb'⟩ => ?_⟩
        have hidx' : n * n + (dr * (n * n) + c * n + v') = (dr + 1) * (n * n) + c * n + v' := by
          rw [Nat.succ_mul]; omega
        rw [hrem1_get, hidx'] at hvb'
        exact hu v' ⟨hv', hvb'⟩
      · intro dr c₁ c₂ v hdr hc₁ hc₂ hv hb₁ hb₂
        have hidx1 : n * n + (dr * (n * n) + c₁ * n + v) = (dr + 1) * (n * n) + c₁ * n + v := by
          rw [Nat.succ_mul]; omega
        have hidx2 : n * n + (dr * (n * n) + c₂ * n + v) = (dr + 1) * (n * n) + c₂ * n + v := by
          rw [Nat.succ_mul]; omega
        rw [hrem1_get, hidx1] at hb₁
        rw [hrem1_get, hidx2] at hb₂
        exact hrowcol (dr + 1) c₁ c₂ v (by omega) hc₁ hc₂ hv hb₁ hb₂
      · intro dr₁ dr₂ c v hdr₁ hdr₂ hc hv hb₁ hb₂
        have hidx1 : n * n + (dr₁ * (n * n) + c * n + v) = (dr₁ + 1) * (n * n) + c * n + v := by
          rw [Nat.succ_mul]; omega
        have hidx2 : n * n + (dr₂ * (n * n) + c * n + v) = (dr₂ + 1) * (n * n) + c * n + v := by
          rw [Nat.succ_mul]; omega
        rw [hrem1_get, hidx1] at hb₁
        rw [hrem1_get, hidx2] at hb₂
        have := hcol (dr₁ + 1) (dr₂ + 1) c v (by omega) (by omega) hc hv hb₁ hb₂
        omega
      · intro dr c v hdr hc hv hb
        have hidx : n * n + (dr * (n * n) + c * n + v) = (dr + 1) * (n * n) + c * n + v := by
          rw [Nat.succ_mul]; omega
        rw [hrem1_get, hidx] at hb
        have hlt : c * n + v < n * n := by nlinarith
        rw [List.getD_eq_getElem _ _ (by simp [grid1, hlt])]
        simp only [grid1, List.getElem_ofFn, hnc (dr + 1) c v (by omega) hc hv hb, Bool.false_or]
        cases h0 : ch0.getD (c * n + v) false with
        | false => rfl
        | true =>
          rw [hch0_get _ hlt] at h0
          have := hcol 0 (dr + 1) c v (by omega) (by omega) hc hv (by simpa using h0) hb
          omega

lemma stepAllRows_iff_valid (n : ℕ) (w : BitString) :
    stepAllRows n n (List.replicate (n * n) false) w = true ↔ IsValidLatinBits n w := by
  rw [stepAllRows_spec n n (List.replicate (n * n) false) w (by simp)]
  unfold IsValidLatinBits
  have hpow : n * (n * n) = n ^ 3 := by ring
  rw [hpow]
  constructor
  · rintro ⟨hlen, huniq, hrowcol, hcol, _⟩
    refine ⟨hlen, fun r c => ?_, fun r c₁ c₂ v h1 h2 => ?_, fun r₁ r₂ c v h1 h2 => ?_⟩
    · rcases huniq r.val c.val r.isLt c.isLt with ⟨v, ⟨hv, hvb⟩, hu⟩
      exact ⟨⟨v, hv⟩, hvb, fun v' hv' => Fin.ext (hu v'.val ⟨v'.isLt, hv'⟩)⟩
    · exact Fin.ext (hrowcol r.val c₁.val c₂.val v.val r.isLt c₁.isLt c₂.isLt v.isLt h1 h2)
    · exact Fin.ext (hcol r₁.val r₂.val c.val v.val r₁.isLt r₂.isLt c.isLt v.isLt h1 h2)
  · rintro ⟨hlen, huniq, hrowcol, hcol⟩
    refine ⟨hlen, fun dr c hdr hc => ?_, fun dr c₁ c₂ v hdr hc₁ hc₂ hv h1 h2 => ?_,
      fun dr₁ dr₂ c v hdr₁ hdr₂ hc hv h1 h2 => ?_, fun dr c v hdr hc hv _ => ?_⟩
    · rcases huniq ⟨dr, hdr⟩ ⟨c, hc⟩ with ⟨v, hvb, hu⟩
      exact ⟨v.val, ⟨v.isLt, hvb⟩, fun v' ⟨hv', hvb'⟩ => congrArg Fin.val (hu ⟨v', hv'⟩ hvb')⟩
    · exact congrArg Fin.val (hrowcol ⟨dr, hdr⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨v, hv⟩ h1 h2)
    · exact congrArg Fin.val (hcol ⟨dr₁, hdr₁⟩ ⟨dr₂, hdr₂⟩ ⟨c, hc⟩ ⟨v, hv⟩ h1 h2)
    · have hlt : c * n + v < n * n := by nlinarith
      rw [List.getD_eq_getElem _ _ (by simp [hlt])]; simp


-- Step 3C: Latin-square verifier TM (to be appended to part3.lean)

inductive LatinQ where
  | init
  | parseXTag
  | parseXBit
  | parseSep
  | checkZero
  | rewindInitX
  | rewindInitRow
  | gridOuter
  | gridInner
  | gridRewindX
  | gridDoneRewindRow
  | gridDoneRewindGrid
  | nextRow
  | checkRow
  | cellLoop (seenOne : Bool)
  | rewindRowCell
  | resetRow
  | resetRowRewindGrid

def latinQEquiv : LatinQ ≃ Fin 19 where
  toFun
    | .init => 0
    | .parseXTag => 1
    | .parseXBit => 2
    | .parseSep => 3
    | .checkZero => 4
    | .rewindInitX => 5
    | .rewindInitRow => 6
    | .gridOuter => 7
    | .gridInner => 8
    | .gridRewindX => 9
    | .gridDoneRewindRow => 10
    | .gridDoneRewindGrid => 11
    | .nextRow => 12
    | .checkRow => 13
    | .cellLoop false => 14
    | .cellLoop true => 15
    | .rewindRowCell => 16
    | .resetRow => 17
    | .resetRowRewindGrid => 18
  invFun := fun v =>
    match v.val with
    | 0 => .init
    | 1 => .parseXTag
    | 2 => .parseXBit
    | 3 => .parseSep
    | 4 => .checkZero
    | 5 => .rewindInitX
    | 6 => .rewindInitRow
    | 7 => .gridOuter
    | 8 => .gridInner
    | 9 => .gridRewindX
    | 10 => .gridDoneRewindRow
    | 11 => .gridDoneRewindGrid
    | 12 => .nextRow
    | 13 => .checkRow
    | 14 => .cellLoop false
    | 15 => .cellLoop true
    | 16 => .rewindRowCell
    | 17 => .resetRow
    | _ => .resetRowRewindGrid
  left_inv := by
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b | _ | _ | _) <;>
      first | rfl | (cases b <;> rfl)
  right_inv := by
    rintro ⟨v, hv⟩
    interval_cases v <;> rfl

instance instFintypeLatinQ : Fintype LatinQ :=
  Fintype.ofEquiv _ latinQEquiv.symm

def lX : Fin 3 := ⟨0, by omega⟩
def lRow : Fin 3 := ⟨1, by omega⟩
def lGrid : Fin 3 := ⟨2, by omega⟩

def lBlank : Fin 4 := 0
def l0 : Fin 4 := 1
def l1 : Fin 4 := 2
def lMark : Fin 4 := 3
def lBit (b : Bool) : Fin 4 := if b then l1 else l0
def lStay : Fin 3 → Direction := fun _ => .stay

def latinTable (st : LatinQ) (inSym : InputSymbol) (syms : Fin 3 → Fin 4) :
    Action LatinQ 3 3 :=
  match st with
  | .init =>
    .proceed .parseXTag .forward (fun _ => lMark) (fun _ => .forward) none
  | .parseXTag =>
    match inSym with
    | .digit true => .proceed .parseXBit .forward syms lStay none
    | .digit false => .proceed .parseSep .forward syms lStay none
    | _ => .finish false
  | .parseXBit =>
    match inSym with
    | .digit true =>
      .proceed .parseXTag .forward
        (fun j => if j = lX ∨ j = lRow then l0 else syms j)
        (fun j => if j = lX ∨ j = lRow then .forward else .stay) none
    | _ => .finish false
  | .parseSep =>
    match inSym with
    | .digit false =>
      .proceed .checkZero .forward syms
        (fun j => if j = lX ∨ j = lRow then .back else .stay) none
    | _ => .finish false
  | .checkZero =>
    if syms lX = lMark then
      match inSym with
      | .afterInput => .finish true
      | _ => .finish false
    else
      .proceed .rewindInitX .stay syms lStay none
  | .rewindInitX =>
    if syms lX = lMark then
      .proceed .rewindInitRow .stay syms lStay none
    else
      .proceed .rewindInitX .stay syms (upd lStay lX .back) none
  | .rewindInitRow =>
    if syms lRow = lMark then
      .proceed .gridOuter .stay syms (upd lStay lRow .forward) none
    else
      .proceed .rewindInitRow .stay syms (upd lStay lRow .back) none
  | .gridOuter =>
    if syms lRow = lBlank then
      .proceed .gridDoneRewindRow .stay syms
        (fun j => if j = lRow ∨ j = lGrid then .back else .stay) none
    else
      .proceed .gridInner .stay syms (upd lStay lX .forward) none
  | .gridInner =>
    if syms lX = lBlank then
      .proceed .gridRewindX .stay syms (upd lStay lX .back) none
    else
      .proceed .gridInner .stay
        (upd syms lGrid l0)
        (fun j => if j = lX ∨ j = lGrid then .forward else .stay) none
  | .gridRewindX =>
    if syms lX = lMark then
      .proceed .gridOuter .stay syms (upd lStay lRow .forward) none
    else
      .proceed .gridRewindX .stay syms (upd lStay lX .back) none
  | .gridDoneRewindRow =>
    if syms lRow = lMark then
      .proceed .gridDoneRewindGrid .stay syms lStay none
    else
      .proceed .gridDoneRewindRow .stay syms (upd lStay lRow .back) none
  | .gridDoneRewindGrid =>
    if syms lGrid = lMark then
      .proceed .nextRow .stay syms lStay none
    else
      .proceed .gridDoneRewindGrid .stay syms (upd lStay lGrid .back) none
  | .nextRow =>
    .proceed .checkRow .stay syms (upd lStay lX .forward) none
  | .checkRow =>
    if syms lX = lBlank then
      match inSym with
      | .afterInput => .finish true
      | _ => .finish false
    else
      .proceed (.cellLoop false) .stay syms
        (fun j => if j = lRow ∨ j = lGrid then .forward else .stay) none
  | .cellLoop seenOne =>
    if syms lRow = lBlank then
      if seenOne then
        if syms lGrid = lBlank then
          .proceed .resetRow .stay syms
            (fun j => if j = lRow ∨ j = lGrid then .back else .stay) none
        else
          .proceed .rewindRowCell .stay syms (upd lStay lRow .back) none
      else .finish false
    else
      match inSym with
      | .digit false =>
        .proceed (.cellLoop seenOne) .forward syms
          (fun j => if j = lRow ∨ j = lGrid then .forward else .stay) none
      | .digit true =>
        if seenOne || decide (syms lRow = l1) || decide (syms lGrid = l1) then
          .finish false
        else
          .proceed (.cellLoop true) .forward
            (fun j => if j = lRow ∨ j = lGrid then l1 else syms j)
            (fun j => if j = lRow ∨ j = lGrid then .forward else .stay) none
      | _ => .finish false
  | .rewindRowCell =>
    if syms lRow = lMark then
      .proceed (.cellLoop false) .stay syms (upd lStay lRow .forward) none
    else
      .proceed .rewindRowCell .stay syms (upd lStay lRow .back) none
  | .resetRow =>
    if syms lRow = lMark then
      .proceed .resetRowRewindGrid .stay syms lStay none
    else
      .proceed .resetRow .stay (upd syms lRow l0) (upd lStay lRow .back) none
  | .resetRowRewindGrid =>
    if syms lGrid = lMark then
      .proceed .nextRow .stay syms lStay none
    else
      .proceed .resetRowRewindGrid .stay syms (upd lStay lGrid .back) none

abbrev latinTM : TM where
  Q := LatinQ
  finQ := instFintypeLatinQ
  init := .init
  a := 3
  k := 3
  table := latinTable

def LHasTape (bs : BitString) (cell : ℤ → Fin 4) : Prop :=
  cell 0 = lMark ∧
  (∀ i : ℤ, i < 0 → cell i = lBlank) ∧
  (∀ (i : ℕ) (hi : i < bs.length), cell ((i : ℤ) + 1) = lBit bs[i]) ∧
  (∀ i : ℤ, (bs.length : ℤ) < i → cell i = lBlank)

lemma lHasTape_empty : LHasTape [] (fun i => if i = 0 then lMark else lBlank) := by
  refine ⟨by simp, fun i hi => by simp [show i ≠ 0 by omega], fun i hi => by simp at hi,
    fun i hi => by simp at hi; simp [show i ≠ 0 by omega]⟩

lemma lHasTape_append_bit {bs : BitString} {cell : ℤ → Fin 4}
    (ht : LHasTape bs cell) (b : Bool) :
    LHasTape (bs ++ [b]) (fun i => if i = (bs.length : ℤ) + 1 then lBit b else cell i) := by
  rcases ht with ⟨h0, hneg, hmid, hhi⟩
  refine ⟨by dsimp only; rw [if_neg (by omega)]; exact h0,
    fun i hi => by dsimp only; rw [if_neg (by omega)]; exact hneg i hi,
    fun i hi => by
      dsimp only
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < bs.length
      · rw [if_neg (by omega), List.getElem_append_left hlt]; exact hmid i hlt
      · have heq : i = bs.length := by omega
        subst heq; rw [if_pos rfl]; simp,
    fun i hi => by
      dsimp only
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hi
      rw [if_neg (by omega)]; exact hhi i (by omega)⟩

lemma lHasTape_set {bs : BitString} {cell : ℤ → Fin 4}
    (ht : LHasTape bs cell) {idx : ℕ} (hidx : idx < bs.length) (b : Bool) :
    LHasTape (bs.set idx b) (fun i => if i = (idx : ℤ) + 1 then lBit b else cell i) := by
  rcases ht with ⟨h0, hneg, hmid, hhi⟩
  refine ⟨by dsimp only; rw [if_neg (by omega)]; exact h0,
    fun i hi => by dsimp only; rw [if_neg (by omega)]; exact hneg i hi,
    fun i hi => by
      dsimp only
      simp only [List.length_set] at hi
      rw [List.getElem_set]
      by_cases heq : idx = i
      · subst heq; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (by omega), if_neg heq]; exact hmid i hi,
    fun i hi => by
      dsimp only
      simp only [List.length_set] at hi
      rw [if_neg (by omega)]; exact hhi i hi⟩

lemma lCells_unchanged (z : Config latinTM) :
    (fun j i => if i = z.heads j then z.cells j (z.heads j) else z.cells j i) = z.cells := by
  funext j i
  split_ifs with h
  · subst h; rfl
  · rfl

lemma lCells_update_one (z : Config latinTM) (t : Fin 3) (v : Fin 4) :
    (fun j i => if i = z.heads j then upd (fun j => z.cells j (z.heads j)) t v j else z.cells j i) =
    upd z.cells t (fun i => if i = z.heads t then v else z.cells t i) := by
  funext j i
  by_cases hj : j.val = t.val
  · have hjeq : j = t := Fin.ext hj; subst hjeq; simp [upd]
  · simp only [upd, if_neg hj]
    split_ifs with h
    · subst h; rfl
    · rfl

lemma lHeads_update_one (z : Config latinTM) (t : Fin 3) (d : Direction) :
    (fun j => moved (z.heads j) (upd lStay t d j)) =
    upd z.heads t (moved (z.heads t) d) := by
  funext j
  by_cases hj : j.val = t.val
  · have hjeq : j = t := Fin.ext hj; subst hjeq; simp [upd]
  · simp [upd, hj, lStay, moved]

lemma fin3_eq (j : Fin 3) : j = lX ∨ j = lRow ∨ j = lGrid := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma l_ne_xr : lX ≠ lRow := by decide
lemma l_ne_xg : lX ≠ lGrid := by decide
lemma l_ne_rg : lRow ≠ lGrid := by decide
lemma l_ne_rx : lRow ≠ lX := by decide
lemma l_ne_gx : lGrid ≠ lX := by decide
lemma l_ne_gr : lGrid ≠ lRow := by decide

lemma lBit_ne_mark (b : Bool) : lBit b ≠ lMark := by cases b <;> decide
lemma lBit_ne_blank (b : Bool) : lBit b ≠ lBlank := by cases b <;> decide

lemma latin_rewindInitX (y : BitString) (xs : BitString) :
    ∀ (k : ℕ) (z : Config latinTM),
      k ≤ xs.length → z.state = .rewindInitX →
      LHasTape xs (z.cells lX) → z.heads lX = (k : ℤ) →
      Reaches latinTM y (k + 1) z
        ⟨.rewindInitRow, z.inputPos, upd z.heads lX 0, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells lX (z.heads lX) = lMark := by rw [hhd]; exact htap.1
    have hstep : stepCfg latinTM y z =
        some ⟨.rewindInitRow, z.inputPos, upd z.heads lX 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true, lStay]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      funext j; by_cases hj : j.val = lX.val
      · have : j = lX := Fin.ext hj; subst this; simp [upd, hhd, moved]
      · simp [upd, hj, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells lX (z.heads lX) ≠ lMark := by
      have hpos : z.heads lX = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k (by omega)]; exact lBit_ne_mark _
    let z1 : Config latinTM := ⟨.rewindInitX, z.inputPos, upd z.heads lX (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lX .back
      simpa [z1, hhd, moved] using this
    have ih := latin_rewindInitX y xs k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot; simpa [z1, upd_idem] using htot
lemma latin_rewindInitRow (y : BitString) (rs : BitString) :
    ∀ (k : ℕ) (z : Config latinTM),
      k ≤ rs.length → z.state = .rewindInitRow →
      LHasTape rs (z.cells lRow) → z.heads lRow = (k : ℤ) →
      Reaches latinTM y (k + 1) z
        ⟨.gridOuter, z.inputPos, upd z.heads lRow 1, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells lRow (z.heads lRow) = lMark := by rw [hhd]; exact htap.1
    have hstep : stepCfg latinTM y z =
        some ⟨.gridOuter, z.inputPos, upd z.heads lRow 1, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lRow .forward
      simpa [hhd, moved] using this
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells lRow (z.heads lRow) ≠ lMark := by
      have hpos : z.heads lRow = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k (by omega)]; exact lBit_ne_mark _
    let z1 : Config latinTM := ⟨.rewindInitRow, z.inputPos, upd z.heads lRow (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lRow .back
      simpa [z1, hhd, moved] using this
    have ih := latin_rewindInitRow y rs k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot; simpa [z1, upd_idem] using htot
lemma latin_gridRewindX (y : BitString) (xs : BitString) :
    ∀ (k : ℕ) (z : Config latinTM),
      k ≤ xs.length → z.state = .gridRewindX →
      LHasTape xs (z.cells lX) → z.heads lX = (k : ℤ) →
      Reaches latinTM y (k + 1) z
        ⟨.gridOuter, z.inputPos, upd (upd z.heads lX 0) lRow (z.heads lRow + 1), z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells lX (z.heads lX) = lMark := by rw [hhd]; exact htap.1
    have hstep : stepCfg latinTM y z =
        some ⟨.gridOuter, z.inputPos, upd (upd z.heads lX 0) lRow (z.heads lRow + 1), z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lRow .forward
      rw [this]
      funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhd, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells lX (z.heads lX) ≠ lMark := by
      have hpos : z.heads lX = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k (by omega)]; exact lBit_ne_mark _
    let z1 : Config latinTM := ⟨.gridRewindX, z.inputPos, upd z.heads lX (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lX .back
      simpa [z1, hhd, moved] using this
    have ih := latin_gridRewindX y xs k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot
    convert htot using 2
    funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]

lemma latin_gridInner (y : BitString) (n : ℕ) :
    ∀ (rem : ℕ) (k : ℕ) (g : BitString) (z : Config latinTM),
      k + rem = n → z.state = .gridInner →
      LHasTape (List.replicate n false) (z.cells lX) → z.heads lX = (k : ℤ) + 1 →
      LHasTape g (z.cells lGrid) → z.heads lGrid = (g.length : ℤ) + 1 →
      ∃ cellG',
        Reaches latinTM y (rem + 1) z
          ⟨.gridRewindX, z.inputPos,
            upd (upd z.heads lX (n : ℤ)) lGrid (((g ++ List.replicate rem false).length : ℤ) + 1),
            upd z.cells lGrid cellG', z.outRev⟩ ∧
        LHasTape (g ++ List.replicate rem false) cellG'
  | 0, k, g, z, hkr, hst, htX, hhX, htG, hhG => by
    have hk : k = n := by omega
    subst k
    have hc : z.cells lX (z.heads lX) = lBlank := by
      rw [hhX]; exact htX.2.2.2 _ (by simp)
    have hstep : stepCfg latinTM y z =
        some ⟨.gridRewindX, z.inputPos,
          upd (upd z.heads lX (n : ℤ)) lGrid (((g ++ []).length : ℤ) + 1),
          upd z.cells lGrid (z.cells lGrid), z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · have := lHeads_update_one z lX .back
        rw [this]
        funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhX, hhG, moved]
      · rw [upd_eq_self]; exact lCells_unchanged z
    exact ⟨z.cells lGrid, by simpa using Reaches.step hstep, by simpa using htG⟩
  | rem + 1, k, g, z, hkr, hst, htX, hhX, htG, hhG => by
    have hne : z.cells lX (z.heads lX) ≠ lBlank := by
      rw [hhX, htX.2.2.1 k (by simp; omega)]; exact lBit_ne_blank _
    let cellG1 := fun i => if i = (g.length : ℤ) + 1 then lBit false else z.cells lGrid i
    let heads1 := upd (upd z.heads lX (((k + 1 : ℕ) : ℤ) + 1)) lGrid (((g ++ [false]).length : ℤ) + 1)
    let z1 : Config latinTM := ⟨.gridInner, z.inputPos, heads1, upd z.cells lGrid cellG1, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhX, hhG, moved] <;> (push_cast; omega)
      · have := lCells_update_one z lGrid l0
        simpa [z1, cellG1, lBit, hhG] using this
    have htG1 : LHasTape (g ++ [false]) (z1.cells lGrid) := by
      simp only [z1, upd_self]; exact lHasTape_append_bit htG false
    obtain ⟨cellG', hreach, htG'⟩ :=
      latin_gridInner y n rem (k + 1) (g ++ [false]) z1 (by omega) rfl
        (by simp [z1, upd_ne _ (show lX ≠ lGrid by decide), htX])
        (by simp [z1, heads1, upd_ne _ (show lX ≠ lGrid by decide), upd_self])
        htG1 (by simp [z1, heads1, upd_self])
    have happ : (g ++ [false]) ++ List.replicate rem false = g ++ List.replicate (rem + 1) false := by
      rw [List.append_assoc, List.replicate_succ]; rfl
    refine ⟨cellG', ?_, by rwa [happ] at htG'⟩
    have htot := (Reaches.step hstep).trans hreach
    have hlen : 1 + (rem + 1) = rem + 1 + 1 := by omega
    rw [hlen] at htot
    convert htot using 2
    · rw [happ]; funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]
    · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]

lemma latin_gridOuter (y : BitString) (n : ℕ) :
    ∀ (rem c : ℕ) (g : BitString) (z : Config latinTM),
      c + rem = n → z.state = .gridOuter →
      LHasTape (List.replicate n false) (z.cells lX) → z.heads lX = 0 →
      LHasTape (List.replicate n false) (z.cells lRow) → z.heads lRow = (c : ℤ) + 1 →
      LHasTape g (z.cells lGrid) → z.heads lGrid = (g.length : ℤ) + 1 →
      ∃ cellG',
        Reaches latinTM y (rem * (2 * n + 3) + 1) z
          ⟨.gridDoneRewindRow, z.inputPos,
            upd (upd z.heads lRow (n : ℤ)) lGrid ((g ++ List.replicate (rem * n) false).length : ℤ),
            upd z.cells lGrid cellG', z.outRev⟩ ∧
        LHasTape (g ++ List.replicate (rem * n) false) cellG'
  | 0, c, g, z, hcr, hst, htX, hhX, htR, hhR, htG, hhG => by
    have hc : c = n := by omega
    subst c
    have hcr0 : z.cells lRow (z.heads lRow) = lBlank := by
      rw [hhR]; exact htR.2.2.2 _ (by simp)
    have hstep : stepCfg latinTM y z =
        some ⟨.gridDoneRewindRow, z.inputPos,
          upd (upd z.heads lRow (n : ℤ)) lGrid ((g ++ []).length : ℤ),
          upd z.cells lGrid (z.cells lGrid), z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hcr0, ite_true]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhR, hhG, moved]
      · rw [upd_eq_self]; exact lCells_unchanged z
    exact ⟨z.cells lGrid, by simpa using Reaches.step hstep, by simpa using htG⟩
  | rem + 1, c, g, z, hcr, hst, htX, hhX, htR, hhR, htG, hhG => by
    have hne : z.cells lRow (z.heads lRow) ≠ lBlank := by
      rw [hhR, htR.2.2.1 c (by simp; omega)]; exact lBit_ne_blank _
    let z1 : Config latinTM := ⟨.gridInner, z.inputPos, upd z.heads lX 1, z.cells, z.outRev⟩
    have hstep1 : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lX .forward
      simpa [z1, hhX, moved] using this
    obtain ⟨cellG1, hr_in, htG1⟩ :=
      latin_gridInner y n n 0 g z1 (by omega) rfl htX (by simp [z1, upd_self]) htG
        (by simp [z1, upd_ne _ (show lGrid ≠ lX by decide), hhG])
    let z2 : Config latinTM :=
      ⟨.gridRewindX, z.inputPos,
        upd (upd z1.heads lX (n : ℤ)) lGrid (((g ++ List.replicate n false).length : ℤ) + 1),
        upd z1.cells lGrid cellG1, z.outRev⟩
    have hr_rx := latin_gridRewindX y (List.replicate n false) n z2 (by simp) rfl
      (by simp [z2, z1, upd_ne _ (show lX ≠ lGrid by decide), htX])
      (by simp [z2, upd_ne _ (show lX ≠ lGrid by decide), upd_self])
    let z3 : Config latinTM :=
      ⟨.gridOuter, z.inputPos, upd (upd z2.heads lX 0) lRow (z2.heads lRow + 1), z2.cells, z.outRev⟩
    have hhR3 : z3.heads lRow = ((c + 1 : ℕ) : ℤ) + 1 := by
      simp [z3, z2, z1, upd_self, upd_ne _ (show lRow ≠ lGrid by decide),
        upd_ne _ (show lRow ≠ lX by decide), hhR]
    obtain ⟨cellG', hr_out, htG'⟩ :=
      latin_gridOuter y n rem (c + 1) (g ++ List.replicate n false) z3 (by omega) rfl
        (by simp [z3, z2, z1, upd_ne _ (show lX ≠ lGrid by decide), htX])
        (by simp [z3, upd_ne _ (show lX ≠ lRow by decide), upd_self])
        (by simp [z3, z2, z1, upd_ne _ (show lRow ≠ lGrid by decide), htR]) hhR3
        (by simp [z3, z2, upd_self, htG1])
        (by simp [z3, z2, upd_ne _ (show lGrid ≠ lRow by decide),
          upd_ne _ (show lGrid ≠ lX by decide), upd_self])
    have happ : (g ++ List.replicate n false) ++ List.replicate (rem * n) false =
        g ++ List.replicate ((rem + 1) * n) false := by
      rw [List.append_assoc, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
    refine ⟨cellG', ?_, by rwa [happ] at htG'⟩
    have htot := (((Reaches.step hstep1).trans hr_in).trans hr_rx).trans hr_out
    have hlen : 1 + (n + 1) + (n + 1) + (rem * (2 * n + 3) + 1) = (rem + 1) * (2 * n + 3) + 1 := by
      ring
    rw [hlen] at htot
    convert htot using 2
    · rw [happ]; funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z3, z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhX]
    · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z3, z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]

lemma latin_gridDoneRewindRow (y : BitString) (rs : BitString) :
    ∀ (k : ℕ) (z : Config latinTM),
      k ≤ rs.length → z.state = .gridDoneRewindRow →
      LHasTape rs (z.cells lRow) → z.heads lRow = (k : ℤ) →
      Reaches latinTM y (k + 1) z
        ⟨.gridDoneRewindGrid, z.inputPos, upd z.heads lRow 0, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells lRow (z.heads lRow) = lMark := by rw [hhd]; exact htap.1
    have hstep : stepCfg latinTM y z =
        some ⟨.gridDoneRewindGrid, z.inputPos, upd z.heads lRow 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true, lStay]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhd, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells lRow (z.heads lRow) ≠ lMark := by
      have hpos : z.heads lRow = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k (by omega)]; exact lBit_ne_mark _
    let z1 : Config latinTM := ⟨.gridDoneRewindRow, z.inputPos, upd z.heads lRow (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lRow .back
      simpa [z1, hhd, moved] using this
    have ih := latin_gridDoneRewindRow y rs k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot; simpa [z1, upd_idem] using htot
lemma latin_gridDoneRewindGrid (y : BitString) (gs : BitString) :
    ∀ (k : ℕ) (z : Config latinTM),
      k ≤ gs.length → z.state = .gridDoneRewindGrid →
      LHasTape gs (z.cells lGrid) → z.heads lGrid = (k : ℤ) →
      Reaches latinTM y (k + 1) z
        ⟨.nextRow, z.inputPos, upd z.heads lGrid 0, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells lGrid (z.heads lGrid) = lMark := by rw [hhd]; exact htap.1
    have hstep : stepCfg latinTM y z =
        some ⟨.nextRow, z.inputPos, upd z.heads lGrid 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true, lStay]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhd, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells lGrid (z.heads lGrid) ≠ lMark := by
      have hpos : z.heads lGrid = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k (by omega)]; exact lBit_ne_mark _
    let z1 : Config latinTM := ⟨.gridDoneRewindGrid, z.inputPos, upd z.heads lGrid (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lGrid .back
      simpa [z1, hhd, moved] using this
    have ih := latin_gridDoneRewindGrid y gs k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot; simpa [z1, upd_idem] using htot
lemma latin_rewindRowCell (y : BitString) (rs : BitString) :
    ∀ (k : ℕ) (z : Config latinTM),
      k ≤ rs.length → z.state = .rewindRowCell →
      LHasTape rs (z.cells lRow) → z.heads lRow = (k : ℤ) →
      Reaches latinTM y (k + 1) z
        ⟨.cellLoop false, z.inputPos, upd z.heads lRow 1, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells lRow (z.heads lRow) = lMark := by rw [hhd]; exact htap.1
    have hstep : stepCfg latinTM y z =
        some ⟨.cellLoop false, z.inputPos, upd z.heads lRow 1, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lRow .forward
      simpa [hhd, moved] using this
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells lRow (z.heads lRow) ≠ lMark := by
      have hpos : z.heads lRow = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k (by omega)]; exact lBit_ne_mark _
    let z1 : Config latinTM := ⟨.rewindRowCell, z.inputPos, upd z.heads lRow (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lRow .back
      simpa [z1, hhd, moved] using this
    have ih := latin_rewindRowCell y rs k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot; simpa [z1, upd_idem] using htot
lemma latin_resetRow (y : BitString) :
    ∀ (k : ℕ) (rs : BitString) (z : Config latinTM),
      k ≤ rs.length → (∀ (i : ℕ) (_ : k ≤ i) (hi : i < rs.length), rs[i] = false) →
      z.state = .resetRow →
      LHasTape rs (z.cells lRow) → z.heads lRow = (k : ℤ) →
      ∃ cellR',
        Reaches latinTM y (k + 1) z
          ⟨.resetRowRewindGrid, z.inputPos, upd z.heads lRow 0, upd z.cells lRow cellR', z.outRev⟩ ∧
        LHasTape (List.replicate rs.length false) cellR'
  | 0, rs, z, _, hall, hst, htap, hhd => by
    have hc : z.cells lRow (z.heads lRow) = lMark := by rw [hhd]; exact htap.1
    have hrs : rs = List.replicate rs.length false := by
      apply List.ext_getElem (by simp)
      intro i hi1 _; simp [hall i (by omega) hi1]
    have hstep : stepCfg latinTM y z =
        some ⟨.resetRowRewindGrid, z.inputPos, upd z.heads lRow 0,
          upd z.cells lRow (z.cells lRow), z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true, lStay]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhd, moved]
      · rw [upd_eq_self]; exact lCells_unchanged z
    exact ⟨z.cells lRow, Reaches.step hstep, by rwa [← hrs]⟩
  | k + 1, rs, z, hkle, hall, hst, htap, hhd => by
    have hklt : k < rs.length := by omega
    have hne : z.cells lRow (z.heads lRow) ≠ lMark := by
      have hpos : z.heads lRow = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k hklt]; exact lBit_ne_mark _
    let cellR1 := fun i => if i = (k : ℤ) + 1 then lBit false else z.cells lRow i
    let z1 : Config latinTM :=
      ⟨.resetRow, z.inputPos, upd z.heads lRow (k : ℤ), upd z.cells lRow cellR1, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ ?_ rfl
      · have := lHeads_update_one z lRow .back
        simpa [z1, hhd, moved] using this
      · have := lCells_update_one z lRow l0
        have hpos : z.heads lRow = (k : ℤ) + 1 := by simp [hhd]
        simpa [z1, cellR1, lBit, hpos] using this
    have htap1 : LHasTape (rs.set k false) (z1.cells lRow) := by
      simp only [z1, upd_self]; exact lHasTape_set htap hklt false
    have hall1 : ∀ (i : ℕ) (_ : k ≤ i) (hi : i < (rs.set k false).length), (rs.set k false)[i] = false := by
      intro i hi1 hi2
      have hi2' : i < rs.length := by simpa using hi2
      rw [List.getElem_set]
      split_ifs with heq
      · rfl
      · exact hall i (by omega) hi2'
    obtain ⟨cellR', hreach, htap'⟩ :=
      latin_resetRow y k (rs.set k false) z1 (by simp; omega) hall1 rfl htap1 (by simp [z1, upd_self])
    simp only [List.length_set] at htap'
    refine ⟨cellR', ?_, htap'⟩
    have htot := (Reaches.step hstep).trans hreach
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot; simpa [z1, upd_idem] using htot
lemma latin_resetRowRewindGrid (y : BitString) (gs : BitString) :
    ∀ (k : ℕ) (z : Config latinTM),
      k ≤ gs.length → z.state = .resetRowRewindGrid →
      LHasTape gs (z.cells lGrid) → z.heads lGrid = (k : ℤ) →
      Reaches latinTM y (k + 1) z
        ⟨.nextRow, z.inputPos, upd z.heads lGrid 0, z.cells, z.outRev⟩
  | 0, z, _, hst, htap, hhd => by
    have hc : z.cells lGrid (z.heads lGrid) = lMark := by rw [hhd]; exact htap.1
    have hstep : stepCfg latinTM y z =
        some ⟨.nextRow, z.inputPos, upd z.heads lGrid 0, z.cells, z.outRev⟩ := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, hc, ite_true, lStay]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhd, moved]
    exact Reaches.step hstep
  | k + 1, z, hkle, hst, htap, hhd => by
    have hne : z.cells lGrid (z.heads lGrid) ≠ lMark := by
      have hpos : z.heads lGrid = (k : ℤ) + 1 := by simp [hhd]
      rw [hpos, htap.2.2.1 k (by omega)]; exact lBit_ne_mark _
    let z1 : Config latinTM := ⟨.resetRowRewindGrid, z.inputPos, upd z.heads lGrid (k : ℤ), z.cells, z.outRev⟩
    have hstep : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst, if_neg hne]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) rfl
      have := lHeads_update_one z lGrid .back
      simpa [z1, hhd, moved] using this
    have ih := latin_resetRowRewindGrid y gs k z1 (by omega) rfl htap (by simp [z1, upd_self])
    have htot := (Reaches.step hstep).trans ih
    have hlen : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [hlen] at htot; simpa [z1, upd_idem] using htot

-- Main loops of latinTM: cellLoop, stepRow, stepAllRows

lemma latin_cellLoop (y : BitString) (n c : ℕ) :
    ∀ (vRem : ℕ) (row grid : List Bool) (seenOne : Bool) (pref rem : BitString) (z : Config latinTM),
      vRem ≤ n → row.length = n → grid.length = n * n → c < n →
      y = pref ++ rem →
      z.state = .cellLoop seenOne →
      z.inputPos = (pref.length : ℤ) + 1 →
      LHasTape row (z.cells lRow) → z.heads lRow = ((n - vRem : ℕ) : ℤ) + 1 →
      LHasTape grid (z.cells lGrid) → z.heads lGrid = ((c * n + (n - vRem) : ℕ) : ℤ) + 1 →
      z.outRev = [] →
      (stepCell n c vRem row grid seenOne rem = none →
        runFor latinTM y (vRem + 1) z = some (false, [])) ∧
      (∀ row' grid' rem', stepCell n c vRem row grid seenOne rem = some (row', grid', rem') →
        ∃ pref' cellR' cellG',
          y = pref' ++ rem' ∧ pref'.length = pref.length + vRem ∧
          Reaches latinTM y vRem z
            ⟨.cellLoop true, (pref'.length : ℤ) + 1,
              upd (upd z.heads lRow ((n : ℤ) + 1)) lGrid (((c * n + n : ℕ) : ℤ) + 1),
              upd (upd z.cells lRow cellR') lGrid cellG', []⟩ ∧
          LHasTape row' cellR' ∧ LHasTape grid' cellG')
  | 0, row, grid, seenOne, pref, rem, z, hv, hrl, hgl, hc, hy, hst, hip, htR, hhR, htG, hhG, hout => by
    have hcr : z.cells lRow (z.heads lRow) = lBlank := by
      rw [hhR]; exact htR.2.2.2 _ (by simp [hrl])
    cases seenOne with
    | false =>
      simp only [stepCell, Bool.false_eq_true, ite_false]
      refine ⟨fun _ => ?_, (fun _ _ _ h => by cases h)⟩
      simp only [runFor, latinTM, latinTable, hst, hcr, ite_true, Bool.false_eq_true, ite_false, hout, List.reverse_nil]
    | true =>
      simp only [stepCell, ite_true, Option.some.injEq, Prod.mk.injEq]
      refine ⟨(fun h => by cases h), fun row' grid' rem' h => ?_⟩
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨pref, z.cells lRow, z.cells lGrid, hy, by omega, ?_, htR, htG⟩
      cases z; simp only at hst hip hout hhR hhG; subst hst; subst hip; subst hout
      simp only [Reaches, Config.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhR, hhG]
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]
  | vRem + 1, row, grid, seenOne, pref, rem, z, hv, hrl, hgl, hc, hy, hst, hip, htR, hhR, htG, hhG, hout => by
    set v0 := n - (vRem + 1)
    have hv0 : v0 < n := by omega
    have hgv0 : c * n + v0 < n * n := by nlinarith
    have hcr : z.cells lRow (z.heads lRow) = lBit row[v0] := by
      rw [hhR]; exact htR.2.2.1 v0 (by omega)
    have hneR : z.cells lRow (z.heads lRow) ≠ lBlank := by rw [hcr]; exact lBit_ne_blank _
    have hcg : z.cells lGrid (z.heads lGrid) = lBit grid[c * n + v0] := by
      rw [hhG]; exact htG.2.2.1 (c * n + v0) (by omega)
    cases rem with
    | nil =>
      simp only [stepCell]
      refine ⟨fun _ => ?_, (fun _ _ _ h => by cases h)⟩
      have hread : readInput y z.inputPos = .afterInput := by
        rw [hy, List.append_nil, hip]; exact readInput_after pref
      have hfin : runFor latinTM y 1 z = some (false, []) := by
        simp only [runFor, latinTM, latinTable, hst, if_neg hneR, hread, hout, List.reverse_nil]
      exact runFor_mono latinTM y (by omega) z hfin
    | cons b rem0 =>
      have hread : readInput y z.inputPos = .digit b := by
        rw [hy, hip]; exact readInput_append_cons pref b rem0
      cases b with
      | false =>
        simp only [stepCell]
        let heads1 := upd (upd z.heads lRow (((n - vRem : ℕ) : ℤ) + 1)) lGrid (((c * n + (n - vRem) : ℕ) : ℤ) + 1)
        let z1 : Config latinTM := ⟨.cellLoop seenOne, ((pref ++ [false]).length : ℤ) + 1, heads1, z.cells, []⟩
        have hstep : stepCfg latinTM y z = some z1 := by
          unfold stepCfg
          simp only [latinTM, latinTable, hst, if_neg hneR, hread]
          refine mk_step_eq rfl (by simp [z1, hip, moved]) ?_ (lCells_unchanged z) hout
          funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhR, hhG, moved] <;> (push_cast; omega)
        have ih := latin_cellLoop y n c vRem row grid seenOne (pref ++ [false]) rem0 z1
          (by omega) hrl hgl hc (by simpa [List.append_assoc] using hy) rfl rfl
          htR (by simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr])
          htG (by simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]) rfl
        refine ⟨fun hnone => (Reaches.step hstep).runFor_le (ih.1 hnone) (by omega),
          fun row' grid' rem' hsome => ?_⟩
        obtain ⟨pref', cellR', cellG', hy', hpl', hreach, htR', htG'⟩ := ih.2 row' grid' rem' hsome
        refine ⟨pref', cellR', cellG', hy', by simp at hpl'; omega, ?_, htR', htG'⟩
        have htot := (Reaches.step hstep).trans hreach
        have hlen : 1 + vRem = vRem + 1 := by omega
        rw [hlen] at htot
        convert htot using 2
        funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]
      | true =>
        simp only [stepCell]
        have hrow_eq : decide (z.cells lRow (z.heads lRow) = l1) = row.getD v0 false := by
          rw [hcr, List.getD_eq_getElem _ _ (by omega)]
          cases row[v0] <;> decide
        have hgrid_eq : decide (z.cells lGrid (z.heads lGrid) = l1) = grid.getD (c * n + v0) false := by
          rw [hcg, List.getD_eq_getElem _ _ (by omega)]
          cases grid[c * n + v0] <;> decide
        by_cases hbad : (seenOne || row.getD v0 false || grid.getD (c * n + v0) false) = true
        · rw [if_pos hbad]
          refine ⟨fun _ => ?_, (fun _ _ _ h => by cases h)⟩
          have hfin : runFor latinTM y 1 z = some (false, []) := by
            simp only [runFor, latinTM, latinTable, hst, if_neg hneR, hread,
              hrow_eq, hgrid_eq, hbad, ite_true, hout, List.reverse_nil]
          exact runFor_mono latinTM y (by omega) z hfin
        · rw [if_neg hbad]
          let cellR1 := fun i => if i = (v0 : ℤ) + 1 then lBit true else z.cells lRow i
          let cellG1 := fun i => if i = ((c * n + v0 : ℕ) : ℤ) + 1 then lBit true else z.cells lGrid i
          let heads1 := upd (upd z.heads lRow (((n - vRem : ℕ) : ℤ) + 1)) lGrid (((c * n + (n - vRem) : ℕ) : ℤ) + 1)
          let cells1 := upd (upd z.cells lRow cellR1) lGrid cellG1
          let z1 : Config latinTM := ⟨.cellLoop true, ((pref ++ [true]).length : ℤ) + 1, heads1, cells1, []⟩
          have hstep : stepCfg latinTM y z = some z1 := by
            unfold stepCfg
            simp only [latinTM, latinTable, hst, if_neg hneR, hread, hrow_eq, hgrid_eq, if_neg hbad]
            refine mk_step_eq rfl (by simp [z1, hip, moved]) ?_ ?_ hout
            · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhR, hhG, moved] <;> (push_cast; omega)
            · funext j i; rcases fin3_eq j with rfl | rfl | rfl
              · simp only [z1, cells1, upd_eq_ite, l_ne_xr, l_ne_xg, ite_false, or_self]
                split_ifs with h
                · subst h; rfl
                · rfl
              · simp [z1, cells1, cellR1, upd_eq_ite, l_ne_rx, l_ne_rg, hhR, lBit]
              · simp [z1, cells1, cellG1, upd_eq_ite, l_ne_gx, l_ne_gr, hhG, lBit]
          have htR1 : LHasTape (row.set v0 true) (z1.cells lRow) := by
            simp only [z1, cells1, upd_ne _ (show lRow ≠ lGrid by decide), upd_self]
            exact lHasTape_set htR (by omega) true
          have htG1 : LHasTape (grid.set (c * n + v0) true) (z1.cells lGrid) := by
            simp only [z1, cells1, upd_self]
            exact lHasTape_set htG (by omega) true
          have ih := latin_cellLoop y n c vRem (row.set v0 true) (grid.set (c * n + v0) true) true
            (pref ++ [true]) rem0 z1 (by omega) (by simp [hrl]) (by simp [hgl]) hc
            (by simpa [List.append_assoc] using hy) rfl rfl
            htR1 (by simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr])
            htG1 (by simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]) rfl
          refine ⟨fun hnone => (Reaches.step hstep).runFor_le (ih.1 hnone) (by omega),
            fun row' grid' rem' hsome => ?_⟩
          obtain ⟨pref', cellR', cellG', hy', hpl', hreach, htR', htG'⟩ := ih.2 row' grid' rem' hsome
          refine ⟨pref', cellR', cellG', hy', by simp at hpl'; omega, ?_, htR', htG'⟩
          have htot := (Reaches.step hstep).trans hreach
          have hlen : 1 + vRem = vRem + 1 := by omega
          rw [hlen] at htot
          convert htot using 2
          · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, heads1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]
          · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z1, cells1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]

lemma latin_stepRow (y : BitString) (n : ℕ) :
    ∀ (cRem' : ℕ) (row grid : List Bool) (pref rem : BitString) (z : Config latinTM),
      cRem' + 1 ≤ n → row.length = n → grid.length = n * n →
      y = pref ++ rem →
      z.state = .cellLoop false →
      z.inputPos = (pref.length : ℤ) + 1 →
      LHasTape row (z.cells lRow) → z.heads lRow = 1 →
      LHasTape grid (z.cells lGrid) → z.heads lGrid = (((n - (cRem' + 1)) * n : ℕ) : ℤ) + 1 →
      z.outRev = [] →
      (stepRow n (cRem' + 1) row grid rem = none →
        runFor latinTM y ((cRem' + 1) * (2 * n + 3)) z = some (false, [])) ∧
      (∀ grid' rem', stepRow n (cRem' + 1) row grid rem = some (grid', rem') →
        ∃ pref' cellR' cellG' steps,
          y = pref' ++ rem' ∧ steps ≤ (cRem' + 1) * (2 * n + 3) + n * n + n + 5 ∧
          Reaches latinTM y steps z
            ⟨.nextRow, (pref'.length : ℤ) + 1,
              upd (upd z.heads lRow 0) lGrid 0,
              upd (upd z.cells lRow cellR') lGrid cellG', []⟩ ∧
          LHasTape (List.replicate n false) cellR' ∧ LHasTape grid' cellG')
  | 0, row, grid, pref, rem, z, hc, hrl, hgl, hy, hst, hip, htR, hhR, htG, hhG, hout => by
    set c0 := n - 1
    have hc0 : c0 < n := by omega
    have hcell := latin_cellLoop y n c0 n row grid false pref rem z le_rfl hrl hgl hc0 hy hst hip
      htR (by simpa using hhR) htG (by simpa [c0] using hhG) hout
    simp only [stepRow]
    cases hsc : stepCell n c0 n row grid false rem with
    | none =>
      refine ⟨fun _ => runFor_mono latinTM y (by nlinarith) z (hcell.1 hsc), (fun _ _ h => by cases h)⟩
    | some res =>
      rcases res with ⟨row1, grid1, rem1⟩
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨(fun h => by cases h), fun grid' rem' h => ?_⟩
      rcases h with ⟨rfl, rfl⟩
      have hspec1 := (stepCell_spec n c0 n row grid false rem row1 grid1 rem1 le_rfl hrl hgl hc0).mp hsc
      have hrl1 : row1.length = n := hspec1.choose_spec.2.2.2.2.2.1
      have hgl1 : grid1.length = n * n := hspec1.choose_spec.2.2.2.2.2.2.1
      obtain ⟨pref1, cellR1, cellG1, hy1, _, hr_cell, htR1, htG1⟩ := hcell.2 row1 grid1 rem1 hsc
      let z1 : Config latinTM :=
        ⟨.cellLoop true, (pref1.length : ℤ) + 1,
          upd (upd z.heads lRow ((n : ℤ) + 1)) lGrid (((c0 * n + n : ℕ) : ℤ) + 1),
          upd (upd z.cells lRow cellR1) lGrid cellG1, []⟩
      have hcn : c0 * n + n = n * n := by
        have : c0 + 1 = n := by omega
        calc c0 * n + n = (c0 + 1) * n := by ring
          _ = n * n := by rw [this]
      have hcr1 : z1.cells lRow (z1.heads lRow) = lBlank := by
        simp only [z1, upd_ne _ (show lRow ≠ lGrid by decide), upd_self]
        exact htR1.2.2.2 _ (by simp [hrl1])
      have hcg1 : z1.cells lGrid (z1.heads lGrid) = lBlank := by
        simp only [z1, upd_self, hcn]
        exact htG1.2.2.2 _ (by simp [hgl1])
      let z2 : Config latinTM :=
        ⟨.resetRow, z1.inputPos, upd (upd z.heads lRow (n : ℤ)) lGrid ((n * n : ℕ) : ℤ), z1.cells, []⟩
      have hstep1 : stepCfg latinTM y z1 = some z2 := by
        unfold stepCfg
        have hst1 : z1.state = .cellLoop true := rfl
        simp only [latinTM, latinTable, hst1, hcr1, hcg1, ite_true]
        refine mk_step_eq rfl rfl ?_ (lCells_unchanged z1) rfl
        funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hcn, moved]
      obtain ⟨cellR', hr_res, htR'⟩ := latin_resetRow y n row1 z2 (by omega)
        (fun i hi1 hi2 => by omega) rfl (by simp [z2, z1, upd_ne _ (show lRow ≠ lGrid by decide), upd_self, htR1])
        (by simp [z2, upd_ne _ (show lRow ≠ lGrid by decide), upd_self])
      simp only [hrl1] at htR'
      let z3 : Config latinTM :=
        ⟨.resetRowRewindGrid, z1.inputPos, upd z2.heads lRow 0, upd z2.cells lRow cellR', []⟩
      have hr_rewG := latin_resetRowRewindGrid y grid1 (n * n) z3 (by omega) rfl
        (by simp [z3, z2, z1, upd_ne _ (show lGrid ≠ lRow by decide), upd_self, htG1])
        (by simp [z3, z2, upd_ne _ (show lGrid ≠ lRow by decide), upd_self])
      have htot := ((hr_cell.trans (Reaches.step hstep1)).trans hr_res).trans hr_rewG
      refine ⟨pref1, cellR', cellG1, n + 1 + (n + 1) + (n * n + 1), hy1, by omega, ?_, htR', htG1⟩
      convert htot using 2
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z3, z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z3, z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]
  | cRem' + 1, row, grid, pref, rem, z, hc, hrl, hgl, hy, hst, hip, htR, hhR, htG, hhG, hout => by
    set c0 := n - (cRem' + 2)
    have hc0 : c0 < n := by omega
    have hcell := latin_cellLoop y n c0 n row grid false pref rem z le_rfl hrl hgl hc0 hy hst hip
      htR (by simpa using hhR) htG (by simpa [c0] using hhG) hout
    simp only [stepRow]
    cases hsc : stepCell n c0 n row grid false rem with
    | none =>
      refine ⟨fun _ => runFor_mono latinTM y (by nlinarith) z (hcell.1 hsc), (fun _ _ h => by cases h)⟩
    | some res =>
      rcases res with ⟨row1, grid1, rem1⟩
      have hspec1 := (stepCell_spec n c0 n row grid false rem row1 grid1 rem1 le_rfl hrl hgl hc0).mp hsc
      have hrl1 : row1.length = n := hspec1.choose_spec.2.2.2.2.2.1
      have hgl1 : grid1.length = n * n := hspec1.choose_spec.2.2.2.2.2.2.1
      obtain ⟨pref1, cellR1, cellG1, hy1, _, hr_cell, htR1, htG1⟩ := hcell.2 row1 grid1 rem1 hsc
      let z1 : Config latinTM :=
        ⟨.cellLoop true, (pref1.length : ℤ) + 1,
          upd (upd z.heads lRow ((n : ℤ) + 1)) lGrid (((c0 * n + n : ℕ) : ℤ) + 1),
          upd (upd z.cells lRow cellR1) lGrid cellG1, []⟩
      have hcn_lt : c0 * n + n < n * n := by
        have : c0 + 1 < n := by omega
        nlinarith
      have hcr1 : z1.cells lRow (z1.heads lRow) = lBlank := by
        simp only [z1, upd_ne _ (show lRow ≠ lGrid by decide), upd_self]
        exact htR1.2.2.2 _ (by simp [hrl1])
      have hcg1 : z1.cells lGrid (z1.heads lGrid) ≠ lBlank := by
        simp only [z1, upd_self]
        rw [htG1.2.2.1 (c0 * n + n) (by omega)]; exact lBit_ne_blank _
      let z2 : Config latinTM :=
        ⟨.rewindRowCell, z1.inputPos, upd z1.heads lRow (n : ℤ), z1.cells, []⟩
      have hstep1 : stepCfg latinTM y z1 = some z2 := by
        unfold stepCfg
        have hst1 : z1.state = .cellLoop true := rfl
        simp only [latinTM, latinTable, hst1, hcr1, if_neg hcg1, ite_true]
        refine mk_step_eq rfl rfl ?_ (lCells_unchanged z1) rfl
        have := lHeads_update_one z1 lRow .back
        simpa [z2, z1, upd_ne _ (show lRow ≠ lGrid by decide), upd_self, moved] using this
      have hr_rew := latin_rewindRowCell y row1 n z2 (by omega) rfl
        (by simp [z2, z1, upd_ne _ (show lRow ≠ lGrid by decide), upd_self, htR1])
        (by simp [z2, upd_self])
      let z3 : Config latinTM :=
        ⟨.cellLoop false, z1.inputPos, upd z2.heads lRow 1, z2.cells, []⟩
      have hcn_eq : c0 * n + n = (n - (cRem' + 1)) * n := by
        have : c0 + 1 = n - (cRem' + 1) := by omega
        calc c0 * n + n = (c0 + 1) * n := by ring
          _ = (n - (cRem' + 1)) * n := by rw [this]
      have ih := latin_stepRow y n cRem' row1 grid1 pref1 rem1 z3 (by omega) hrl1 hgl1 hy1 rfl rfl
        (by simp [z3, z2, z1, upd_ne _ (show lRow ≠ lGrid by decide), upd_self, htR1])
        (by simp [z3, upd_self])
        (by simp [z3, z2, z1, upd_self, htG1])
        (by simp [z3, z2, z1, upd_ne _ (show lGrid ≠ lRow by decide), upd_self, hcn_eq]) rfl
      have hr_pre := (hr_cell.trans (Reaches.step hstep1)).trans hr_rew
      refine ⟨fun hnone => hr_pre.runFor_le (ih.1 hnone) (by nlinarith),
        fun grid' rem' hsome => ?_⟩
      obtain ⟨pref', cellR', cellG', steps_ih, hy', hst_ih, hr_ih, htR', htG'⟩ := ih.2 grid' rem' hsome
      have htot := hr_pre.trans hr_ih
      refine ⟨pref', cellR', cellG', n + 1 + (n + 1) + steps_ih, hy', by nlinarith, ?_, htR', htG'⟩
      convert htot using 2
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z3, z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]
      · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z3, z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]

lemma latin_stepAllRows (y : BitString) (n : ℕ) (hn : 1 ≤ n) :
    ∀ (rRem : ℕ) (grid : List Bool) (pref rem : BitString) (z : Config latinTM),
      rRem ≤ n → grid.length = n * n →
      y = pref ++ rem →
      z.state = .nextRow →
      z.inputPos = (pref.length : ℤ) + 1 →
      LHasTape (List.replicate n false) (z.cells lX) → z.heads lX = ((n - rRem : ℕ) : ℤ) →
      LHasTape (List.replicate n false) (z.cells lRow) → z.heads lRow = 0 →
      LHasTape grid (z.cells lGrid) → z.heads lGrid = 0 →
      z.outRev = [] →
      runFor latinTM y ((rRem + 1) * (3 * n * n + 4 * n + 15)) z =
        some (stepAllRows n rRem grid rem, [])
  | 0, grid, pref, rem, z, _, hgl, hy, hst, hip, htX, hhX, htR, hhR, htG, hhG, hout => by
    let z1 : Config latinTM := ⟨.checkRow, z.inputPos, upd z.heads lX ((n : ℤ) + 1), z.cells, []⟩
    have hstep1 : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) hout
      have := lHeads_update_one z lX .forward
      simpa [z1, hhX, moved] using this
    have hcx : z1.cells lX (z1.heads lX) = lBlank := by
      simp only [z1, upd_self]; exact htX.2.2.2 _ (by simp)
    cases rem with
    | nil =>
      have hread : readInput y z1.inputPos = .afterInput := by
        simp only [z1, hip]; rw [hy, List.append_nil]; exact readInput_after pref
      have hfin : runFor latinTM y 1 z1 = some (true, []) := by
        have hst1 : z1.state = .checkRow := rfl
        have hout1 : z1.outRev = [] := rfl
        simp only [runFor, latinTM, latinTable, hst1, hcx, ite_true, hread, hout1, List.reverse_nil]
      exact (Reaches.step hstep1).runFor_le hfin (by omega)
    | cons b rem0 =>
      have hread : readInput y z1.inputPos = .digit b := by
        simp only [z1, hip]; rw [hy]; exact readInput_append_cons pref b rem0
      have hfin : runFor latinTM y 1 z1 = some (false, []) := by
        have hst1 : z1.state = .checkRow := rfl
        have hout1 : z1.outRev = [] := rfl
        simp only [runFor, latinTM, latinTable, hst1, hcx, ite_true, hread, hout1, List.reverse_nil]
      exact (Reaches.step hstep1).runFor_le hfin (by omega)
  | rRem + 1, grid, pref, rem, z, hr, hgl, hy, hst, hip, htX, hhX, htR, hhR, htG, hhG, hout => by
    set r0 := n - (rRem + 1)
    have hr0 : r0 < n := by omega
    let z1 : Config latinTM := ⟨.checkRow, z.inputPos, upd z.heads lX ((r0 : ℤ) + 1), z.cells, []⟩
    have hstep1 : stepCfg latinTM y z = some z1 := by
      unfold stepCfg
      simp only [latinTM, latinTable, hst]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z) hout
      have := lHeads_update_one z lX .forward
      simpa [z1, hhX, r0, moved] using this
    have hcx : z1.cells lX (z1.heads lX) ≠ lBlank := by
      simp only [z1, upd_self]
      rw [htX.2.2.1 r0 (by simp; omega)]; exact lBit_ne_blank _
    let z2 : Config latinTM :=
      ⟨.cellLoop false, z.inputPos, upd (upd z1.heads lRow 1) lGrid 1, z.cells, []⟩
    have hstep2 : stepCfg latinTM y z1 = some z2 := by
      unfold stepCfg
      have hst1 : z1.state = .checkRow := rfl
      simp only [latinTM, latinTable, hst1, if_neg hcx]
      refine mk_step_eq rfl rfl ?_ (lCells_unchanged z1) rfl
      funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, hhR, hhG, moved]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsr := latin_stepRow y (n' + 1) n' (List.replicate (n' + 1) false) grid pref rem z2
      le_rfl (by simp) hgl hy rfl hip htR (by simp [z2, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr])
      htG (by simp [z2, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]) rfl
    simp only [stepAllRows]
    cases hrow : stepRow (n' + 1) (n' + 1) (List.replicate (n' + 1) false) grid rem with
    | none =>
      exact ((Reaches.step hstep1).trans (Reaches.step hstep2)).runFor_le (hsr.1 hrow) (by nlinarith)
    | some res =>
      rcases res with ⟨grid', rem'⟩
      have hspec := (stepRow_spec (n' + 1) (n' + 1) (List.replicate (n' + 1) false) grid rem grid' rem'
        le_rfl (by simp) hgl).mp hrow
      have hgl' : grid'.length = (n' + 1) * (n' + 1) := hspec.choose_spec.2.2.2.2.2.1
      obtain ⟨pref', cellR', cellG', steps_r, hy', hst_r, hr_row, htR', htG'⟩ := hsr.2 grid' rem' hrow
      let z3 : Config latinTM :=
        ⟨.nextRow, (pref'.length : ℤ) + 1,
          upd (upd z2.heads lRow 0) lGrid 0,
          upd (upd z2.cells lRow cellR') lGrid cellG', []⟩
      have hhX3 : z3.heads lX = (((n' + 1) - rRem : ℕ) : ℤ) := by
        simp [z3, z2, z1, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, r0]; omega
      have hih := latin_stepAllRows y (n' + 1) (by omega) rRem grid' pref' rem' z3 (by omega) hgl'
        hy' rfl rfl (by simp [z3, z2, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, htX]) hhX3
        (by simp [z3, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, htR']) (by simp [z3, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr])
        (by simp [z3, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr, htG']) (by simp [z3, upd_eq_ite, l_ne_xr, l_ne_xg, l_ne_rg, l_ne_rx, l_ne_gx, l_ne_gr]) rfl
      have htot := ((Reaches.step hstep1).trans (Reaches.step hstep2)).trans hr_row
      exact htot.runFor_le hih (by nlinarith)

-- Pair injectivity and prefix characterization
lemma pair_eq_iff (x₁ w₁ x₂ w₂ : BitString) :
    pair x₁ w₁ = pair x₂ w₂ ↔ x₁ = x₂ ∧ w₁ = w₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil => simp [pair]
    | cons b x₂ => simp [pair]
  | cons b₁ x₁ ih =>
    cases x₂ with
    | nil => simp [pair]
    | cons b₂ x₂ =>
      simp only [pair, List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at ih ⊢
      constructor
      · rintro ⟨rfl, h⟩
        have := (ih x₂).mp h
        exact ⟨⟨rfl, this.1⟩, this.2⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl⟩

lemma pair_replicate_strip :
    ∀ (n m : ℕ) (rem w : BitString),
      (List.replicate n true).flatMap (fun b => [true, b]) ++ rem =
        pair (List.replicate m true) w →
      (m = n ∧ rem = false :: false :: w) ∨
      (n < m ∧ ∃ rem', rem = true :: true :: rem')
  | 0, 0, rem, w, h => Or.inl ⟨rfl, by simpa [pair] using h⟩
  | 0, m + 1, rem, w, h => Or.inr ⟨by omega, _, by simpa [pair, List.replicate_succ] using h⟩
  | n + 1, 0, rem, w, h => by simp [pair, List.replicate_succ] at h
  | n + 1, m + 1, rem, w, h => by
    simp only [pair, List.replicate_succ, List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
    rcases pair_replicate_strip n m rem w h with ⟨rfl, hr⟩ | ⟨hlt, hr⟩
    · exact Or.inl ⟨rfl, hr⟩
    · exact Or.inr ⟨by omega, hr⟩

-- Phase 1 + full execution of latinTM on any y
lemma latin_parseX (y : BitString) :
    ∀ (rem : BitString) (n : ℕ) (z : Config latinTM),
      y = (List.replicate n true).flatMap (fun b => [true, b]) ++ rem →
      z.state = .parseXTag →
      z.inputPos = (2 * n : ℤ) + 1 →
      LHasTape (List.replicate n false) (z.cells lX) → z.heads lX = (n : ℤ) + 1 →
      LHasTape (List.replicate n false) (z.cells lRow) → z.heads lRow = (n : ℤ) + 1 →
      LHasTape [] (z.cells lGrid) → z.heads lGrid = 1 →
      z.outRev = [] →
      ∃ b : Bool,
        runFor latinTM y (rem.length + 4 * (y.length + 1) ^ 3 + 30) z = some (b, []) ∧
        (b = true ↔ ∃ m w, y = pair (List.replicate m true) w ∧ IsValidLatinBits m w) := by
  intro rem
  induction hlen : rem.length using Nat.strong_induction_on generalizing rem with
  | h len ih =>
    intro n z hy hst hip htX hhX htR hhR htG hhG hout
    have hpref_len : ((List.replicate n true).flatMap (fun b => [true, b])).length = 2 * n := by
      induction n with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, List.flatMap_cons] at ihk ⊢; omega
    have hny : 2 * n + rem.length = y.length := by rw [hy, List.length_append, hpref_len]
    cases rem with
    | nil =>
      have hread : readInput y z.inputPos = .afterInput := by
        rw [hy, List.append_nil, show z.inputPos = (((List.replicate n true).flatMap (fun b => [true, b])).length : ℤ) + 1 by
          rw [hpref_len]; push_cast; exact hip]
        exact readInput_after _
      have hfin : runFor latinTM y 1 z = some (false, []) := by
        simp only [runFor, latinTM, latinTable, hst, hread, hout, List.reverse_nil]
      refine ⟨false, runFor_mono latinTM y (by omega) z hfin, ⟨(fun h => by cases h), ?_⟩⟩
      rintro ⟨m, w, hmw, _⟩
      rcases pair_replicate_strip n m [] w (hy.symm.trans hmw) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | cons b1 rem1 =>
      have hread1 : readInput y z.inputPos = .digit b1 := by
        rw [hy, show z.inputPos = (((List.replicate n true).flatMap (fun b => [true, b])).length : ℤ) + 1 by
          rw [hpref_len]; push_cast; exact hip]
        exact readInput_append_cons _ b1 rem1
      cases b1 with
      | false =>
        let z1 : Config latinTM := ⟨.parseSep, z.inputPos + 1, z.heads, z.cells, []⟩
        have hstep1 : stepCfg latinTM y z = some z1 := by
          unfold stepCfg
          simp only [latinTM, latinTable, hst, hread1, lStay]
          exact mk_step_eq rfl (by simp [z1, moved]) rfl (lCells_unchanged z) hout
        cases rem1 with
        | nil =>
          have hread2 : readInput y z1.inputPos = .afterInput := by
            have hy' : y = (List.replicate n true).flatMap (fun b => [true, b]) ++ [false] := hy
            rw [hy', show z1.inputPos = (((List.replicate n true).flatMap (fun b => [true, b]) ++ [false]).length : ℤ) + 1 by
              simp [z1, hip, hpref_len]]
            exact readInput_after _
          have hfin : runFor latinTM y 1 z1 = some (false, []) := by
            simp only [runFor, latinTM, latinTable, z1, hread2, List.reverse_nil]
          refine ⟨false, (Reaches.step hstep1).runFor_le hfin (by omega), ⟨(fun h => by cases h), ?_⟩⟩
          rintro ⟨m, w, hmw, _⟩
          rcases pair_replicate_strip n m [false] w (hy.symm.trans hmw) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
        | cons b2 rem2 =>
          have hread2 : readInput y z1.inputPos = .digit b2 := by
            have hy' : y = ((List.replicate n true).flatMap (fun b => [true, b]) ++ [false]) ++ b2 :: rem2 := by
              simpa [List.append_assoc] using hy
            rw [hy', show z1.inputPos = (((List.replicate n true).flatMap (fun b => [true, b]) ++ [false]).length : ℤ) + 1 by
              simp [z1, hip, hpref_len]]
            exact readInput_append_cons _ b2 rem2
          cases b2 with
          | true =>
            have hfin : runFor latinTM y 1 z1 = some (false, []) := by
              simp only [runFor, latinTM, latinTable, z1, hread2, List.reverse_nil]
            refine ⟨false, (Reaches.step hstep1).runFor_le hfin (by omega), ⟨(fun h => by cases h), ?_⟩⟩
            rintro ⟨m, w, hmw, _⟩
            rcases pair_replicate_strip n m (false :: true :: rem2) w (hy.symm.trans hmw) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
          | false =>
            have hy_pair : y = pair (List.replicate n true) rem2 := by
              simpa [pair, List.append_assoc] using hy
            let z2 : Config latinTM :=
              ⟨.checkZero, (2 * n + 2 : ℤ) + 1,
                upd (upd z.heads lX (n : ℤ)) lRow (n : ℤ), z.cells, []⟩
            have hstep2 : stepCfg latinTM y z1 = some z2 := by
              unfold stepCfg
              simp only [latinTM, latinTable, z1, hread2]
              refine mk_step_eq rfl (by simp [z2, hip, moved]; omega) ?_ (lCells_unchanged z1) rfl
              funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z2, upd_eq_ite, l_ne_xr, l_ne_rx, l_ne_gx, l_ne_gr, hhX, hhR, moved]
            cases n with
            | zero =>
              have hcx0 : z2.cells lX (z2.heads lX) = lMark := by
                simp only [z2, upd_ne _ (show lX ≠ lRow by decide), upd_self]
                exact htX.1
              cases rem2 with
              | nil =>
                have hread3 : readInput y z2.inputPos = .afterInput := by
                  have : y = [false, false] := by simpa [pair] using hy_pair
                  rw [this, show z2.inputPos = (([false, false] : BitString).length : ℤ) + 1 by simp [z2]]
                  exact readInput_after _
                have hfin : runFor latinTM y 1 z2 = some (true, []) := by
                  have hst2 : z2.state = .checkZero := rfl
                  have hout2 : z2.outRev = [] := rfl
                  simp only [runFor, latinTM, latinTable, hst2, hcx0, ite_true, hread3, hout2, List.reverse_nil]
                refine ⟨true, ((Reaches.step hstep1).trans (Reaches.step hstep2)).runFor_le hfin (by omega),
                  ⟨fun _ => ⟨0, [], hy_pair, by simp [IsValidLatinBits]⟩, fun _ => rfl⟩⟩
              | cons c cs =>
                have hread3 : readInput y z2.inputPos = .digit c := by
                  have : y = [false, false] ++ c :: cs := by simpa [pair] using hy_pair
                  rw [this, show z2.inputPos = (([false, false] : BitString).length : ℤ) + 1 by simp [z2]]
                  exact readInput_append_cons _ c cs
                have hfin : runFor latinTM y 1 z2 = some (false, []) := by
                  have hst2 : z2.state = .checkZero := rfl
                  have hout2 : z2.outRev = [] := rfl
                  simp only [runFor, latinTM, latinTable, hst2, hcx0, ite_true, hread3, hout2, List.reverse_nil]
                refine ⟨false, ((Reaches.step hstep1).trans (Reaches.step hstep2)).runFor_le hfin (by omega),
                  ⟨(fun h => by cases h), ?_⟩⟩
                rintro ⟨m, w, hmw, hval⟩
                have hpeq := (pair_eq_iff (List.replicate 0 true) (c :: cs) (List.replicate m true) w).mp
                  (hy_pair.symm.trans hmw)
                have hm0 : m = 0 := by
                  have := congrArg List.length hpeq.1; simp at this; omega
                subst hm0
                have hw := hpeq.2
                have := hval.1; rw [← hw] at this; simp at this
            | succ n' =>
              set m0 := n' + 1
              have hcx_ne : z2.cells lX (z2.heads lX) ≠ lMark := by
                simp only [z2, upd_ne _ (show lX ≠ lRow by decide), upd_self]
                have hpos : (m0 : ℤ) = (n' : ℤ) + 1 := by simp [m0]
                rw [hpos, htX.2.2.1 n' (by simp [m0])]; exact lBit_ne_mark _
              let z3 : Config latinTM := ⟨.rewindInitX, z2.inputPos, z2.heads, z2.cells, []⟩
              have hstep3 : stepCfg latinTM y z2 = some z3 := by
                unfold stepCfg
                have hst2 : z2.state = .checkZero := rfl
                simp only [latinTM, latinTable, hst2, if_neg hcx_ne, lStay]
                exact mk_step_eq rfl rfl rfl (lCells_unchanged z2) rfl
              have hr_rx := latin_rewindInitX y (List.replicate m0 false) m0 z3 (by simp) rfl htX
                (by simp [z3, z2, m0, upd_ne _ (show lX ≠ lRow by decide), upd_self])
              let z4 : Config latinTM := ⟨.rewindInitRow, z2.inputPos, upd z3.heads lX 0, z3.cells, []⟩
              have hr_rr := latin_rewindInitRow y (List.replicate m0 false) m0 z4 (by simp) rfl htR
                (by simp [z4, z3, z2, m0, upd_ne _ (show lRow ≠ lX by decide), upd_self])
              let z5 : Config latinTM := ⟨.gridOuter, z2.inputPos, upd z4.heads lRow 1, z4.cells, []⟩
              obtain ⟨cellG', hr_go, htG'⟩ :=
                latin_gridOuter y m0 m0 0 [] z5 (by omega) rfl htX
                  (by simp [z5, z4, upd_ne _ (show lX ≠ lRow by decide), upd_self]) htR
                  (by simp [z5, upd_self]) htG
                  (by simp [z5, z4, z3, z2, upd_ne _ (show lGrid ≠ lRow by decide),
                    upd_ne _ (show lGrid ≠ lX by decide), hhG])
              simp only [List.nil_append, List.length_replicate] at hr_go htG'
              let z6 : Config latinTM :=
                ⟨.gridDoneRewindRow, z2.inputPos,
                  upd (upd z5.heads lRow (m0 : ℤ)) lGrid ((m0 * m0 : ℕ) : ℤ),
                  upd z5.cells lGrid cellG', []⟩
              have hr_dr := latin_gridDoneRewindRow y (List.replicate m0 false) m0 z6 (by simp) rfl
                (by simp [z6, z5, z4, z3, z2, upd_ne _ (show lRow ≠ lGrid by decide), htR])
                (by simp [z6, upd_ne _ (show lRow ≠ lGrid by decide), upd_self])
              let z7 : Config latinTM := ⟨.gridDoneRewindGrid, z2.inputPos, upd z6.heads lRow 0, z6.cells, []⟩
              have hr_dg := latin_gridDoneRewindGrid y (List.replicate (m0 * m0) false) (m0 * m0) z7
                (by simp) rfl (by simp [z7, z6, upd_self, htG'])
                (by simp [z7, z6, upd_ne _ (show lGrid ≠ lRow by decide), upd_self])
              let z8 : Config latinTM := ⟨.nextRow, z2.inputPos, upd z7.heads lGrid 0, z7.cells, []⟩
              let pref0 := (List.replicate m0 true).flatMap (fun b => [true, b]) ++ [false, false]
              have hy_pref0 : y = pref0 ++ rem2 := by simpa [pref0, pair] using hy_pair
              have hpref0_len : pref0.length = 2 * m0 + 2 := by simp [pref0, hpref_len]
              have hrun_all := latin_stepAllRows y m0 (by omega) m0 (List.replicate (m0 * m0) false)
                pref0 rem2 z8 le_rfl (by simp) hy_pref0 rfl (by simp [z8, z2, hpref0_len, m0])
                (by simp [z8, z7, z6, z5, z4, z3, z2, upd_ne _ (show lX ≠ lGrid by decide), htX])
                (by simp [z8, z7, z6, z5, z4, upd_eq_ite, l_ne_xr, l_ne_xg])
                (by simp [z8, z7, z6, z5, z4, z3, z2, upd_ne _ (show lRow ≠ lGrid by decide), htR])
                (by simp [z8, z7, upd_eq_ite, l_ne_rg])
                (by simp [z8, z7, z6, upd_self, htG'])
                (by simp [z8, upd_self]) rfl
              have hreach_all := ((((((Reaches.step hstep1).trans (Reaches.step hstep2)).trans
                (Reaches.step hstep3)).trans hr_rx).trans hr_rr).trans hr_go).trans (hr_dr.trans hr_dg)
              have hm0_le : m0 ≤ y.length := by omega
              have hbound :
                  (1 + 1 + 1 + (m0 + 1) + (m0 + 1) + (m0 * (2 * m0 + 3) + 1) +
                    ((m0 + 1) + (m0 * m0 + 1))) +
                  ((m0 + 1) * (3 * m0 * m0 + 4 * m0 + 15)) ≤
                  (false :: false :: rem2).length + 4 * (y.length + 1) ^ 3 + 30 := by
                have h3 : m0 ^ 3 ≤ y.length ^ 3 := Nat.pow_le_pow_left hm0_le 3
                have h2 : m0 ^ 2 ≤ y.length ^ 2 := Nat.pow_le_pow_left hm0_le 2
                nlinarith
              refine ⟨stepAllRows m0 m0 (List.replicate (m0 * m0) false) rem2,
                hreach_all.runFor_le hrun_all (by rw [← hlen]; exact hbound), ?_⟩
              rw [stepAllRows_iff_valid]
              constructor
              · intro hval; exact ⟨m0, rem2, hy_pair, hval⟩
              · rintro ⟨m, w, hmw, hval⟩
                have hpeq := (pair_eq_iff (List.replicate m0 true) rem2 (List.replicate m true) w).mp
                  (hy_pair.symm.trans hmw)
                have hmeq : m = m0 := by
                  have := congrArg List.length hpeq.1; simp at this; omega
                subst hmeq; rw [hpeq.2]; exact hval
      | true =>
        let z1 : Config latinTM := ⟨.parseXBit, z.inputPos + 1, z.heads, z.cells, []⟩
        have hstep1 : stepCfg latinTM y z = some z1 := by
          unfold stepCfg
          simp only [latinTM, latinTable, hst, hread1, lStay]
          exact mk_step_eq rfl (by simp [z1, moved]) rfl (lCells_unchanged z) hout
        cases rem1 with
        | nil =>
          have hread2 : readInput y z1.inputPos = .afterInput := by
            have hy' : y = (List.replicate n true).flatMap (fun b => [true, b]) ++ [true] := hy
            rw [hy', show z1.inputPos = (((List.replicate n true).flatMap (fun b => [true, b]) ++ [true]).length : ℤ) + 1 by
              simp [z1, hip, hpref_len]]
            exact readInput_after _
          have hfin : runFor latinTM y 1 z1 = some (false, []) := by
            simp only [runFor, latinTM, latinTable, z1, hread2, List.reverse_nil]
          refine ⟨false, (Reaches.step hstep1).runFor_le hfin (by omega), ⟨(fun h => by cases h), ?_⟩⟩
          rintro ⟨m, w, hmw, _⟩
          rcases pair_replicate_strip n m [true] w (hy.symm.trans hmw) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
        | cons b2 rem2 =>
          have hread2 : readInput y z1.inputPos = .digit b2 := by
            have hy' : y = ((List.replicate n true).flatMap (fun b => [true, b]) ++ [true]) ++ b2 :: rem2 := by
              simpa [List.append_assoc] using hy
            rw [hy', show z1.inputPos = (((List.replicate n true).flatMap (fun b => [true, b]) ++ [true]).length : ℤ) + 1 by
              simp [z1, hip, hpref_len]]
            exact readInput_append_cons _ b2 rem2
          cases b2 with
          | false =>
            have hfin : runFor latinTM y 1 z1 = some (false, []) := by
              simp only [runFor, latinTM, latinTable, z1, hread2, List.reverse_nil]
            refine ⟨false, (Reaches.step hstep1).runFor_le hfin (by omega), ⟨(fun h => by cases h), ?_⟩⟩
            rintro ⟨m, w, hmw, _⟩
            rcases pair_replicate_strip n m (true :: false :: rem2) w (hy.symm.trans hmw) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
          | true =>
            let cellX2 := fun i => if i = (n : ℤ) + 1 then lBit false else z.cells lX i
            let cellR2 := fun i => if i = (n : ℤ) + 1 then lBit false else z.cells lRow i
            let heads2 := upd (upd z.heads lX ((n + 1 : ℕ) : ℤ) + 1) lRow (((n + 1 : ℕ) : ℤ) + 1)
            let cells2 := upd (upd z.cells lX cellX2) lRow cellR2
            let z2 : Config latinTM :=
              ⟨.parseXTag, (2 * (n + 1) : ℤ) + 1,
                upd (upd z.heads lX (((n + 1 : ℕ) : ℤ) + 1)) lRow (((n + 1 : ℕ) : ℤ) + 1),
                cells2, []⟩
            have hstep2 : stepCfg latinTM y z1 = some z2 := by
              unfold stepCfg
              simp only [latinTM, latinTable, z1, hread2]
              refine mk_step_eq rfl (by simp [z2, hip, moved]; ring) ?_ ?_ rfl
              · funext j; rcases fin3_eq j with rfl | rfl | rfl <;> simp [z2, upd_eq_ite, l_ne_xr, l_ne_rx, l_ne_gx, l_ne_gr, hhX, hhR, moved]
              · funext j i; rcases fin3_eq j with rfl | rfl | rfl
                · simp [z2, cells2, cellX2, upd_eq_ite, l_ne_xr, hhX, lBit]
                · simp [z2, cells2, cellR2, upd_eq_ite, l_ne_rx, hhR, lBit]
                · simp only [z2, cells2, upd_eq_ite, l_ne_gx, l_ne_gr, ite_false, or_self]
                  split_ifs with h
                  · subst h; rfl
                  · rfl
            have hrep_app : List.replicate n false ++ [false] = List.replicate (n + 1) false := by
              rw [List.replicate_succ']
            have htX2 : LHasTape (List.replicate (n + 1) false) (z2.cells lX) := by
              simp only [z2, cells2, upd_ne _ (show lX ≠ lRow by decide), upd_self]
              rw [← hrep_app]; simpa [cellX2] using lHasTape_append_bit htX false
            have htR2 : LHasTape (List.replicate (n + 1) false) (z2.cells lRow) := by
              simp only [z2, cells2, upd_self]
              rw [← hrep_app]; simpa [cellR2] using lHasTape_append_bit htR false
            have hy2 : y = (List.replicate (n + 1) true).flatMap (fun b => [true, b]) ++ rem2 := by
              rw [List.replicate_succ', List.flatMap_append, List.flatMap_singleton, List.append_assoc]
              exact hy
            obtain ⟨b, hrun2, hb⟩ :=
              ih rem2.length (by simp [← hlen]) rem2 rfl (n + 1) z2 hy2 rfl rfl
                htX2 (by simp [z2, upd_ne _ (show lX ≠ lRow by decide), upd_self])
                htR2 (by simp [z2, upd_self])
                (by simp [z2, cells2, upd_ne _ (show lGrid ≠ lRow by decide),
                  upd_ne _ (show lGrid ≠ lX by decide), htG])
                (by simp [z2, upd_ne _ (show lGrid ≠ lRow by decide),
                  upd_ne _ (show lGrid ≠ lX by decide), hhG]) rfl
            refine ⟨b, ((Reaches.step hstep1).trans (Reaches.step hstep2)).runFor_le hrun2 (by rw [← hlen]; simp; omega), hb⟩

def LatinLang (y : BitString) : Prop :=
  ∃ m w, y = pair (List.replicate m true) w ∧ IsValidLatinBits m w

lemma inP_latinLang : InP LatinLang := by
  let p : Polynomial ℕ := Polynomial.X + Polynomial.C 4 * (Polynomial.X + 1) ^ 3 + Polynomial.C 35
  refine ⟨latinTM, p, fun y => ?_⟩
  let z0 : Config latinTM := ⟨.init, 0, fun _ => 0, fun _ _ => 0, []⟩
  let cells1 : Fin 3 → ℤ → Fin 4 := fun _ i => if i = 0 then lMark else lBlank
  let z1 : Config latinTM := ⟨.parseXTag, 1, fun _ => 1, cells1, []⟩
  have hstep0 : stepCfg latinTM y z0 = some z1 := by
    unfold stepCfg
    simp only [latinTM, latinTable, z0]
    refine mk_step_eq rfl (by simp [z1, moved]) (by funext j; simp [z1, moved])
      (by funext j i; simp [z1, cells1, lBlank]) rfl
  obtain ⟨b, hrun1, hb⟩ := latin_parseX y y 0 z1 (by simp) rfl rfl
    lHasTape_empty rfl lHasTape_empty rfl lHasTape_empty rfl rfl
  refine ⟨b, [], ?_, hb⟩
  have hbound : 1 + (y.length + 4 * (y.length + 1) ^ 3 + 30) ≤ p.eval y.length := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    omega
  exact (Reaches.step hstep0).runFor_le hrun1 hbound

lemma inSharpP_countLatinUnary : InSharpP countLatinUnary := by
  classical
  refine ⟨LatinLang, Polynomial.X ^ 3, inP_latinLang, fun x => ?_⟩
  have hN : (Polynomial.X ^ 3 : Polynomial ℕ).eval x.length = x.length ^ 3 := by simp
  generalize (Polynomial.X ^ 3 : Polynomial ℕ).eval x.length = N at hN ⊢
  subst hN
  unfold countLatinUnary
  by_cases hall : x.all (· = true) = true
  · rw [if_pos hall]
    have hx_rep : x = List.replicate x.length true := by
      apply List.ext_getElem (by simp)
      intro i hi1 _
      have := List.all_eq_true.mp hall x[i] (List.getElem_mem hi1)
      simpa using this
    rw [← card_validLatinBits x.length]
    refine congrArg Finset.card (Finset.ext fun w => ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, LatinLang]
    constructor
    · intro hval; exact ⟨x.length, List.ofFn w, by rw [← hx_rep], hval⟩
    · rintro ⟨m, w', hpw, hval⟩
      have hpeq := (pair_eq_iff x (List.ofFn w) (List.replicate m true) w').mp hpw
      have hm : m = x.length := by
        have := congrArg List.length hpeq.1; simp at this; omega
      subst hm; rw [hpeq.2]; exact hval
  · rw [if_neg hall]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hlat
    rcases hlat with ⟨m, w0, hpw, _⟩
    have hx_eq := ((pair_eq_iff x (List.ofFn w) (List.replicate m true) w0).mp hpw).1
    apply hall
    rw [hx_eq]
    simp

end OMA.P_mo_425806_c3

theorem OMA.solution : type_of% @OMA.S_mo_425806_c3.main := by
  refine ⟨OMA.P_mo_425806_c3.inSharpP_countLatinUnary, fun hHard => ?_, fun hNot => ?_⟩
  · have hFP : ∀ f, OMA.S_mo_425806_c3.InSharpP f → OMA.S_mo_425806_c3.InFPPoly f :=
      fun f hf => OMA.P_mo_425806_c3.polyTuringReduces_countLatinUnary_inFPPoly (hHard f hf)
    refine ⟨hFP, fun L hL => ?_⟩
    rcases OMA.P_mo_425806_c3.inNP_to_inSharpP hL with ⟨f, hf, hiff⟩
    exact OMA.P_mo_425806_c3.inFPPoly_to_inPPoly (hFP f hf) hiff
  · rintro ⟨_, hHard⟩
    apply hNot
    intro L hL
    rcases OMA.P_mo_425806_c3.inNP_to_inSharpP hL with ⟨f, hf, hiff⟩
    exact OMA.P_mo_425806_c3.inFPPoly_to_inPPoly
      (OMA.P_mo_425806_c3.polyTuringReduces_countLatinUnary_inFPPoly (hHard f hf)) hiff
