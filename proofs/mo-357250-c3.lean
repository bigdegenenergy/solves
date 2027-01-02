import OMAStatements.S_mo_357250_c3

/-!
Complete proof of `OMA.S_mo_357250_c3.main`.

The flip symmetry lemmas `flip_symm` and `flip_reflTransGen_symm` follow the
reversibility argument in `mo-357250-c2`. The rest of the proof develops:
1. A direct group structure on linearly reduced binary lists via `pushBit` and
   `linReduce` (representing `ZMod 3 * ZMod 3`), with conjugacy by elements of
   length divisible by 3 (`KConj`).
2. Soundness: every 3-bit flip preserves `KConj`, `cycReduce` produces a
   cyclically reduced list in the same `KConj`-class, and two cyclically reduced
   lists in the same `KConj`-class satisfy `Rot3Eq`.
3. Completeness: on any non-frozen circle of length `n >= 3`, a `000` block can
   slide past any bit in at most 2 flips, yielding explicit flip paths from any
   non-frozen configuration `A` to the canonical padded form
   `fromList n (pad n (cycReduce (toList A)))`, and relating `Rot3Eq` rotations.
-/

namespace OMA.P_mo_357250_c3

open OMA.S_mo_357250_c3

/-! Section 1: Basic properties of `Flip`, `IsFrozen`, `toList`, `fromList` -/

lemma zmod_sub_natCast_add {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (((n - k : ℕ) : ZMod n) + (k : ZMod n)) = 0 := by
  rw [← Nat.cast_add, Nat.sub_add_cancel hk, ZMod.natCast_self]

lemma zmod_natCast_ne_zero {n : ℕ} [NeZero n] (k : ℕ) (h0 : 0 < k) (hk : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at hv
  omega

lemma zmod_natCast_inj_lt {n : ℕ} [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

lemma distinct_three_iff {n : ℕ} [NeZero n] (i : ZMod n) :
    (i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2) ↔ 3 ≤ n := by
  have hn0 : n ≠ 0 := NeZero.ne n
  constructor
  · rintro ⟨h1, h2, _⟩
    by_contra hlt
    push_neg at hlt
    match n, hn0, hlt with
    | 0, hn0, _ => exact hn0 rfl
    | 1, _, _ => exact h1 (Subsingleton.elim _ _)
    | 2, _, _ => exact h2 (by rw [show (2 : ZMod 2) = 0 from rfl, add_zero])
    | _ + 3, _, hlt => omega
  · intro hn
    have h10 : (1 : ZMod n) ≠ 0 := by simpa using zmod_natCast_ne_zero (n := n) 1 (by omega) (by omega)
    have h20 : (2 : ZMod n) ≠ 0 := by simpa using zmod_natCast_ne_zero (n := n) 2 (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact h10 (by linear_combination -h)
    · intro h
      exact h20 (by linear_combination -h)
    · intro h
      exact h10 (by linear_combination -h)

lemma flip_symm {n : ℕ} {A B : Circle n} (h : Flip A B) : Flip B A := by
  obtain ⟨i, hd1, hd2, hd3, p, q, e⟩ := h
  refine ⟨i, hd1, hd2, hd3, ?_, ?_, fun j => ?_⟩
  · simp [e, p]
  · simp [e, q]
  · rw [e j]
    split <;> simp

lemma flip_reflTransGen_symm {n : ℕ} {A B : Circle n}
    (h : Relation.ReflTransGen Flip A B) : Relation.ReflTransGen Flip B A := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (flip_symm step)

lemma frozen_rel_iff {n : ℕ} {A B : Circle n} (hA : IsFrozen A) :
    Relation.ReflTransGen Flip A B ↔ A = B := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head step _ => exact False.elim (hA ⟨_, step⟩)
  · rintro rfl
    exact .refl

lemma not_frozen_of_rel {n : ℕ} {A B : Circle n} (hA : ¬ IsFrozen A)
    (h : Relation.ReflTransGen Flip A B) : ¬ IsFrozen B := by
  intro hB
  have hBA := flip_reflTransGen_symm h
  have eqBA := (frozen_rel_iff hB).mp hBA
  subst eqBA
  exact hA hB

lemma not_frozen_iff {n : ℕ} [NeZero n] (A : Circle n) :
    ¬ IsFrozen A ↔ 3 ≤ n ∧ ∃ i : ZMod n, A i = A (i + 1) ∧ A (i + 1) = A (i + 2) := by
  simp only [IsFrozen, not_not]
  constructor
  · rintro ⟨B, i, hd1, hd2, hd3, p, q, _⟩
    exact ⟨(distinct_three_iff i).mp ⟨hd1, hd2, hd3⟩, i, p, q⟩
  · rintro ⟨hn, i, p, q⟩
    obtain ⟨hd1, hd2, hd3⟩ := (distinct_three_iff i).mpr hn
    exact ⟨fun j => if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j,
      i, hd1, hd2, hd3, p, q, fun _ => rfl⟩

lemma toList_length {n : ℕ} (A : Circle n) : (toList A).length = n := by
  simp [toList]

lemma map_lift_eq {n : ℕ} (f : ZMod n → Bool) (l : List ℕ) :
    ((l : List (ZMod n)).map f) = l.map (fun (k : ℕ) => f (k : ZMod n)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f (a : ZMod n) :: ((l : List (ZMod n)).map f) =
      f (a : ZMod n) :: l.map (fun (k : ℕ) => f (k : ZMod n))
    rw [ih]

lemma toList_getElem {n : ℕ} (A : Circle n) (i : ℕ) (hi : i < (toList A).length) :
    (toList A)[i] = A (i : ZMod n) := by
  have hmap : toList A = (List.range n).map (fun (k : ℕ) => A (k : ZMod n)) := by
    unfold toList
    exact map_lift_eq A (List.range n)
  have hi' : i < ((List.range n).map (fun (k : ℕ) => A (k : ZMod n))).length := by
    rw [← hmap]; exact hi
  have h1 : ((List.range n).map (fun (k : ℕ) => A (k : ZMod n)))[i]'hi' = A (i : ZMod n) := by
    rw [List.getElem_map, List.getElem_range]
  simpa only [hmap] using h1

def fromList (n : ℕ) (w : List Bool) : Circle n :=
  fun j => w.getD j.val false

lemma toList_fromList {n : ℕ} [NeZero n] (w : List Bool) (hw : w.length = n) :
    toList (fromList n w) = w := by
  apply List.ext_getElem
  · simp [toList_length, hw]
  · intro i h1 h2
    rw [toList_getElem]
    simp only [fromList, List.getD_eq_getElem?_getD]
    have hi : i < n := by omega
    rw [ZMod.val_natCast_of_lt hi, List.getElem?_eq_getElem h2]
    rfl

lemma fromList_toList {n : ℕ} [NeZero n] (A : Circle n) :
    fromList n (toList A) = A := by
  funext j
  simp only [fromList, List.getD_eq_getElem?_getD]
  have hj : j.val < (toList A).length := by
    rw [toList_length]
    exact ZMod.val_lt j
  rw [List.getElem?_eq_getElem hj, Option.getD_some, toList_getElem, ZMod.natCast_zmod_val]

lemma not_isCycReduced_of_not_frozen {n : ℕ} [NeZero n] {A : Circle n} (hA : ¬ IsFrozen A) :
    ¬ IsCycReduced (toList A) := by
  obtain ⟨hn, i, h1, h2⟩ := (not_frozen_iff A).mp hA
  intro hcr
  have hrot : ((toList A).rotate i.val).take 3 = [A i, A i, A i] := by
    apply List.ext_getElem
    · simp [toList_length]; omega
    · intro t ht1 ht2
      rw [List.getElem_take, List.getElem_rotate, toList_getElem]
      have hmod : (((t + i.val) % (toList A).length : ℕ) : ZMod n) = i + (t : ZMod n) := by
        rw [toList_length, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
      rw [hmod]
      have ht3 : t < 3 := by simpa using ht2
      interval_cases t
      · simp
      · simp [h1]
      · simp [h1, h2]
  exact hcr i.val (A i) hrot

/-! Section 2: `LinearReduced`, `pushBit`, `linReduce`, and group operations -/

def LinearReduced : List Bool → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => ¬ (a = b ∧ b = c) ∧ LinearReduced (b :: c :: rest)

lemma linearReduced_tail {a : Bool} {s : List Bool} (h : LinearReduced (a :: s)) :
    LinearReduced s := by
  cases s with
  | nil => trivial
  | cons b s' =>
    cases s' with
    | nil => trivial
    | cons c rest => exact h.2

lemma pushBit_linearReduced (b : Bool) {s : List Bool} (hs : LinearReduced s) :
    LinearReduced (pushBit b s) := by
  cases s with
  | nil => trivial
  | cons b₁ s' =>
    cases s' with
    | nil => trivial
    | cons b₂ rest =>
      simp only [pushBit]
      split
      · exact linearReduced_tail (linearReduced_tail hs)
      · rename_i hne
        exact ⟨fun ⟨h1, h2⟩ => hne ⟨h1, h1.trans h2⟩, hs⟩

lemma linReduce_linearReduced (w : List Bool) : LinearReduced (linReduce w) := by
  induction w with
  | nil => trivial
  | cons b w ih => exact pushBit_linearReduced b ih

lemma pushBit_length_le (b : Bool) (s : List Bool) : (pushBit b s).length ≤ s.length + 1 := by
  cases s with
  | nil => simp [pushBit]
  | cons b₁ s' =>
    cases s' with
    | nil => simp [pushBit]
    | cons b₂ rest =>
      simp only [pushBit]
      split
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

lemma linReduce_length_le (w : List Bool) : (linReduce w).length ≤ w.length := by
  induction w with
  | nil => simp [linReduce]
  | cons b w ih =>
    change (pushBit b (linReduce w)).length ≤ w.length + 1
    have h := pushBit_length_le b (linReduce w)
    omega

lemma pushBit_length_mod3 (b : Bool) (s : List Bool) :
    (pushBit b s).length ≡ s.length + 1 [MOD 3] := by
  cases s with
  | nil => rfl
  | cons b₁ s' =>
    cases s' with
    | nil => rfl
    | cons b₂ rest =>
      simp only [pushBit]
      split
      · simp only [List.length_cons, Nat.ModEq]
        omega
      · rfl

lemma linReduce_length_mod3 (w : List Bool) : (linReduce w).length ≡ w.length [MOD 3] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (pushBit b (linReduce w)).length ≡ w.length + 1 [MOD 3]
    exact (pushBit_length_mod3 b (linReduce w)).trans (ih.add_right 1)

lemma linReduce_of_linearReduced {s : List Bool} (hs : LinearReduced s) : linReduce s = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change pushBit a (linReduce s) = a :: s
    rw [ih (linearReduced_tail hs)]
    cases s with
    | nil => rfl
    | cons b s' =>
      cases s' with
      | nil => rfl
      | cons c rest =>
        simp only [pushBit]
        have hne : ¬ (a = b ∧ a = c) := fun ⟨h1, h2⟩ => hs.1 ⟨h1, h1.symm.trans h2⟩
        rw [if_neg hne]

lemma pushBit_three (b : Bool) {s : List Bool} (hs : LinearReduced s) :
    pushBit b (pushBit b (pushBit b s)) = s := by
  cases s with
  | nil => simp [pushBit]
  | cons b₁ s' =>
    cases s' with
    | nil => cases b <;> cases b₁ <;> rfl
    | cons b₂ s'' =>
      cases s'' with
      | nil => cases b <;> cases b₁ <;> cases b₂ <;> rfl
      | cons b₃ rest =>
        cases rest with
        | nil =>
          cases b <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
            simp [pushBit, LinearReduced] at hs ⊢
        | cons b₄ rest' =>
          cases b <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
            simp [pushBit, LinearReduced] at hs ⊢

lemma linReduce_append (u v : List Bool) :
    linReduce (u ++ v) = u.foldr pushBit (linReduce v) := by
  simp [linReduce, List.foldr_append]

lemma linReduce_pushBit_append (b : Bool) (s v : List Bool) :
    linReduce (pushBit b s ++ v) = pushBit b (linReduce (s ++ v)) := by
  cases s with
  | nil => rfl
  | cons b₁ s' =>
    cases s' with
    | nil => rfl
    | cons b₂ rest =>
      simp only [pushBit]
      split
      · rename_i h
        rcases h with ⟨rfl, rfl⟩
        change linReduce (rest ++ v) =
          pushBit b (pushBit b (pushBit b (linReduce (rest ++ v))))
        exact (pushBit_three b (linReduce_linearReduced (rest ++ v))).symm
      · rfl

lemma linReduce_linReduce_append (u v : List Bool) :
    linReduce (linReduce u ++ v) = linReduce (u ++ v) := by
  induction u with
  | nil => simp [linReduce]
  | cons b u ih =>
    change linReduce (pushBit b (linReduce u) ++ v) = pushBit b (linReduce (u ++ v))
    rw [linReduce_pushBit_append, ih]

lemma linReduce_append_linReduce (u v : List Bool) :
    linReduce (u ++ linReduce v) = linReduce (u ++ v) := by
  rw [linReduce_append, linReduce_of_linearReduced (linReduce_linearReduced v), ← linReduce_append]

lemma linReduce_cancel_triple (u v : List Bool) (b : Bool) :
    linReduce (u ++ [b, b, b] ++ v) = linReduce (u ++ v) := by
  rw [List.append_assoc, linReduce_append]
  have h : linReduce ([b, b, b] ++ v) = linReduce v := by
    change pushBit b (pushBit b (pushBit b (linReduce v))) = linReduce v
    exact pushBit_three b (linReduce_linearReduced v)
  rw [h, ← linReduce_append]

lemma linReduce_replicate_three (t : ℕ) (b : Bool) :
    linReduce (List.replicate (3 * t) b) = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hrep : List.replicate (3 * (t + 1)) b = [b, b, b] ++ List.replicate (3 * t) b := by
      rw [Nat.mul_succ, Nat.add_comm, List.replicate_add]
      rfl
    rw [hrep]
    have h := linReduce_cancel_triple [] (List.replicate (3 * t) b) b
    simpa [ih] using h

lemma linReduce_length_lt_of_triple (u v : List Bool) (b : Bool) :
    (linReduce (u ++ [b, b, b] ++ v)).length < (u ++ [b, b, b] ++ v).length := by
  rw [linReduce_cancel_triple]
  have h := linReduce_length_le (u ++ v)
  simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
  omega

lemma linearReduced_of_length_eq {w : List Bool} (h : (linReduce w).length = w.length) :
    LinearReduced w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    have h1 := pushBit_length_le a (linReduce w)
    have h2 := linReduce_length_le w
    change (pushBit a (linReduce w)).length = w.length + 1 at h
    have hlw : (linReduce w).length = w.length := by omega
    have hw : LinearReduced w := ih hlw
    rw [linReduce_of_linearReduced hw] at h
    cases w with
    | nil => trivial
    | cons b w' =>
      cases w' with
      | nil => trivial
      | cons c rest =>
        simp only [pushBit] at h
        split at h
        · simp only [List.length_cons] at h
          omega
        · rename_i hne
          exact ⟨fun ⟨h1, h2⟩ => hne ⟨h1, h1.trans h2⟩, hw⟩

lemma linearReduced_of_no_triple {w : List Bool}
    (h : ∀ u v b, w ≠ u ++ [b, b, b] ++ v) : LinearReduced w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases w with
    | nil => trivial
    | cons b w' =>
      cases w' with
      | nil => trivial
      | cons c rest =>
        refine ⟨?_, ih (fun u v d heq => h (a :: u) v d (by simp [heq]))⟩
        rintro ⟨rfl, rfl⟩
        exact h [] rest a rfl

lemma no_triple_of_linearReduced {w : List Bool} (hw : LinearReduced w) :
    ∀ u v b, w ≠ u ++ [b, b, b] ++ v := by
  intro u v b heq
  have h1 := linReduce_length_lt_of_triple u v b
  rw [← heq, linReduce_of_linearReduced hw] at h1
  omega

lemma linearReduced_of_append_left {x y : List Bool} (h : LinearReduced (x ++ y)) :
    LinearReduced x := by
  apply linearReduced_of_no_triple
  intro u v b heq
  exact no_triple_of_linearReduced h u (v ++ y) b (by rw [heq]; simp [List.append_assoc])

lemma linearReduced_of_append_right {x y : List Bool} (h : LinearReduced (x ++ y)) :
    LinearReduced y := by
  apply linearReduced_of_no_triple
  intro u v b heq
  exact no_triple_of_linearReduced h (x ++ u) v b (by rw [heq]; simp [List.append_assoc])

lemma linearReduced_append_of_ne {x y : List Bool}
    (hx : LinearReduced x) (hy : LinearReduced y)
    (hne : ∀ x' c d y', x = x' ++ [c] → y = d :: y' → c ≠ d) :
    LinearReduced (x ++ y) := by
  induction x with
  | nil => exact hy
  | cons a x ih =>
    cases x with
    | nil =>
      cases y with
      | nil => trivial
      | cons d y' =>
        cases y' with
        | nil => trivial
        | cons e rest =>
          exact ⟨fun ⟨hab, _⟩ => hne [] a d (e :: rest) rfl rfl hab, hy⟩
    | cons b x' =>
      cases x' with
      | nil =>
        cases y with
        | nil => trivial
        | cons d y' =>
          exact ⟨fun ⟨_, hbd⟩ => hne [a] b d y' rfl rfl hbd,
            ih (linearReduced_tail hx) (fun x'' c d' y'' h1 h2 =>
              hne (a :: x'') c d' y'' (by simp [h1]) h2)⟩
      | cons c rest =>
        exact ⟨hx.1, ih hx.2 (fun x'' c' d' y'' h1 h2 =>
          hne (a :: x'') c' d' y'' (by simp [h1]) h2)⟩

/-! Group operations on reduced lists -/

def gmul (u v : List Bool) : List Bool :=
  linReduce (u ++ v)

def ginvRaw : List Bool → List Bool
  | [] => []
  | b :: u => ginvRaw u ++ [b, b]

def ginv (u : List Bool) : List Bool :=
  linReduce (ginvRaw u)

lemma gmul_linearReduced (u v : List Bool) : LinearReduced (gmul u v) :=
  linReduce_linearReduced _

lemma ginv_linearReduced (u : List Bool) : LinearReduced (ginv u) :=
  linReduce_linearReduced _

lemma gmul_assoc (u v w : List Bool) : gmul (gmul u v) w = gmul u (gmul v w) := by
  simp only [gmul, linReduce_linReduce_append, linReduce_append_linReduce, List.append_assoc]

lemma gmul_nil_left (u : List Bool) : gmul [] u = linReduce u := by
  simp [gmul]

lemma gmul_nil_right (u : List Bool) : gmul u [] = linReduce u := by
  simp [gmul]

lemma gmul_linReduce_left (u v : List Bool) : gmul (linReduce u) v = gmul u v :=
  linReduce_linReduce_append u v

lemma gmul_linReduce_right (u v : List Bool) : gmul u (linReduce v) = gmul u v :=
  linReduce_append_linReduce u v

lemma ginvRaw_append (u v : List Bool) : ginvRaw (u ++ v) = ginvRaw v ++ ginvRaw u := by
  induction u with
  | nil => simp [ginvRaw]
  | cons b u ih => simp [ginvRaw, ih, List.append_assoc]

lemma ginvRaw_length (u : List Bool) : (ginvRaw u).length = 2 * u.length := by
  induction u with
  | nil => simp [ginvRaw]
  | cons b u ih => simp [ginvRaw, ih]; omega

lemma ginv_length_mod3 (u : List Bool) : (ginv u).length ≡ 2 * u.length [MOD 3] := by
  rw [← ginvRaw_length u]
  exact linReduce_length_mod3 (ginvRaw u)

lemma gmul_ginv_left (u : List Bool) : gmul (ginv u) u = [] := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [ginv, ginvRaw, gmul] at ih ⊢
    rw [linReduce_linReduce_append]
    have h1 : ginvRaw u ++ [b, b] ++ b :: u = ginvRaw u ++ [b, b, b] ++ u := by simp
    rw [h1, linReduce_cancel_triple, ← linReduce_linReduce_append, ih]

lemma gmul_ginv_right (u : List Bool) : gmul u (ginv u) = [] := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [ginv, ginvRaw, gmul] at ih ⊢
    rw [linReduce_append_linReduce]
    have h1 : b :: u ++ (ginvRaw u ++ [b, b]) = [b] ++ (u ++ ginvRaw u) ++ [b, b] := by simp
    rw [h1, ← linReduce_linReduce_append ([b] ++ (u ++ ginvRaw u)) [b, b]]
    rw [← linReduce_append_linReduce [b] (u ++ ginvRaw u)]
    rw [linReduce_append_linReduce] at ih
    rw [ih]
    simp [linReduce, pushBit]

lemma ginv_eq_of_gmul_eq_nil {u v : List Bool} (h : gmul v u = []) :
    linReduce v = ginv u := by
  calc
    linReduce v = gmul v [] := (gmul_nil_right v).symm
    _ = gmul v (gmul u (ginv u)) := by rw [gmul_ginv_right]
    _ = gmul (gmul v u) (ginv u) := (gmul_assoc v u (ginv u)).symm
    _ = gmul [] (ginv u) := by rw [h]
    _ = ginv u := by rw [gmul_nil_left, linReduce_of_linearReduced (ginv_linearReduced u)]

lemma ginv_gmul (u v : List Bool) : ginv (gmul u v) = gmul (ginv v) (ginv u) := by
  have h : gmul (gmul (ginv v) (ginv u)) (gmul u v) = [] := by
    rw [gmul_assoc, ← gmul_assoc (ginv u) u v, gmul_ginv_left, gmul_nil_left,
      gmul_linReduce_right, gmul_ginv_left]
  have h2 := ginv_eq_of_gmul_eq_nil h
  rw [linReduce_of_linearReduced (gmul_linearReduced _ _)] at h2
  exact h2.symm

lemma ginv_append (u v : List Bool) : ginv (u ++ v) = gmul (ginv v) (ginv u) := by
  rw [ginv, ginvRaw_append, gmul, ginv, ginv, linReduce_linReduce_append, linReduce_append_linReduce]

lemma ginv_linReduce (u : List Bool) : ginv (linReduce u) = ginv u := by
  have h : gmul (ginv u) (linReduce u) = [] := by
    rw [gmul_linReduce_right, gmul_ginv_left]
  have h2 := ginv_eq_of_gmul_eq_nil h
  rw [linReduce_of_linearReduced (ginv_linearReduced _)] at h2
  exact h2.symm

lemma ginv_ginv (u : List Bool) : ginv (ginv u) = linReduce u := by
  have h := ginv_eq_of_gmul_eq_nil (gmul_ginv_right u)
  exact h.symm

lemma ginv_ends_with : ∀ (m : ℕ) (k : List Bool), k.length ≤ m →
    LinearReduced k → ∀ d k', k = d :: k' → ∃ p, ginv k = p ++ [d] := by
  intro m
  induction m with
  | zero =>
    intro k hk _ d k' h
    subst h
    simp at hk
  | succ m ih =>
    intro k hk hlr d k' h
    subst h
    cases k' with
    | nil =>
      refine ⟨[d], ?_⟩
      cases d <;> rfl
    | cons e rest =>
      by_cases hed : e = d
      · subst e
        cases rest with
        | nil =>
          refine ⟨[], ?_⟩
          cases d <;> rfl
        | cons f rest' =>
          have hfd : f ≠ d := by
            intro rfl
            exact hlr.1 ⟨rfl, rfl⟩
          have hlr' : LinearReduced (f :: rest') := linearReduced_tail (linearReduced_tail hlr)
          obtain ⟨p, hp⟩ := ih (f :: rest') (by simp only [List.length_cons] at hk ⊢; omega) hlr' f rest' rfl
          have hg_eq : ginv (d :: d :: f :: rest') = gmul (ginv (f :: rest')) [d] := by
            have hsplit : d :: d :: f :: rest' = [d, d] ++ (f :: rest') := rfl
            rw [hsplit, ginv_append]
            have hdd : ginv [d, d] = [d] := by cases d <;> rfl
            rw [hdd]
          have hlr_app : LinearReduced (ginv (f :: rest') ++ [d]) := by
            apply linearReduced_append_of_ne (ginv_linearReduced _) (by trivial)
            intro x' c d' y' h1 h2
            rw [hp] at h1
            have hc : c = f := by
              have := congrArg List.getLast? h1
              simp at this
              exact this.symm
            cases h2
            rw [hc]
            exact hfd
          refine ⟨ginv (f :: rest'), ?_⟩
          rw [hg_eq, gmul, linReduce_of_linearReduced hlr_app]
      · have hlr' : LinearReduced (e :: rest) := linearReduced_tail hlr
        obtain ⟨p, hp⟩ := ih (e :: rest) (by simp only [List.length_cons] at hk ⊢; omega) hlr' e rest rfl
        have hg_eq : ginv (d :: e :: rest) = gmul (ginv (e :: rest)) [d, d] := by
          have hsplit : d :: e :: rest = [d] ++ (e :: rest) := rfl
          rw [hsplit, ginv_append]
          have hd : ginv [d] = [d, d] := by cases d <;> rfl
          rw [hd]
        have hlr_app : LinearReduced (ginv (e :: rest) ++ [d, d]) := by
          apply linearReduced_append_of_ne (ginv_linearReduced _) (by trivial)
          intro x' c d' y' h1 h2
          rw [hp] at h1
          have hc : c = e := by
            have := congrArg List.getLast? h1
            simp at this
            exact this.symm
          cases h2
          rw [hc]
          exact hed
        refine ⟨ginv (e :: rest) ++ [d], ?_⟩
        rw [hg_eq, gmul, linReduce_of_linearReduced hlr_app]
        simp [List.append_assoc]

lemma ginv_starts_with {k k' : List Bool} {c : Bool} (hk : LinearReduced k)
    (heq : k = k' ++ [c]) : ∃ q, ginv k = c :: q := by
  cases hg : ginv k with
  | nil =>
    have h1 := congrArg ginv hg
    rw [ginv_ginv, linReduce_of_linearReduced hk] at h1
    rw [heq] at h1
    simp [ginv, ginvRaw, linReduce] at h1
  | cons x q =>
    have hlr_g : LinearReduced (x :: q) := by rw [← hg]; exact ginv_linearReduced k
    obtain ⟨p, hp⟩ := ginv_ends_with (x :: q).length (x :: q) le_rfl hlr_g x q rfl
    rw [← hg, ginv_ginv, linReduce_of_linearReduced hk, heq] at hp
    have hxc : c = x := by
      have := congrArg List.getLast? hp
      simp at this
      exact this
    subst hxc
    exact ⟨q, rfl⟩

lemma ginv_last_ne {k : List Bool} (hk : LinearReduced k) {b : Bool}
    (hhead : ∀ x y, k = x :: y → x ≠ b) :
    ∀ p c, ginv k = p ++ [c] → c ≠ b := by
  cases k with
  | nil =>
    intro p c h
    simp [ginv, ginvRaw, linReduce] at h
  | cons d k' =>
    have hdb : d ≠ b := hhead d k' rfl
    obtain ⟨p0, hp0⟩ := ginv_ends_with (d :: k').length (d :: k') le_rfl hk d k' rfl
    intro p c h
    rw [hp0] at h
    have hcd : c = d := by
      have := congrArg List.getLast? h
      simp at this
      exact this.symm
    rw [hcd]
    exact hdb

lemma ginv_head_of_last {k : List Bool} (hk : LinearReduced k) (hne : k ≠ []) :
    (∃ k' c, k = k' ++ [c] ∧ ginv k = [c, c] ++ ginv k') ∨
    (∃ k' c, k = k' ++ [c, c] ∧ ginv k = [c] ++ ginv k') := by
  obtain ⟨c, r, hr⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne)
  have hk_eq : k = r.reverse ++ [c] := by
    have := congrArg List.reverse hr; simpa using this
  cases hr_ne : r with
  | nil =>
    rw [hr_ne] at hk_eq
    left
    refine ⟨[], c, hk_eq, ?_⟩
    rw [hk_eq]
    cases c <;> rfl
  | cons c2 r' =>
    have hk_eq2 : k = r'.reverse ++ [c2, c] := by rw [hk_eq, hr_ne]; simp
    by_cases hcc : c2 = c
    · subst c2
      right
      have hlr' : LinearReduced r'.reverse :=
        linearReduced_of_append_left (y := [c, c]) (hk_eq2 ▸ hk)
      refine ⟨r'.reverse, c, hk_eq2, ?_⟩
      have hgm : ginv k = gmul [c] (ginv r'.reverse) := by
        rw [hk_eq2, ginv_append]
        have hcc' : ginv [c, c] = [c] := by cases c <;> rfl
        rw [hcc']
      rw [hgm, gmul]
      apply linReduce_of_linearReduced
      apply linearReduced_append_of_ne (by trivial) (ginv_linearReduced _)
      intro x' a d y' h1 h2
      have ha : a = c := by
        have := congrArg List.getLast? h1
        simp at this
        exact this.symm
      rw [ha]
      rintro rfl
      have h1' : ginv (ginv r'.reverse) = r'.reverse := by
        rw [ginv_ginv, linReduce_of_linearReduced hlr']
      obtain ⟨p, hp⟩ := ginv_ends_with (ginv r'.reverse).length (ginv r'.reverse) le_rfl
        (ginv_linearReduced _) c y' h2
      rw [h1'] at hp
      exact no_triple_of_linearReduced hk p [] c (by rw [hk_eq2, hp]; simp)
    · left
      have hlr : LinearReduced r.reverse :=
        linearReduced_of_append_left (y := [c]) (hk_eq ▸ hk)
      refine ⟨r.reverse, c, hk_eq, ?_⟩
      have hgm : ginv k = gmul [c, c] (ginv r.reverse) := by
        rw [hk_eq, ginv_append]
        have hc' : ginv [c] = [c, c] := by cases c <;> rfl
        rw [hc']
      rw [hgm, gmul]
      apply linReduce_of_linearReduced
      apply linearReduced_append_of_ne (by trivial) (ginv_linearReduced _)
      intro x' a d y' h1 h2
      have ha : a = c := by
        have := congrArg List.getLast? h1
        simp at this
        exact this.symm
      rw [ha]
      rintro rfl
      have h1' : ginv (ginv r.reverse) = r.reverse := by
        rw [ginv_ginv, linReduce_of_linearReduced hlr]
      obtain ⟨p, hp⟩ := ginv_ends_with (ginv r.reverse).length (ginv r.reverse) le_rfl
        (ginv_linearReduced _) c y' h2
      rw [h1', hr_ne] at hp
      have := congrArg List.getLast? hp
      simp at this
      exact hcc this

/-! Section 3: `KConj`, `IsCycReduced`, `Rot3Eq`, and soundness -/

def KConj (u v : List Bool) : Prop :=
  ∃ k : List Bool, 3 ∣ k.length ∧ linReduce v = gmul (ginv k) (gmul u k)

lemma kConj_refl (u : List Bool) : KConj u u :=
  ⟨[], ⟨0, rfl⟩, by
    simp only [ginv, ginvRaw, gmul, linReduce, List.foldr_nil, List.nil_append, List.append_nil]
    change linReduce u = linReduce (linReduce u)
    exact (linReduce_of_linearReduced (linReduce_linearReduced u)).symm⟩

lemma kConj_symm {u v : List Bool} (h : KConj u v) : KConj v u := by
  obtain ⟨k, hk, heq⟩ := h
  refine ⟨ginv k, ?_, ?_⟩
  · have hm := ginv_length_mod3 k
    rw [Nat.ModEq] at hm
    obtain ⟨q, hq⟩ := hk
    omega
  · rw [ginv_ginv, gmul_linReduce_left, ← gmul_linReduce_left v, heq,
      ← gmul_assoc k (gmul (ginv k) (gmul u k)) (ginv k),
      ← gmul_assoc k (ginv k) (gmul u k), gmul_ginv_right, gmul_nil_left,
      gmul_linReduce_left, gmul_assoc, gmul_ginv_right, gmul_nil_right]

lemma kConj_trans {u v w : List Bool} (h1 : KConj u v) (h2 : KConj v w) : KConj u w := by
  obtain ⟨k1, hk1, e1⟩ := h1
  obtain ⟨k2, hk2, e2⟩ := h2
  refine ⟨k1 ++ k2, by rw [List.length_append]; exact Nat.dvd_add hk1 hk2, ?_⟩
  rw [e2, ← gmul_linReduce_left v k2, e1, ginv_append]
  have h3 : gmul u (k1 ++ k2) = gmul (gmul u k1) k2 := by
    simp [gmul, linReduce_linReduce_append, List.append_assoc]
  rw [h3]
  simp only [gmul_assoc]

lemma kConj_linReduce (u : List Bool) : KConj u (linReduce u) :=
  ⟨[], ⟨0, rfl⟩, by
    rw [linReduce_of_linearReduced (linReduce_linearReduced u)]
    simp only [ginv, ginvRaw, gmul, linReduce, List.foldr_nil, List.nil_append, List.append_nil]
    change linReduce u = linReduce (linReduce u)
    exact (linReduce_of_linearReduced (linReduce_linearReduced u)).symm⟩

lemma kConj_rotate3 (w : List Bool) : KConj w (w.rotate 3) := by
  by_cases hlen : 3 ≤ w.length
  · refine ⟨w.take 3, ?_, ?_⟩
    · rw [List.length_take, Nat.min_eq_left hlen]
    · have hrot : w.rotate 3 = w.drop 3 ++ w.take 3 := by
        rw [List.rotate_eq_drop_append_take hlen]
      have hsplit : w = w.take 3 ++ w.drop 3 := (List.take_append_drop 3 w).symm
      rw [hrot]
      calc
        linReduce (w.drop 3 ++ w.take 3)
            = gmul [] (gmul (w.drop 3) (w.take 3)) := by
              rw [gmul_nil_left, gmul, linReduce_of_linearReduced (linReduce_linearReduced _)]
        _ = gmul (gmul (ginv (w.take 3)) (w.take 3)) (gmul (w.drop 3) (w.take 3)) := by
              rw [gmul_ginv_left]
        _ = gmul (ginv (w.take 3)) (gmul (w.take 3) (gmul (w.drop 3) (w.take 3))) := by
              rw [gmul_assoc]
        _ = gmul (ginv (w.take 3)) (gmul (gmul (w.take 3) (w.drop 3)) (w.take 3)) := by
              rw [gmul_assoc]
        _ = gmul (ginv (w.take 3)) (gmul w (w.take 3)) := by
              rw [show gmul (w.take 3) (w.drop 3) = linReduce w by rw [gmul, ← hsplit],
                gmul_linReduce_left]
  · push_neg at hlen
    match w with
    | [] => exact kConj_refl []
    | [a] => simpa using kConj_refl [a]
    | [a, b] =>
      refine ⟨[a, b, a], ⟨1, rfl⟩, ?_⟩
      cases a <;> cases b <;> rfl
    | _ :: _ :: _ :: _ => simp at hlen; omega

lemma rot3Eq_refl (u : List Bool) : Rot3Eq u u := ⟨0, by simp⟩

lemma rot3Eq_symm {u v : List Bool} (h : Rot3Eq u v) : Rot3Eq v u := by
  obtain ⟨k, rfl⟩ := h
  by_cases hlen : v.length = 0
  · rw [List.length_eq_zero_iff] at hlen
    subst hlen
    exact ⟨0, rfl⟩
  · refine ⟨v.length - k % v.length, ?_⟩
    rw [List.rotate_rotate]
    have hmod : (3 * k + 3 * (v.length - k % v.length)) % v.length = 0 := by
      have hlt : k % v.length < v.length := Nat.mod_lt k (Nat.pos_of_ne_zero hlen)
      have h1 : 3 * k + 3 * (v.length - k % v.length) =
          3 * (v.length * (k / v.length) + v.length) := by
        have hdiv := Nat.div_add_mod k v.length
        omega
      rw [h1]
      have h2 : 3 * (v.length * (k / v.length) + v.length) =
          v.length * (3 * (k / v.length + 1)) := by ring
      rw [h2, Nat.mul_mod_right]
    rw [← List.rotate_mod, hmod, List.rotate_zero]

lemma rot3Eq_trans {u v w : List Bool} (h1 : Rot3Eq u v) (h2 : Rot3Eq v w) : Rot3Eq u w := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  refine ⟨k2 + k1, ?_⟩
  rw [List.rotate_rotate]
  congr 1
  omega

lemma rot3Eq_length {u v : List Bool} (h : Rot3Eq u v) : u.length = v.length := by
  obtain ⟨k, rfl⟩ := h
  simp

lemma isCycReduced_rotate {w : List Bool} (h : IsCycReduced w) (m : ℕ) :
    IsCycReduced (w.rotate m) := by
  intro k b
  rw [List.rotate_rotate]
  exact h (m + k) b

lemma isCycReduced_of_rot3Eq {u v : List Bool} (h : Rot3Eq u v) (hu : IsCycReduced u) :
    IsCycReduced v := by
  obtain ⟨k, rfl⟩ := rot3Eq_symm h
  exact isCycReduced_rotate hu (3 * k)

lemma linearReduced_of_isCycReduced {w : List Bool} (hw : IsCycReduced w) : LinearReduced w := by
  apply linearReduced_of_no_triple
  intro u v b heq
  have hrot : (w.rotate u.length).take 3 = [b, b, b] := by
    rw [heq, List.append_assoc, List.rotate_append_length_eq]
    simp
  exact hw u.length b hrot

lemma isCycReduced_of_length_lt3 {w : List Bool} (h : w.length < 3) : IsCycReduced w := by
  intro k b heq
  have hl := congrArg List.length heq
  simp only [List.length_take, List.length_rotate, List.length_cons, List.length_nil] at hl
  omega

lemma isCycReduced_of_three_linearReduced {s : List Bool} (h3 : 3 ≤ s.length)
    (h0 : LinearReduced s) (h1 : LinearReduced (s.rotate 3))
    (h2 : LinearReduced ((s.rotate 3).rotate 3)) : IsCycReduced s := by
  intro k b heq
  set m := k % s.length
  have hm_lt : m < s.length := Nat.mod_lt k (by omega)
  have hrot_eq : s.rotate k = s.rotate m := by rw [← List.rotate_mod]
  rw [hrot_eq] at heq
  have hget : ∀ t < 3, s[(t + m) % s.length]'(Nat.mod_lt _ (by omega)) = b := by
    intro t ht
    have h1' : ((s.rotate m).take 3)[t]? = some b := by
      rw [heq]
      interval_cases t <;> rfl
    have hlt_take : t < ((s.rotate m).take 3).length := by simp; omega
    rw [List.getElem?_eq_getElem hlt_take, List.getElem_take, List.getElem_rotate] at h1'
    exact Option.some.inj h1'
  have has_triple_at : ∀ (w : List Bool) (j : ℕ) (hj : j + 2 < w.length),
      w[j]'(by omega) = b → w[j + 1]'(by omega) = b → w[j + 2]'(by omega) = b →
      ¬ LinearReduced w := by
    intro w j hj e0 e1 e2 hlr
    have hsplit : w = w.take j ++ [b, b, b] ++ w.drop (j + 3) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx hi1 hi2
        by_cases hlt1 : idx < j
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_take]
        · by_cases hlt2 : idx < j + 3
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            have hlenj : (w.take j).length = j := by simp; omega
            simp only [hlenj]
            have hidx : idx = j ∨ idx = j + 1 ∨ idx = j + 2 := by omega
            rcases hidx with rfl | rfl | rfl
            · simpa using e0
            · simpa [Nat.add_sub_cancel_left] using e1
            · simpa [Nat.add_sub_cancel_left] using e2
          · rw [List.getElem_append_right (by simp; omega)]
            have hlenj : (w.take j ++ [b, b, b]).length = j + 3 := by simp; omega
            simp only [hlenj, List.getElem_drop]
            congr 1
            omega
    exact no_triple_of_linearReduced hlr (w.take j) (w.drop (j + 3)) b hsplit
  by_cases hm : m + 2 < s.length
  · apply has_triple_at s m hm
    · simpa [Nat.mod_eq_of_lt (by omega : m < s.length)] using hget 0 (by omega)
    · simpa [Nat.add_comm 1 m, Nat.mod_eq_of_lt (by omega : m + 1 < s.length)] using hget 1 (by omega)
    · simpa [Nat.add_comm 2 m, Nat.mod_eq_of_lt (by omega : m + 2 < s.length)] using hget 2 (by omega)
    · exact h0
  · by_cases hs3 : s.length = 3
    · apply has_triple_at s 0 (by omega)
      · have h0' : ((3 - m) % 3 + m) % s.length = 0 := by rw [hs3]; omega
        have := hget ((3 - m) % 3) (Nat.mod_lt _ (by omega))
        simpa [h0'] using this
      · have h1' : ((4 - m) % 3 + m) % s.length = 1 := by rw [hs3]; omega
        have := hget ((4 - m) % 3) (Nat.mod_lt _ (by omega))
        simpa [h1'] using this
      · have h2' : ((5 - m) % 3 + m) % s.length = 2 := by rw [hs3]; omega
        have := hget ((5 - m) % 3) (Nat.mod_lt _ (by omega))
        simpa [h2'] using this
      · exact h0
    · by_cases hs4 : s.length = 4
      · have hm_cases : m = 2 ∨ m = 3 := by omega
        rcases hm_cases with hm2 | hm3
        · apply has_triple_at ((s.rotate 3).rotate 3) 0 (by simp; omega)
          · simp only [List.getElem_rotate, Nat.zero_add]
            have h0' : (3 % s.length + 3) % s.length = (0 + m) % s.length := by rw [hs4, hm2]
            simpa [h0'] using hget 0 (by omega)
          · simp only [List.getElem_rotate]
            have h1' : ((1 + 3) % s.length + 3) % s.length = (1 + m) % s.length := by rw [hs4, hm2]
            simpa [h1'] using hget 1 (by omega)
          · simp only [List.getElem_rotate]
            have h2' : ((2 + 3) % s.length + 3) % s.length = (2 + m) % s.length := by rw [hs4, hm2]
            simpa [h2'] using hget 2 (by omega)
          · exact h2
        · apply has_triple_at (s.rotate 3) 0 (by simp; omega)
          · simp only [List.getElem_rotate, Nat.zero_add]
            have h0' : 3 % s.length = (0 + m) % s.length := by rw [hs4, hm3]
            simpa [h0'] using hget 0 (by omega)
          · simp only [List.getElem_rotate]
            have h1' : (1 + 3) % s.length = (1 + m) % s.length := by rw [hs4, hm3]
            simpa [h1'] using hget 1 (by omega)
          · simp only [List.getElem_rotate]
            have h2' : (2 + 3) % s.length = (2 + m) % s.length := by rw [hs4, hm3]
            simpa [h2'] using hget 2 (by omega)
          · exact h1
      · have hs5 : 5 ≤ s.length := by omega
        have hj : (m - 3) + 2 < (s.rotate 3).length := by simp; omega
        apply has_triple_at (s.rotate 3) (m - 3) hj
        · simp only [List.getElem_rotate]
          have heq0 : (m - 3 + 3) % s.length = (0 + m) % s.length := by congr 1; omega
          simpa [heq0] using hget 0 (by omega)
        · simp only [List.getElem_rotate]
          have heq1 : (m - 3 + 1 + 3) % s.length = (1 + m) % s.length := by congr 1; omega
          simpa [heq1] using hget 1 (by omega)
        · simp only [List.getElem_rotate]
          have heq2 : (m - 3 + 2 + 3) % s.length = (2 + m) % s.length := by congr 1; omega
          simpa [heq2] using hget 2 (by omega)
        · exact h1

lemma cycReduceAux_props : ∀ (k : ℕ) (w : List Bool), w.length ≤ k →
    IsCycReduced (cycReduceAux k w) ∧
    (cycReduceAux k w).length ≤ w.length ∧
    (cycReduceAux k w).length ≡ w.length [MOD 3] ∧
    KConj w (cycReduceAux k w) := by
  intro k
  induction k with
  | zero =>
    intro w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    exact ⟨isCycReduced_of_length_lt3 (by simp [cycReduceAux, linReduce]),
      by simp [cycReduceAux, linReduce], rfl, kConj_refl []⟩
  | succ k ih =>
    intro w hw
    simp only [cycReduceAux]
    set s1 := linReduce w
    have hs1_le : s1.length ≤ w.length := linReduce_length_le w
    have hs1_mod : s1.length ≡ w.length [MOD 3] := linReduce_length_mod3 w
    have hs1_conj : KConj w s1 := kConj_linReduce w
    by_cases hlt3 : s1.length < 3
    · rw [if_pos hlt3]
      exact ⟨isCycReduced_of_length_lt3 hlt3, hs1_le, hs1_mod, hs1_conj⟩
    · rw [if_neg hlt3]
      set s2 := linReduce (s1.rotate 3)
      have hs2_le : s2.length ≤ s1.length := by
        simpa using linReduce_length_le (s1.rotate 3)
      have hs2_mod : s2.length ≡ s1.length [MOD 3] := by
        simpa using linReduce_length_mod3 (s1.rotate 3)
      have hs2_conj : KConj s1 s2 := kConj_trans (kConj_rotate3 s1) (kConj_linReduce _)
      by_cases h2lt : s2.length < s1.length
      · rw [if_pos h2lt]
        obtain ⟨hr, hl, hm, hc⟩ := ih s2 (by omega)
        exact ⟨hr, by omega, hm.trans (hs2_mod.trans hs1_mod),
          kConj_trans hs1_conj (kConj_trans hs2_conj hc)⟩
      · rw [if_neg h2lt]
        have hs2_eq_len : s2.length = (s1.rotate 3).length := by simp; omega
        have hlr2 : LinearReduced (s1.rotate 3) := linearReduced_of_length_eq hs2_eq_len
        have hs2_eq : s2 = s1.rotate 3 := linReduce_of_linearReduced hlr2
        set s3 := linReduce (s2.rotate 3)
        have hs3_le : s3.length ≤ s2.length := by
          simpa using linReduce_length_le (s2.rotate 3)
        have hs3_mod : s3.length ≡ s2.length [MOD 3] := by
          simpa using linReduce_length_mod3 (s2.rotate 3)
        have hs3_conj : KConj s2 s3 := kConj_trans (kConj_rotate3 s2) (kConj_linReduce _)
        by_cases h3lt : s3.length < s2.length
        · rw [if_pos h3lt]
          obtain ⟨hr, hl, hm, hc⟩ := ih s3 (by omega)
          exact ⟨hr, by omega, hm.trans (hs3_mod.trans (hs2_mod.trans hs1_mod)),
            kConj_trans hs1_conj (kConj_trans hs2_conj (kConj_trans hs3_conj hc))⟩
        · rw [if_neg h3lt]
          have hs3_eq_len : s3.length = (s2.rotate 3).length := by simp; omega
          have hlr3 : LinearReduced (s2.rotate 3) := linearReduced_of_length_eq hs3_eq_len
          rw [hs2_eq] at hlr3
          exact ⟨isCycReduced_of_three_linearReduced (by omega)
            (linReduce_linearReduced w) hlr2 hlr3, hs1_le, hs1_mod, hs1_conj⟩

lemma cycReduce_isCycReduced (w : List Bool) : IsCycReduced (cycReduce w) :=
  (cycReduceAux_props w.length w le_rfl).1

lemma cycReduce_length_le (w : List Bool) : (cycReduce w).length ≤ w.length :=
  (cycReduceAux_props w.length w le_rfl).2.1

lemma cycReduce_length_mod3 (w : List Bool) : (cycReduce w).length ≡ w.length [MOD 3] :=
  (cycReduceAux_props w.length w le_rfl).2.2.1

lemma cycReduce_kConj (w : List Bool) : KConj w (cycReduce w) :=
  (cycReduceAux_props w.length w le_rfl).2.2.2

lemma cycReduce_of_isCycReduced {w : List Bool} (hw : IsCycReduced w) : cycReduce w = w := by
  have haux : ∀ k, cycReduceAux k w = w := by
    intro k
    cases k with
    | zero => exact linReduce_of_linearReduced (linearReduced_of_isCycReduced hw)
    | succ k =>
      simp only [cycReduceAux]
      have h1 : linReduce w = w := linReduce_of_linearReduced (linearReduced_of_isCycReduced hw)
      rw [h1]
      by_cases hlt : w.length < 3
      · rw [if_pos hlt]
      · rw [if_neg hlt]
        have h2 : linReduce (w.rotate 3) = w.rotate 3 :=
          linReduce_of_linearReduced (linearReduced_of_isCycReduced (isCycReduced_rotate hw 3))
        rw [h2]
        simp only [List.length_rotate, lt_self_iff_false, ↓reduceIte]
        have h3 : linReduce ((w.rotate 3).rotate 3) = (w.rotate 3).rotate 3 :=
          linReduce_of_linearReduced (linearReduced_of_isCycReduced
            (isCycReduced_rotate (isCycReduced_rotate hw 3) 3))
        rw [h3]
        simp only [List.length_rotate, lt_self_iff_false, ↓reduceIte]
  exact haux w.length

lemma cycReduce_length_lt_of_not_isCycReduced {w : List Bool} (hw : ¬ IsCycReduced w) :
    (cycReduce w).length < w.length := by
  have hle := cycReduce_length_le w
  by_contra hge
  have heq : (cycReduce w).length = w.length := by omega
  have haux : ∀ k, w.length ≤ k → (cycReduceAux k w).length = w.length → IsCycReduced w := by
    intro k
    cases k with
    | zero =>
      intro hk _
      exact isCycReduced_of_length_lt3 (by omega)
    | succ k =>
      intro hk hlen
      simp only [cycReduceAux] at hlen
      set s1 := linReduce w
      have hs1_le : s1.length ≤ w.length := linReduce_length_le w
      by_cases hlt : s1.length < 3
      · rw [if_pos hlt] at hlen
        exact isCycReduced_of_length_lt3 (by omega)
      · rw [if_neg hlt] at hlen
        set s2 := linReduce (s1.rotate 3)
        have hs2_le : s2.length ≤ s1.length := by simpa using linReduce_length_le (s1.rotate 3)
        by_cases h2lt : s2.length < s1.length
        · rw [if_pos h2lt] at hlen
          have h3 := (cycReduceAux_props k s2 (by omega)).2.1
          omega
        · rw [if_neg h2lt] at hlen
          set s3 := linReduce (s2.rotate 3)
          have hs3_le : s3.length ≤ s2.length := by simpa using linReduce_length_le (s2.rotate 3)
          by_cases h3lt : s3.length < s2.length
          · rw [if_pos h3lt] at hlen
            have h4 := (cycReduceAux_props k s3 (by omega)).2.1
            omega
          · rw [if_neg h3lt] at hlen
            have hlr1 : LinearReduced w := linearReduced_of_length_eq hlen
            have hs1_eq : s1 = w := linReduce_of_linearReduced hlr1
            have hlr2 : LinearReduced (w.rotate 3) := linearReduced_of_length_eq (by
              have hlen2 : s2.length = s1.length := by omega
              have hs2_def : s2 = linReduce (w.rotate 3) := by
                change linReduce (s1.rotate 3) = _
                rw [hs1_eq]
              rw [← hs2_def, hlen2, hs1_eq, List.length_rotate])
            have hs2_eq : s2 = w.rotate 3 := by
              change linReduce (s1.rotate 3) = w.rotate 3
              rw [hs1_eq]; exact linReduce_of_linearReduced hlr2
            have hlr3 : LinearReduced ((w.rotate 3).rotate 3) := linearReduced_of_length_eq (by
              have hlen3 : s3.length = s2.length := by omega
              have hs3_def : s3 = linReduce ((w.rotate 3).rotate 3) := by
                change linReduce (s2.rotate 3) = _
                rw [hs2_eq]
              rw [← hs3_def, hlen3, hs2_eq]
              simp only [List.length_rotate])
            exact isCycReduced_of_three_linearReduced (by omega) hlr1 hlr2 hlr3
  exact hw (haux w.length le_rfl heq)

/-! Conjugacy of cyclically reduced lists -/

lemma not_isCycReduced_wrap_sandwich {w k' : List Bool} {b : Bool}
    (hw : LinearReduced w) (hk' : LinearReduced k')
    (hw_start : ∃ w1, w = b :: w1) (hw_end : ∃ w2, w = w2 ++ [b])
    (hw_not_cr : ¬ IsCycReduced w)
    (hk'_head : ∀ x y, k' = x :: y → x ≠ b) :
    ¬ IsCycReduced (gmul (ginv k') (gmul w k')) := by
  have hlr_wk : LinearReduced (w ++ k') := by
    apply linearReduced_append_of_ne hw hk'
    intro x' c d y' h1 h2
    obtain ⟨w2, hw2⟩ := hw_end
    rw [hw2] at h1
    have hcb : c = b := by
      have := congrArg List.getLast? h1; simp at this; exact this.symm
    rw [hcb]
    exact (hk'_head d y' h2).symm
  have hlr_all : LinearReduced (ginv k' ++ (w ++ k')) := by
    apply linearReduced_append_of_ne (ginv_linearReduced k') hlr_wk
    intro x' c d y' h1 h2
    obtain ⟨w1, hw1⟩ := hw_start
    rw [hw1] at h2
    cases h2
    exact ginv_last_ne hk' hk'_head x' c h1
  have hval : gmul (ginv k') (gmul w k') = ginv k' ++ w ++ k' := by
    rw [gmul, gmul, linReduce_of_linearReduced hlr_wk,
      linReduce_of_linearReduced hlr_all, List.append_assoc]
  rw [hval]
  by_cases hnil : k' = []
  · subst hnil
    simpa [ginv, ginvRaw, linReduce] using hw_not_cr
  · intro hcr
    rcases ginv_head_of_last hk' hnil with ⟨k'', c, hk_eq, hg_eq⟩ | ⟨k'', c, hk_eq, hg_eq⟩
    · have hdecomp : ginv k' ++ w ++ k' = [c, c] ++ (ginv k'' ++ w ++ k'') ++ [c] := by
        rw [hg_eq, hk_eq]; simp [List.append_assoc]
      set mid := ginv k'' ++ w ++ k''
      have hrot : ((ginv k' ++ w ++ k').rotate (2 + mid.length)).take 3 = [c, c, c] := by
        rw [hdecomp]
        have hlen : ([c, c] ++ mid).length = 2 + mid.length := by simp; omega
        rw [← hlen, List.rotate_append_length_eq]
        simp
      exact hcr (2 + mid.length) c hrot
    · have hdecomp : ginv k' ++ w ++ k' = [c] ++ (ginv k'' ++ w ++ k'') ++ [c, c] := by
        rw [hg_eq, hk_eq]; simp [List.append_assoc]
      set mid := ginv k'' ++ w ++ k''
      have hrot : ((ginv k' ++ w ++ k').rotate (1 + mid.length)).take 3 = [c, c, c] := by
        rw [hdecomp]
        have hlen : ([c] ++ mid).length = 1 + mid.length := by simp; omega
        rw [← hlen, List.rotate_append_length_eq]
        simp
      exact hcr (1 + mid.length) c hrot

lemma not_isCycReduced_triple_wrap {u : List Bool} {b : Bool} (h1 : (u.rotate m).take 3 = [b, b, b]) :
    ¬ IsCycReduced u := fun hcr => hcr m b h1

lemma conj_cycReduced : ∀ (len : ℕ) (k u v : List Bool), k.length ≤ len →
    LinearReduced k → IsCycReduced u → IsCycReduced v →
    v = gmul (ginv k) (gmul u k) →
    ∃ m : ℕ, m ≡ k.length [MOD 3] ∧ v = u.rotate m := by
  intro len
  induction len with
  | zero =>
    intro k u v hk _ hu _ heq
    have hk0 : k = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hk0
    refine ⟨0, rfl, ?_⟩
    rw [heq]
    simp only [ginv, ginvRaw, gmul, linReduce, List.foldr_nil, List.nil_append, List.append_nil]
    change linReduce (linReduce u) = u.rotate 0
    rw [linReduce_of_linearReduced (linearReduced_of_isCycReduced hu),
      linReduce_of_linearReduced (linearReduced_of_isCycReduced hu), List.rotate_zero]
  | succ len ih =>
    intro k u v hk hlk hu hv heq
    by_cases hu0 : u = []
    · subst hu0
      refine ⟨k.length, rfl, ?_⟩
      rw [heq, gmul_nil_left, gmul_linReduce_right, gmul_ginv_left]
      simp
    · by_cases hk0 : k = []
      · subst hk0
        refine ⟨0, rfl, ?_⟩
        rw [heq]
        simp only [ginv, ginvRaw, gmul, linReduce, List.foldr_nil, List.nil_append, List.append_nil]
        change linReduce (linReduce u) = u.rotate 0
        rw [linReduce_of_linearReduced (linearReduced_of_isCycReduced hu),
          linReduce_of_linearReduced (linearReduced_of_isCycReduced hu), List.rotate_zero]
      · -- Peel the first syllable s in {[b], [b, b]} of k = s ++ k'
        obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil hk0
        have hpeel : (∃ k', b :: rest = [b] ++ k' ∧ LinearReduced k' ∧
            (∀ x y, k' = x :: y → x ≠ b) ∧ k'.length + 1 = (b :: rest).length) ∨
          (∃ k', b :: rest = [b, b] ++ k' ∧ LinearReduced k' ∧
            (∀ x y, k' = x :: y → x ≠ b) ∧ k'.length + 2 = (b :: rest).length) := by
          cases rest with
          | nil => left; exact ⟨[], rfl, trivial, fun _ _ h => by simp at h, rfl⟩
          | cons b2 rest' =>
            by_cases hb2 : b2 = b
            · subst hb2
              right
              refine ⟨rest', rfl, linearReduced_tail (linearReduced_tail hlk), ?_, by simp⟩
              intro x y hxy rfl
              rw [hxy] at hlk
              exact hlk.1 ⟨rfl, rfl⟩
            · left
              refine ⟨b2 :: rest', rfl, linearReduced_tail hlk, ?_, by simp⟩
              intro x y hxy
              cases hxy
              exact hb2
        have hlru : LinearReduced u := linearReduced_of_isCycReduced hu
        -- Helper to compute s⁻¹ * u * s inside k⁻¹ * u * k
        have hfactor : ∀ (s k' : List Bool), b :: rest = s ++ k' →
            gmul (ginv (b :: rest)) (gmul u (b :: rest)) =
            gmul (ginv k') (gmul (gmul (ginv s) (gmul u s)) k') := by
          intro s k' hsk
          rw [hsk, ginv_append]
          have h1 : gmul u (s ++ k') = gmul (gmul u s) k' := by
            simp [gmul, linReduce_linReduce_append, List.append_assoc]
          rw [h1, gmul_assoc, ← gmul_assoc (ginv s) (gmul u s) k']
        -- Analyze start and end of u (u ≠ [])
        obtain ⟨u_hd, u_tl, hu_hd⟩ := List.exists_cons_of_ne_nil hu0
        obtain ⟨u_last, u_r, hu_r⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu0)
        have hu_end : u = u_r.reverse ++ [u_last] := by
          have := congrArg List.reverse hu_r; simpa using this
        rcases hpeel with ⟨k', hsk, hlk', hk'_head, hk'_len⟩ | ⟨k', hsk, hlk', hk'_head, hk'_len⟩
        · -- s = [b], ginv s = [b, b], k'.length = k.length - 1
          rw [hfactor [b] k' hsk] at heq
          have hs_inv : ginv [b] = [b, b] := by cases b <;> rfl
          rw [hs_inv] at heq
          by_cases hstart : u_hd = b
          · -- u = b :: u_tl -> [b, b] * (b :: u_tl) * [b] = u_tl ++ [b] = u.rotate 1
            subst u_hd
            have hstep : gmul [b, b] (gmul u [b]) = u.rotate 1 := by
              have hrot1 : u.rotate 1 = u_tl ++ [b] := by
                rw [hu_hd]; simp [List.rotate_cons_succ]
              rw [hrot1]
              have hcr1 : IsCycReduced (u_tl ++ [b]) := hrot1 ▸ isCycReduced_rotate hu 1
              have hlr1 : LinearReduced (u_tl ++ [b]) := linearReduced_of_isCycReduced hcr1
              have hcalc : gmul [b, b] (gmul (b :: u_tl) [b]) = linReduce (u_tl ++ [b]) := by
                simp only [gmul, linReduce_append_linReduce]
                have : [b, b] ++ (b :: u_tl ++ [b]) = [] ++ [b, b, b] ++ (u_tl ++ [b]) := by simp
                rw [this, linReduce_cancel_triple, List.nil_append]
              rw [hu_hd, hcalc, linReduce_of_linearReduced hlr1]
            rw [hstep] at heq
            obtain ⟨m, hm, hrot⟩ := ih k' (u.rotate 1) v (by omega) hlk'
              (isCycReduced_rotate hu 1) hv heq
            refine ⟨1 + m, ?_, ?_⟩
            · rw [← hk'_len, Nat.add_comm]
              exact hm.add_right 1
            · rw [hrot, List.rotate_rotate]
          · -- u does not start with b
            by_cases hend : u_last = b
            · subst u_last
              -- Check whether u ends with [b, b] or just [b]
              cases hu_r' : u_r with
              | nil =>
                -- u = [b], contradicting u_hd ≠ b
                rw [hu_r'] at hu_end
                rw [hu_end] at hu_hd
                cases hu_hd
                exact False.elim (hstart rfl)
              | cons u_l2 u_r2 =>
                have hu_end2 : u = u_r2.reverse ++ [u_l2, b] := by
                  rw [hu_end, hu_r']; simp
                by_cases hl2 : u_l2 = b
                · subst u_l2
                  -- u = u_r2.reverse ++ [b, b] -> [b, b] * u * [b] = [b, b] ++ u_r2.reverse = u.rotate (3 * u.length - 2)
                  have hrot2 : [b, b] ++ u_r2.reverse = u.rotate (3 * u.length - 2) := by
                    have hlen_u : u.length = u_r2.reverse.length + 2 := by rw [hu_end2]; simp
                    have hmod : (3 * u.length - 2) % u.length = u_r2.reverse.length := by
                      have h1 : 3 * u.length - 2 = 2 * u.length + u_r2.reverse.length := by omega
                      rw [h1, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
                        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
                    rw [← List.rotate_mod, hmod, hu_end2, List.rotate_append_length_eq]
                  have hstep : gmul [b, b] (gmul u [b]) = u.rotate (3 * u.length - 2) := by
                    rw [← hrot2]
                    have hlr2 : LinearReduced ([b, b] ++ u_r2.reverse) :=
                      linearReduced_of_isCycReduced (hrot2 ▸ isCycReduced_rotate hu _)
                    have hcalc : gmul [b, b] (gmul (u_r2.reverse ++ [b, b]) [b]) =
                        linReduce ([b, b] ++ u_r2.reverse) := by
                      simp only [gmul, linReduce_append_linReduce]
                      have : [b, b] ++ (u_r2.reverse ++ [b, b] ++ [b]) =
                          ([b, b] ++ u_r2.reverse) ++ [b, b, b] ++ [] := by simp [List.append_assoc]
                      rw [this, linReduce_cancel_triple, List.append_nil]
                    rw [hu_end2, hcalc, linReduce_of_linearReduced hlr2]
                  rw [hstep] at heq
                  obtain ⟨m, hm, hrot⟩ := ih k' (u.rotate (3 * u.length - 2)) v (by omega) hlk'
                    (isCycReduced_rotate hu _) hv heq
                  refine ⟨(3 * u.length - 2) + m, ?_, ?_⟩
                  · have hu_pos : 1 ≤ u.length := by rw [hu_end2]; simp
                    have h3m : 3 * u.length - 2 ≡ 1 [MOD 3] := by rw [Nat.ModEq]; omega
                    rw [← hk'_len, Nat.add_comm k'.length 1]
                    exact h3m.add hm
                  · rw [hrot, List.rotate_rotate]
                · -- u = u_r.reverse ++ [b] where u_r.reverse ends with u_l2 ≠ b and starts with u_hd ≠ b
                  have hlr_ur : LinearReduced u_r.reverse :=
                    linearReduced_of_append_left (y := [b]) (hu_end ▸ hlru)
                  have hw_lr : LinearReduced ([b, b] ++ u_r.reverse ++ [b, b]) := by
                    have h1 : LinearReduced ([b, b] ++ u_r.reverse) := by
                      apply linearReduced_append_of_ne (by trivial) hlr_ur
                      intro x' c d y' hc hd
                      have hcb : c = b := by
                        have := congrArg List.getLast? hc; simp at this; exact this.symm
                      rw [hcb]
                      have hdu : d = u_hd := by
                        rw [hu_end, hd] at hu_hd
                        cases hu_hd
                        rfl
                      rw [hdu]
                      exact Ne.symm hstart
                    apply linearReduced_append_of_ne h1 (by trivial)
                    intro x' c d y' hc hd
                    cases hd
                    have hc_eq : c = u_l2 := by
                      rw [hu_r', List.reverse_cons] at hc
                      have hgl := congrArg List.getLast? hc
                      rw [show [b, b] ++ (u_r2.reverse ++ [u_l2]) = ([b, b] ++ u_r2.reverse) ++ [u_l2] by
                        simp [List.append_assoc]] at hgl
                      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                        List.getLast?_singleton] at hgl
                      exact (Option.some.inj hgl).symm
                    rw [hc_eq]
                    exact hl2
                  have hw_eq : gmul [b, b] (gmul u [b]) = [b, b] ++ u_r.reverse ++ [b, b] := by
                    rw [hu_end]
                    simp only [gmul, linReduce_append_linReduce]
                    have : [b, b] ++ (u_r.reverse ++ [b] ++ [b]) = [b, b] ++ u_r.reverse ++ [b, b] := by
                      simp [List.append_assoc]
                    rw [this, linReduce_of_linearReduced hw_lr]
                  rw [hw_eq] at heq
                  exfalso
                  exact not_isCycReduced_wrap_sandwich hw_lr hlk'
                    ⟨b :: u_r.reverse ++ [b, b], by simp⟩
                    ⟨[b, b] ++ u_r.reverse ++ [b], by simp [List.append_assoc]⟩
                    (fun hcr => by
                      have hrot : (([b, b] ++ u_r.reverse ++ [b, b]).rotate
                          ([b, b] ++ u_r.reverse).length).take 3 = [b, b, b] := by
                        rw [List.rotate_append_length_eq]; simp
                      exact hcr ([b, b] ++ u_r.reverse).length b hrot)
                    hk'_head (heq ▸ hv)
            · -- u neither starts nor ends with b
              have hw_lr : LinearReduced ([b, b] ++ u ++ [b]) := by
                have h1 : LinearReduced ([b, b] ++ u) := by
                  apply linearReduced_append_of_ne (by trivial) hlru
                  intro x' c d y' hc hd
                  have hcb : c = b := by
                    have := congrArg List.getLast? hc; simp at this; exact this.symm
                  rw [hcb]
                  rw [hu_hd] at hd; cases hd
                  exact Ne.symm hstart
                apply linearReduced_append_of_ne h1 (by trivial)
                intro x' c d y' hc hd
                cases hd
                have hcl : c = u_last := by
                  rw [hu_end] at hc
                  have hgl := congrArg List.getLast? hc
                  rw [show [b, b] ++ (u_r.reverse ++ [u_last]) = ([b, b] ++ u_r.reverse) ++ [u_last] by
                    simp [List.append_assoc]] at hgl
                  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                    List.getLast?_singleton] at hgl
                  exact (Option.some.inj hgl).symm
                rw [hcl]
                exact hend
              have hw_eq : gmul [b, b] (gmul u [b]) = [b, b] ++ u ++ [b] := by
                simp only [gmul, linReduce_append_linReduce]
                have : [b, b] ++ (u ++ [b]) = [b, b] ++ u ++ [b] := by simp [List.append_assoc]
                rw [this, linReduce_of_linearReduced hw_lr]
              rw [hw_eq] at heq
              exfalso
              exact not_isCycReduced_wrap_sandwich hw_lr hlk'
                ⟨b :: u ++ [b], by simp⟩ ⟨[b, b] ++ u, rfl⟩
                (fun hcr => by
                  have hrot : (([b, b] ++ u ++ [b]).rotate ([b, b] ++ u).length).take 3 = [b, b, b] := by
                    rw [List.rotate_append_length_eq]; simp
                  exact hcr ([b, b] ++ u).length b hrot)
                hk'_head (heq ▸ hv)
        · -- s = [b, b], ginv s = [b], k'.length = k.length - 2
          rw [hfactor [b, b] k' hsk] at heq
          have hs_inv : ginv [b, b] = [b] := by cases b <;> rfl
          rw [hs_inv] at heq
          by_cases hend : u_last = b
          · -- u = u_r.reverse ++ [b] -> [b] * (u_r.reverse ++ [b]) * [b, b] = [b] ++ u_r.reverse = u.rotate (3 * u.length - 1)
            subst u_last
            have hrot1 : [b] ++ u_r.reverse = u.rotate (3 * u.length - 1) := by
              have hlen_u : u.length = u_r.reverse.length + 1 := by rw [hu_end]; simp
              have hmod : (3 * u.length - 1) % u.length = u_r.reverse.length := by
                have h1 : 3 * u.length - 1 = 2 * u.length + u_r.reverse.length := by omega
                rw [h1, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
                  Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
              rw [← List.rotate_mod, hmod, hu_end, List.rotate_append_length_eq]
            have hstep : gmul [b] (gmul u [b, b]) = u.rotate (3 * u.length - 1) := by
              rw [← hrot1]
              have hlr1 : LinearReduced ([b] ++ u_r.reverse) :=
                linearReduced_of_isCycReduced (hrot1 ▸ isCycReduced_rotate hu _)
              have hcalc : gmul [b] (gmul (u_r.reverse ++ [b]) [b, b]) =
                  linReduce ([b] ++ u_r.reverse) := by
                simp only [gmul, linReduce_append_linReduce]
                have : [b] ++ (u_r.reverse ++ [b] ++ [b, b]) =
                    ([b] ++ u_r.reverse) ++ [b, b, b] ++ [] := by simp [List.append_assoc]
                rw [this, linReduce_cancel_triple, List.append_nil]
              rw [hu_end, hcalc, linReduce_of_linearReduced hlr1]
            rw [hstep] at heq
            obtain ⟨m, hm, hrot⟩ := ih k' (u.rotate (3 * u.length - 1)) v (by omega) hlk'
              (isCycReduced_rotate hu _) hv heq
            refine ⟨(3 * u.length - 1) + m, ?_, ?_⟩
            · have hu_pos : 1 ≤ u.length := by rw [hu_end]; simp
              have h3m : 3 * u.length - 1 ≡ 2 [MOD 3] := by rw [Nat.ModEq]; omega
              rw [← hk'_len, Nat.add_comm k'.length 2]
              exact h3m.add hm
            · rw [hrot, List.rotate_rotate]
          · -- u does not end with b
            by_cases hstart : u_hd = b
            · subst u_hd
              -- Check whether u starts with [b, b] or just [b]
              cases hu_tl : u_tl with
              | nil =>
                -- u = [b], contradicting u_last ≠ b
                rw [hu_tl] at hu_hd
                rw [hu_hd] at hu_end
                have := congrArg List.getLast? hu_end
                simp at this
                exact False.elim (hend this.symm)
              | cons u_hd2 u_tl2 =>
                have hu_hd2 : u = b :: u_hd2 :: u_tl2 := by rw [hu_hd, hu_tl]
                by_cases hhd2 : u_hd2 = b
                · subst u_hd2
                  -- u = [b, b] ++ u_tl2 -> [b] * ([b, b] ++ u_tl2) * [b, b] = u_tl2 ++ [b, b] = u.rotate 2
                  have hrot2 : u_tl2 ++ [b, b] = u.rotate 2 := by
                    have hsplit : u = [b, b] ++ u_tl2 := hu_hd2
                    have : ([b, b] : List Bool).length = 2 := rfl
                    rw [hsplit, ← this, List.rotate_append_length_eq]
                  have hstep : gmul [b] (gmul u [b, b]) = u.rotate 2 := by
                    rw [← hrot2]
                    have hlr2 : LinearReduced (u_tl2 ++ [b, b]) :=
                      linearReduced_of_isCycReduced (hrot2 ▸ isCycReduced_rotate hu 2)
                    have hcalc : gmul [b] (gmul ([b, b] ++ u_tl2) [b, b]) =
                        linReduce (u_tl2 ++ [b, b]) := by
                      simp only [gmul, linReduce_append_linReduce]
                      have : [b] ++ ([b, b] ++ u_tl2 ++ [b, b]) =
                          [] ++ [b, b, b] ++ (u_tl2 ++ [b, b]) := by simp [List.append_assoc]
                      rw [this, linReduce_cancel_triple, List.nil_append]
                    rw [show u = [b, b] ++ u_tl2 from hu_hd2, hcalc, linReduce_of_linearReduced hlr2]
                  rw [hstep] at heq
                  obtain ⟨m, hm, hrot⟩ := ih k' (u.rotate 2) v (by omega) hlk'
                    (isCycReduced_rotate hu 2) hv heq
                  refine ⟨2 + m, ?_, ?_⟩
                  · rw [← hk'_len, Nat.add_comm]
                    exact hm.add_right 2
                  · rw [hrot, List.rotate_rotate]
                · -- u = b :: u_tl where u_tl starts with u_hd2 ≠ b and ends with u_last ≠ b
                  have hlr_tl : LinearReduced u_tl := linearReduced_tail (hu_hd ▸ hlru)
                  have hw_lr : LinearReduced ([b, b] ++ u_tl ++ [b, b]) := by
                    have h1 : LinearReduced ([b, b] ++ u_tl) := by
                      apply linearReduced_append_of_ne (by trivial) hlr_tl
                      intro x' c d y' hc hd
                      have hcb : c = b := by
                        have := congrArg List.getLast? hc; simp at this; exact this.symm
                      rw [hcb]
                      rw [hu_tl] at hd
                      cases hd
                      exact Ne.symm hhd2
                    apply linearReduced_append_of_ne h1 (by trivial)
                    intro x' c d y' hc hd
                    cases hd
                    have hcl : c = u_last := by
                      have htl_ne : u_tl ≠ [] := by rw [hu_tl]; exact List.cons_ne_nil _ _
                      have htl_last : u_tl.getLast? = some u_last := by
                        have h1' := congrArg List.getLast? (hu_hd.symm.trans hu_end)
                        rw [List.getLast?_cons_of_ne_nil htl_ne,
                          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                          List.getLast?_singleton] at h1'
                        exact h1'
                      have hgl := congrArg List.getLast? hc
                      rw [List.getLast?_append_of_ne_nil _ htl_ne, htl_last,
                        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                        List.getLast?_singleton] at hgl
                      exact (Option.some.inj hgl).symm
                    rw [hcl]
                    exact hend
                  have hw_eq : gmul [b] (gmul u [b, b]) = [b, b] ++ u_tl ++ [b, b] := by
                    rw [hu_hd]
                    simp only [gmul, linReduce_append_linReduce]
                    have : [b] ++ (b :: u_tl ++ [b, b]) = [b, b] ++ u_tl ++ [b, b] := by
                      simp [List.append_assoc]
                    rw [this, linReduce_of_linearReduced hw_lr]
                  rw [hw_eq] at heq
                  exfalso
                  exact not_isCycReduced_wrap_sandwich hw_lr hlk'
                    ⟨b :: u_tl ++ [b, b], by simp⟩
                    ⟨[b, b] ++ u_tl ++ [b], by simp [List.append_assoc]⟩
                    (fun hcr => by
                      have hrot : (([b, b] ++ u_tl ++ [b, b]).rotate
                          ([b, b] ++ u_tl).length).take 3 = [b, b, b] := by
                        rw [List.rotate_append_length_eq]; simp
                      exact hcr ([b, b] ++ u_tl).length b hrot)
                    hk'_head (heq ▸ hv)
            · -- u neither starts nor ends with b
              have hw_lr : LinearReduced ([b] ++ u ++ [b, b]) := by
                have h1 : LinearReduced ([b] ++ u) := by
                  apply linearReduced_append_of_ne (by trivial) hlru
                  intro x' c d y' hc hd
                  have hcb : c = b := by
                    have := congrArg List.getLast? hc; simp at this; exact this.symm
                  rw [hcb]
                  rw [hu_hd] at hd; cases hd
                  exact Ne.symm hstart
                apply linearReduced_append_of_ne h1 (by trivial)
                intro x' c d y' hc hd
                cases hd
                have hcl : c = u_last := by
                  rw [hu_end] at hc
                  have hgl := congrArg List.getLast? hc
                  rw [show [b] ++ (u_r.reverse ++ [u_last]) = ([b] ++ u_r.reverse) ++ [u_last] by
                    simp [List.append_assoc]] at hgl
                  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                    List.getLast?_singleton] at hgl
                  exact (Option.some.inj hgl).symm
                rw [hcl]
                exact hend
              have hw_eq : gmul [b] (gmul u [b, b]) = [b] ++ u ++ [b, b] := by
                simp only [gmul, linReduce_append_linReduce]
                have : [b] ++ (u ++ [b, b]) = [b] ++ u ++ [b, b] := by simp [List.append_assoc]
                rw [this, linReduce_of_linearReduced hw_lr]
              rw [hw_eq] at heq
              exfalso
              exact not_isCycReduced_wrap_sandwich hw_lr hlk'
                ⟨u ++ [b, b], rfl⟩ ⟨[b] ++ u ++ [b], by simp [List.append_assoc]⟩
                (fun hcr => by
                  have hrot : (([b] ++ u ++ [b, b]).rotate ([b] ++ u).length).take 3 = [b, b, b] := by
                    rw [List.rotate_append_length_eq]; simp
                  exact hcr ([b] ++ u).length b hrot)
                hk'_head (heq ▸ hv)

lemma kConj_implies_rot3Eq {u v : List Bool} (hu : IsCycReduced u) (hv : IsCycReduced v)
    (h : KConj u v) : Rot3Eq u v := by
  obtain ⟨k, hk, heq⟩ := h
  set k' := linReduce k
  have hk'_dvd : 3 ∣ k'.length := by
    have hm : k'.length % 3 = k.length % 3 := linReduce_length_mod3 k
    obtain ⟨q, hq⟩ := hk
    omega
  have heq' : v = gmul (ginv k') (gmul u k') := by
    rw [← linReduce_of_linearReduced (linearReduced_of_isCycReduced hv), heq,
      ginv_linReduce, gmul_linReduce_right]
  obtain ⟨m, hm, hrot⟩ := conj_cycReduced k'.length k' u v le_rfl (linReduce_linearReduced k) hu hv heq'
  have hm3 : 3 ∣ m := by
    rw [Nat.ModEq] at hm
    obtain ⟨q, hq⟩ := hk'_dvd
    omega
  obtain ⟨q, rfl⟩ := hm3
  exact rot3Eq_symm ⟨q, hrot⟩

lemma flip_kConj {n : ℕ} [NeZero n] {A B : Circle n} (h : Flip A B) :
    KConj (toList A) (toList B) := by
  obtain ⟨i, hd1, hd2, hd3, h1, h2, hB⟩ := h
  have hn : 3 ≤ n := (distinct_three_iff i).mp ⟨hd1, hd2, hd3⟩
  set r := i.val
  have hr_lt : r < n := ZMod.val_lt i
  set b := A i
  have hi_eq : (r : ZMod n) = i := ZMod.natCast_zmod_val i
  have hAi : A (r : ZMod n) = b := by rw [hi_eq]
  have hAi1 : A ((r + 1 : ℕ) : ZMod n) = b := by
    rw [Nat.cast_add, Nat.cast_one, hi_eq, ← h1]
  have hAi2 : A ((r + 2 : ℕ) : ZMod n) = b := by
    rw [Nat.cast_add, show ((2 : ℕ) : ZMod n) = 2 from rfl, hi_eq, ← h2, ← h1]
  by_cases hcase : r + 2 < n
  · -- Internal flip at r, r+1, r+2
    have hA_eq : toList A = (toList A).take r ++ [b, b, b] ++ (toList A).drop (r + 3) := by
      apply List.ext_getElem
      · simp [toList_length]; omega
      · intro idx hi1 hi2
        by_cases hlt1 : idx < r
        · rw [List.getElem_append_left (by simp [toList_length]; omega),
            List.getElem_append_left (by simp [toList_length]; omega), List.getElem_take]
        · by_cases hlt2 : idx < r + 3
          · rw [List.getElem_append_left (by simp [toList_length]; omega),
              List.getElem_append_right (by simp [toList_length]; omega)]
            have hlt_r : ((toList A).take r).length = r := by simp [toList_length]; omega
            simp only [hlt_r]
            rw [toList_getElem]
            have hidx : idx = r ∨ idx = r + 1 ∨ idx = r + 2 := by omega
            rcases hidx with rfl | rfl | rfl
            · simpa using hAi
            · simpa [Nat.add_sub_cancel_left] using hAi1
            · simpa [Nat.add_sub_cancel_left] using hAi2
          · rw [List.getElem_append_right (by simp [toList_length]; omega)]
            have hlt_r : ((toList A).take r ++ [b, b, b]).length = r + 3 := by
              simp [toList_length]; omega
            simp only [hlt_r, List.getElem_drop]
            congr 1; omega
    have hB_eq : toList B = (toList A).take r ++ [!b, !b, !b] ++ (toList A).drop (r + 3) := by
      apply List.ext_getElem
      · simp [toList_length]; omega
      · intro idx hi1 hi2
        have hidx_lt : idx < n := by rw [toList_length] at hi1; exact hi1
        rw [toList_getElem, hB]
        have hi_cast1 : i + 1 = ((r + 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_add, Nat.cast_one, hi_eq]
        have hi_cast2 : i + 2 = ((r + 2 : ℕ) : ZMod n) := by
          rw [Nat.cast_add, show ((2 : ℕ) : ZMod n) = 2 from rfl, hi_eq]
        by_cases hlt1 : idx < r
        · rw [List.getElem_append_left (by simp [toList_length]; omega),
            List.getElem_append_left (by simp [toList_length]; omega), List.getElem_take,
            toList_getElem]
          have hne : ¬ ((idx : ZMod n) = i ∨ (idx : ZMod n) = i + 1 ∨ (idx : ZMod n) = i + 2) := by
            rw [hi_cast1, hi_cast2, ← hi_eq]
            rintro (e | e | e)
            · have := zmod_natCast_inj_lt hidx_lt hr_lt e; omega
            · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
            · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
          rw [if_neg hne]
        · by_cases hlt2 : idx < r + 3
          · rw [List.getElem_append_left (by simp [toList_length]; omega),
              List.getElem_append_right (by simp [toList_length]; omega)]
            have hlt_r : ((toList A).take r).length = r := by simp [toList_length]; omega
            simp only [hlt_r]
            have hidx : idx = r ∨ idx = r + 1 ∨ idx = r + 2 := by omega
            rcases hidx with rfl | rfl | rfl
            · simp [hi_eq, b]
            · simp [← hi_cast1, ← h1, b]
            · simp [← hi_cast2, ← h2, ← h1, b]
          · rw [List.getElem_append_right (by simp [toList_length]; omega)]
            have hlt_r : ((toList A).take r ++ [!b, !b, !b]).length = r + 3 := by
              simp [toList_length]; omega
            simp only [hlt_r, List.getElem_drop, toList_getElem]
            have hne : ¬ ((idx : ZMod n) = i ∨ (idx : ZMod n) = i + 1 ∨ (idx : ZMod n) = i + 2) := by
              rw [hi_cast1, hi_cast2, ← hi_eq]
              rintro (e | e | e)
              · have := zmod_natCast_inj_lt hidx_lt hr_lt e; omega
              · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
              · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
            rw [if_neg hne]
            congr 2; omega
    refine ⟨[], ⟨0, rfl⟩, ?_⟩
    rw [hA_eq, hB_eq]
    simp only [ginv, ginvRaw, gmul, linReduce, List.foldr_nil, List.append_nil, List.nil_append]
    change linReduce ((toList A).take r ++ [!b, !b, !b] ++ (toList A).drop (r + 3)) =
      linReduce (linReduce ((toList A).take r ++ [b, b, b] ++ (toList A).drop (r + 3)))
    rw [linReduce_cancel_triple, linReduce_cancel_triple,
      linReduce_of_linearReduced (linReduce_linearReduced _)]
  · -- Wrap-around flip: r = n - 2 or r = n - 1
    have hr_cases : r = n - 2 ∨ r = n - 1 := by omega
    rcases hr_cases with hr2 | hr1
    · -- r = n - 2: positions n-2, n-1, 0
      set mid := ((toList A).drop 1).take (n - 3)
      have hmid_len : mid.length = n - 3 := by simp [mid, toList_length]; omega
      have hi0 : i = ((n - 2 : ℕ) : ZMod n) := by rw [← hr2, hi_eq]
      have hi1' : i + 1 = ((n - 1 : ℕ) : ZMod n) := by
        rw [hi0, ← Nat.cast_one, ← Nat.cast_add, show n - 2 + 1 = n - 1 by omega]
      have hi2' : i + 2 = ((0 : ℕ) : ZMod n) := by
        rw [hi0, show (2 : ZMod n) = ((2 : ℕ) : ZMod n) from rfl,
          zmod_sub_natCast_add 2 (by omega), Nat.cast_zero]
      have hA_eq : toList A = [b] ++ mid ++ [b, b] := by
        apply List.ext_getElem
        · simp [toList_length, hmid_len]; omega
        · intro idx hi1 hi2
          rw [toList_getElem]
          have hidx_lt : idx < n := by rw [toList_length] at hi1; exact hi1
          by_cases h0 : idx = 0
          · subst h0
            simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_zero]
            rw [← hi2', ← h2, ← h1]
          · by_cases hm : idx < n - 2
            · rw [List.getElem_append_left (by simp [hmid_len]; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_singleton, mid, List.getElem_take, List.getElem_drop,
                toList_getElem]
              congr 2; omega
            · rw [List.getElem_append_right (by simp [hmid_len]; omega)]
              have hlen1 : ([b] ++ mid).length = n - 2 := by simp [hmid_len]; omega
              simp only [hlen1]
              have hcases : idx = n - 2 ∨ idx = n - 1 := by omega
              rcases hcases with rfl | rfl
              · simp only [Nat.sub_self, List.getElem_cons_zero, ← hi0, b]
              · have hsub : n - 1 - (n - 2) = 1 := by omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, ← hi1', ← h1, b]
      have hB_eq : toList B = [!b] ++ mid ++ [!b, !b] := by
        apply List.ext_getElem
        · simp [toList_length, hmid_len]; omega
        · intro idx hi1 hi2
          rw [toList_getElem, hB]
          have hidx_lt : idx < n := by rw [toList_length] at hi1; exact hi1
          by_cases h0 : idx = 0
          · subst h0
            have hpos : ((0 : ℕ) : ZMod n) = i + 2 := hi2'.symm
            rw [if_pos (Or.inr (Or.inr hpos)), hpos, ← h2, ← h1]
            rfl
          · by_cases hm : idx < n - 2
            · rw [List.getElem_append_left (by simp [hmid_len]; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_singleton, mid, List.getElem_take, List.getElem_drop,
                toList_getElem]
              have hne : ¬ ((idx : ZMod n) = i ∨ (idx : ZMod n) = i + 1 ∨ (idx : ZMod n) = i + 2) := by
                rw [hi1', hi2', hi0]
                rintro (e | e | e)
                · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
                · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
                · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
              rw [if_neg hne]
              congr 2; omega
            · rw [List.getElem_append_right (by simp [hmid_len]; omega)]
              have hlen1 : ([!b] ++ mid).length = n - 2 := by simp [hmid_len]; omega
              simp only [hlen1]
              have hcases : idx = n - 2 ∨ idx = n - 1 := by omega
              rcases hcases with rfl | rfl
              · have hpos : ((n - 2 : ℕ) : ZMod n) = i := hi0.symm
                rw [if_pos (Or.inl hpos), hpos]
                simp [Nat.sub_self, b]
              · have hpos : ((n - 1 : ℕ) : ZMod n) = i + 1 := hi1'.symm
                have hsub : n - 1 - (n - 2) = 1 := by omega
                rw [if_pos (Or.inr (Or.inl hpos)), hpos, ← h1]
                simp [hsub, b]
      refine ⟨[b, !b, !b], ⟨1, rfl⟩, ?_⟩
      rw [hA_eq, hB_eq]
      have hk_inv : ginv [b, !b, !b] = [!b, b, b] := by cases b <;> rfl
      rw [hk_inv]
      simp only [gmul, linReduce_append_linReduce]
      have hL : [!b, b, b] ++ ([b] ++ mid ++ [b, b] ++ [b, !b, !b]) =
          [!b] ++ [b, b, b] ++ (mid ++ [b, b, b] ++ [!b, !b]) := by simp [List.append_assoc]
      rw [hL, linReduce_cancel_triple]
      have hR : [!b] ++ (mid ++ [b, b, b] ++ [!b, !b]) =
          ([!b] ++ mid) ++ [b, b, b] ++ [!b, !b] := by simp [List.append_assoc]
      rw [hR, linReduce_cancel_triple]
    · -- r = n - 1: positions n-1, 0, 1
      set mid := ((toList A).drop 2).take (n - 3)
      have hmid_len : mid.length = n - 3 := by simp [mid, toList_length]; omega
      have hi0 : i = ((n - 1 : ℕ) : ZMod n) := by rw [← hr1, hi_eq]
      have hi1' : i + 1 = ((0 : ℕ) : ZMod n) := by
        rw [hi0, show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from (Nat.cast_one).symm,
          zmod_sub_natCast_add 1 (by omega), Nat.cast_zero]
      have hi2' : i + 2 = ((1 : ℕ) : ZMod n) := by
        have h12 : i + 2 = (i + 1) + 1 := by ring
        rw [h12, hi1', Nat.cast_zero, zero_add, Nat.cast_one]
      have hA_eq : toList A = [b, b] ++ mid ++ [b] := by
        apply List.ext_getElem
        · simp [toList_length, hmid_len]; omega
        · intro idx hi1 hi2
          rw [toList_getElem]
          have hidx_lt : idx < n := by rw [toList_length] at hi1; exact hi1
          by_cases h0 : idx < 2
          · rw [List.getElem_append_left (by simp [hmid_len]; omega),
              List.getElem_append_left (by simp; omega)]
            interval_cases idx
            · rw [← hi1', ← h1]; rfl
            · rw [← hi2', ← h2, ← h1]; rfl
          · by_cases hm : idx < n - 1
            · rw [List.getElem_append_left (by simp [hmid_len]; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_cons, List.length_nil, mid, List.getElem_take, List.getElem_drop,
                toList_getElem]
              congr 2; omega
            · rw [List.getElem_append_right (by simp [hmid_len]; omega)]
              have hlen1 : ([b, b] ++ mid).length = n - 1 := by simp [hmid_len]; omega
              simp only [hlen1]
              have heqi : idx = n - 1 := by omega
              subst heqi
              rw [← hi0]; simp [Nat.sub_self, b]
      have hB_eq : toList B = [!b, !b] ++ mid ++ [!b] := by
        apply List.ext_getElem
        · simp [toList_length, hmid_len]; omega
        · intro idx hi1 hi2
          rw [toList_getElem, hB]
          have hidx_lt : idx < n := by rw [toList_length] at hi1; exact hi1
          by_cases h0 : idx < 2
          · rw [List.getElem_append_left (by simp [hmid_len]; omega),
              List.getElem_append_left (by simp; omega)]
            interval_cases idx
            · have hpos : ((0 : ℕ) : ZMod n) = i + 1 := hi1'.symm
              rw [if_pos (Or.inr (Or.inl hpos)), hpos, ← h1]; rfl
            · have hpos : ((1 : ℕ) : ZMod n) = i + 2 := hi2'.symm
              rw [if_pos (Or.inr (Or.inr hpos)), hpos, ← h2, ← h1]; rfl
          · by_cases hm : idx < n - 1
            · rw [List.getElem_append_left (by simp [hmid_len]; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_cons, List.length_nil, mid, List.getElem_take, List.getElem_drop,
                toList_getElem]
              have hne : ¬ ((idx : ZMod n) = i ∨ (idx : ZMod n) = i + 1 ∨ (idx : ZMod n) = i + 2) := by
                rw [hi1', hi2', hi0]
                rintro (e | e | e)
                · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
                · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
                · have := zmod_natCast_inj_lt hidx_lt (by omega) e; omega
              rw [if_neg hne]
              congr 2; omega
            · rw [List.getElem_append_right (by simp [hmid_len]; omega)]
              have hlen1 : ([!b, !b] ++ mid).length = n - 1 := by simp [hmid_len]; omega
              simp only [hlen1]
              have heqi : idx = n - 1 := by omega
              subst heqi
              have hpos : ((n - 1 : ℕ) : ZMod n) = i := hi0.symm
              rw [if_pos (Or.inl hpos), hpos]
              simp [Nat.sub_self, b]
      refine ⟨[b, b, !b], ⟨1, rfl⟩, ?_⟩
      rw [hA_eq, hB_eq]
      have hk_inv : ginv [b, b, !b] = [!b, !b, b] := by cases b <;> rfl
      rw [hk_inv]
      simp only [gmul, linReduce_append_linReduce]
      have hL : [!b, !b, b] ++ ([b, b] ++ mid ++ [b] ++ [b, b, !b]) =
          [!b, !b] ++ [b, b, b] ++ (mid ++ [b, b, b] ++ [!b]) := by simp [List.append_assoc]
      rw [hL, linReduce_cancel_triple]
      have hR : [!b, !b] ++ (mid ++ [b, b, b] ++ [!b]) =
          ([!b, !b] ++ mid) ++ [b, b, b] ++ [!b] := by simp [List.append_assoc]
      rw [hR, linReduce_cancel_triple]

lemma rel_kConj {n : ℕ} [NeZero n] {A B : Circle n}
    (h : Relation.ReflTransGen Flip A B) : KConj (toList A) (toList B) := by
  induction h with
  | refl => exact kConj_refl _
  | tail _ step ih => exact kConj_trans ih (flip_kConj step)

lemma rel_implies_rot3Eq {n : ℕ} [NeZero n] {A B : Circle n}
    (h : Relation.ReflTransGen Flip A B) :
    Rot3Eq (cycReduce (toList A)) (cycReduce (toList B)) := by
  have hk := kConj_trans (kConj_symm (cycReduce_kConj (toList A)))
    (kConj_trans (rel_kConj h) (cycReduce_kConj (toList B)))
  exact kConj_implies_rot3Eq (cycReduce_isCycReduced _) (cycReduce_isCycReduced _) hk

/-! Section 4: Completeness via sliding `000` blocks and padded canonical forms -/

lemma flip_at {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Circle n) (i : ZMod n)
    (h1 : A i = A (i + 1)) (h2 : A (i + 1) = A (i + 2)) :
    Flip A (fun j => if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j) := by
  obtain ⟨hd1, hd2, hd3⟩ := (distinct_three_iff i).mpr hn
  exact ⟨i, hd1, hd2, hd3, h1, h2, fun _ => rfl⟩

lemma slide_at {n : ℕ} [NeZero n] (hn : 4 ≤ n) (A : Circle n) (i : ZMod n)
    (h0 : A i = false) (h1 : A (i + 1) = false) (h2 : A (i + 2) = false) :
    Relation.ReflTransGen Flip A
      (fun j => if j = i then A (i + 3) else if j = i + 3 then false else A j) := by
  cases h3 : A (i + 3) with
  | false =>
    have heq : (fun j => if j = i then false else if j = i + 3 then false else A j) = A := by
      funext j
      by_cases hj1 : j = i
      · subst hj1; simp [h0]
      · by_cases hj2 : j = i + 3
        · subst hj2; simp [hj1, h3]
        · simp [hj1, hj2]
    rw [heq]
  | true =>
    have h10 : (1 : ZMod n) ≠ 0 := by simpa using zmod_natCast_ne_zero (n := n) 1 (by omega) (by omega)
    have h20 : (2 : ZMod n) ≠ 0 := by simpa using zmod_natCast_ne_zero (n := n) 2 (by omega) (by omega)
    have h30 : (3 : ZMod n) ≠ 0 := by simpa using zmod_natCast_ne_zero (n := n) 3 (by omega) (by omega)
    set M : Circle n := fun j => if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j
    have step1 : Flip A M := flip_at (by omega) A i (by rw [h0, h1]) (by rw [h1, h2])
    have hM1 : M (i + 1) = true := by simp [M, h1]
    have hM2 : M (i + 2) = true := by simp [M, h2]
    have hM3 : M (i + 3) = true := by
      have hne : ¬ (i + 3 = i ∨ i + 3 = i + 1 ∨ i + 3 = i + 2) := by
        rintro (e | e | e)
        · exact h30 (by linear_combination e)
        · exact h20 (by linear_combination e)
        · exact h10 (by linear_combination e)
      rw [show M (i + 3) = if i + 3 = i ∨ i + 3 = i + 1 ∨ i + 3 = i + 2 then !A (i + 3) else A (i + 3) from rfl,
        if_neg hne, h3]
    have step2 : Flip M (fun j => if j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 2 then !M j else M j) :=
      flip_at (by omega) M (i + 1) (by rw [hM1, show i + 1 + 1 = i + 2 by ring, hM2])
        (by rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring, hM2, hM3])
    have hfinal : (fun j => if j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 2 then !M j else M j) =
        (fun j => if j = i then true else if j = i + 3 then false else A j) := by
      funext j
      rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring]
      by_cases hj0 : j = i
      · subst j
        have hne : ¬ (i = i + 1 ∨ i = i + 2 ∨ i = i + 3) := by
          rintro (e | e | e)
          · exact h10 (by linear_combination -e)
          · exact h20 (by linear_combination -e)
          · exact h30 (by linear_combination -e)
        rw [if_neg hne, if_pos rfl]
        simp [M, h0]
      · by_cases hj1 : j = i + 1
        · subst j; simp [M, hj0, h1]
        · by_cases hj2 : j = i + 2
          · subst j; simp [M, hj0, h2]
          · by_cases hj3 : j = i + 3
            · subst j; simp [M, hj0, hj1, hj2, h3]
            · simp [M, hj0, hj1, hj2, hj3]
    rw [hfinal] at step2
    exact (Relation.ReflTransGen.single step1).tail step2

def ringWithZero (n : ℕ) [NeZero n] (w : List Bool) (k : ℕ) : Circle n :=
  fun j => fromList n (w.rotate k ++ [false, false, false]) (j - (k : ZMod n))

lemma ringWithZero_step {n : ℕ} [NeZero n] (hn : 4 ≤ n) (w : List Bool) (hw : w.length = n - 3)
    (k : ℕ) :
    Relation.ReflTransGen Flip (ringWithZero n w k) (ringWithZero n w (k + 1)) := by
  have hlen : (w.rotate k ++ [false, false, false]).length = n := by simp [hw]; omega
  have hlen1 : (w.rotate (k + 1) ++ [false, false, false]).length = n := by simp [hw]; omega
  have hwpos : 0 < w.length := by omega
  set i : ZMod n := (k : ZMod n) - 3
  have hi_sub : ∀ (t : ℕ), t < n → ((k : ZMod n) - 3 + (t : ZMod n)) - (k : ZMod n) =
      (((n - 3 + t) % n : ℕ) : ZMod n) := by
    intro t _
    rw [ZMod.natCast_mod, Nat.cast_add]
    have h3 : ((n - 3 : ℕ) : ZMod n) = -3 := by
      have : ((n - 3 : ℕ) : ZMod n) + 3 = 0 := by
        simpa using zmod_sub_natCast_add 3 (by omega : 3 ≤ n)
      linear_combination this
    rw [h3]; ring
  have hget_rwz : ∀ (m : ℕ) (j : ZMod n),
      ringWithZero n w m j =
        (w.rotate m ++ [false, false, false])[(j - (m : ZMod n)).val]'(by
          have := ZMod.val_lt (j - (m : ZMod n)); simp [hw]; omega) := by
    intro m j
    simp only [ringWithZero, fromList, List.getD_eq_getElem?_getD]
    have hlt : (j - (m : ZMod n)).val < (w.rotate m ++ [false, false, false]).length := by
      have := ZMod.val_lt (j - (m : ZMod n)); simp [hw]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  have h0 : ringWithZero n w k i = false := by
    rw [hget_rwz]
    have hv : (i - (k : ZMod n)).val = n - 3 := by
      have hsub : i - (k : ZMod n) = ((n - 3 : ℕ) : ZMod n) := by
        have := hi_sub 0 (by omega)
        simp only [Nat.cast_zero, add_zero, Nat.mod_eq_of_lt (by omega : n - 3 < n)] at this
        exact this
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    rw [List.getElem_append_right (by simp [hw, hv])]
    simp [hv, hw]
  have h1 : ringWithZero n w k (i + 1) = false := by
    rw [hget_rwz]
    have hv : (i + 1 - (k : ZMod n)).val = n - 2 := by
      have hsub : i + 1 - (k : ZMod n) = ((n - 2 : ℕ) : ZMod n) := by
        have := hi_sub 1 (by omega)
        simp only [Nat.cast_one, show n - 3 + 1 = n - 2 by omega,
          Nat.mod_eq_of_lt (by omega : n - 2 < n)] at this
        exact this
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    rw [List.getElem_append_right (by simp only [List.length_rotate, hw, hv]; omega)]
    have hidx : (i + 1 - (k : ZMod n)).val - (w.rotate k).length = 1 := by
      simp only [List.length_rotate, hw, hv]; omega
    simp only [hidx]; rfl
  have h2 : ringWithZero n w k (i + 2) = false := by
    rw [hget_rwz]
    have hv : (i + 2 - (k : ZMod n)).val = n - 1 := by
      have hsub : i + 2 - (k : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        have := hi_sub 2 (by omega)
        simp only [Nat.cast_ofNat, show n - 3 + 2 = n - 1 by omega,
          Nat.mod_eq_of_lt (by omega : n - 1 < n)] at this
        exact this
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    rw [List.getElem_append_right (by simp only [List.length_rotate, hw, hv]; omega)]
    have hidx : (i + 2 - (k : ZMod n)).val - (w.rotate k).length = 2 := by
      simp only [List.length_rotate, hw, hv]; omega
    simp only [hidx]; rfl
  have hslide := slide_at hn (ringWithZero n w k) i h0 h1 h2
  convert hslide using 1
  funext j
  have hi3 : i + 3 = (k : ZMod n) := by simp [i]
  have h_eq_k1 : j - ((k + 1 : ℕ) : ZMod n) = (j - (k : ZMod n)) - 1 := by
    push_cast; ring
  by_cases hj0 : j = i
  · subst hj0
    rw [if_pos rfl, hget_rwz, hget_rwz]
    have hv1 : (i + 3 - (k : ZMod n)).val = 0 := by rw [hi3, sub_self, ZMod.val_zero]
    have hv2 : (i - ((k + 1 : ℕ) : ZMod n)).val = n - 4 := by
      have hsub : i - ((k + 1 : ℕ) : ZMod n) = ((n - 4 : ℕ) : ZMod n) := by
        have h4 : ((n - 4 : ℕ) : ZMod n) + 4 = 0 := by
          simpa using zmod_sub_natCast_add 4 (by omega : 4 ≤ n)
        simp only [i]; push_cast; linear_combination -h4
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    rw [List.getElem_append_left (by simp only [List.length_rotate, hw, hv2]; omega),
      List.getElem_append_left (by simp only [List.length_rotate, hw, hv1]; omega)]
    simp only [hv1, hv2, List.getElem_rotate]
    congr 1
    have h1' : (n - 4 + (k + 1)) % w.length = (w.length + k) % w.length := by
      congr 1; omega
    rw [h1', Nat.add_mod_left, Nat.zero_add]
  · by_cases hj3 : j = i + 3
    · subst hj3
      rw [if_neg hj0, if_pos rfl, hget_rwz]
      have hv2 : (i + 3 - ((k + 1 : ℕ) : ZMod n)).val = n - 1 := by
        have hsub : i + 3 - ((k + 1 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
          have h1' : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
            simpa using zmod_sub_natCast_add 1 (by omega : 1 ≤ n)
          rw [hi3]; push_cast; linear_combination -h1'
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      rw [List.getElem_append_right (by simp only [List.length_rotate, hw, hv2]; omega)]
      have hidx : (i + 3 - ((k + 1 : ℕ) : ZMod n)).val - (w.rotate (k + 1)).length = 2 := by
        simp only [List.length_rotate, hw, hv2]; omega
      simp only [hidx]; rfl
    · rw [if_neg hj0, if_neg hj3, hget_rwz, hget_rwz]
      set d := (j - (k : ZMod n)).val
      have hd_lt : d < n := ZMod.val_lt _
      have hd_ne0 : d ≠ 0 := by
        intro hd0
        apply hj3
        have : j - (k : ZMod n) = 0 := (ZMod.val_eq_zero _).mp hd0
        rw [hi3]; linear_combination this
      have hd_ne_n3 : d ≠ n - 3 := by
        intro hdn3
        apply hj0
        have hval : (d : ZMod n) = j - (k : ZMod n) := ZMod.natCast_zmod_val _
        have : j - (k : ZMod n) = ((n - 3 : ℕ) : ZMod n) := by rw [← hval, hdn3]
        have h3' : ((n - 3 : ℕ) : ZMod n) + 3 = 0 := by
          simpa using zmod_sub_natCast_add 3 (by omega : 3 ≤ n)
        simp only [i]; linear_combination this + h3'
      have hv_next : (j - ((k + 1 : ℕ) : ZMod n)).val = d - 1 := by
        have hsub : j - ((k + 1 : ℕ) : ZMod n) = ((d - 1 : ℕ) : ZMod n) := by
          have hval : (d : ZMod n) = j - (k : ZMod n) := ZMod.natCast_zmod_val _
          have hd1 : ((d - 1 : ℕ) : ZMod n) + 1 = (d : ZMod n) := by
            rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from (Nat.cast_one).symm,
              ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
          rw [h_eq_k1, ← hval]
          linear_combination -hd1
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      by_cases hd_lt_w : d < n - 3
      · rw [List.getElem_append_left (by simp only [List.length_rotate, hw, hv_next]; omega),
          List.getElem_append_left (by simp only [List.length_rotate, hw]; omega)]
        simp only [hv_next, List.getElem_rotate]
        congr 1; congr 1; omega
      · have hd_cases : d = n - 2 ∨ d = n - 1 := by omega
        rcases hd_cases with hd2 | hd1
        · rw [List.getElem_append_right (by simp only [List.length_rotate, hw, hv_next, hd2]; omega),
            List.getElem_append_right (by simp only [List.length_rotate, hw]; omega)]
          have h1' : (j - ((k + 1 : ℕ) : ZMod n)).val - (w.rotate (k + 1)).length = 0 := by
            simp only [List.length_rotate, hw, hv_next, hd2]; omega
          have h2' : (j - (k : ZMod n)).val - (w.rotate k).length = 1 := by
            change d - (w.rotate k).length = 1
            simp only [List.length_rotate, hw, hd2]; omega
          simp only [h1', h2']; rfl
        · rw [List.getElem_append_right (by simp only [List.length_rotate, hw, hv_next, hd1]; omega),
            List.getElem_append_right (by simp only [List.length_rotate, hw]; omega)]
          have h1' : (j - ((k + 1 : ℕ) : ZMod n)).val - (w.rotate (k + 1)).length = 1 := by
            simp only [List.length_rotate, hw, hv_next, hd1]; omega
          have h2' : (j - (k : ZMod n)).val - (w.rotate k).length = 2 := by
            change d - (w.rotate k).length = 2
            simp only [List.length_rotate, hw, hd1]; omega
          simp only [h1', h2']; rfl

lemma ringWithZero_steps {n : ℕ} [NeZero n] (hn : 4 ≤ n) (w : List Bool) (hw : w.length = n - 3)
    (k m : ℕ) :
    Relation.ReflTransGen Flip (ringWithZero n w k) (ringWithZero n w (k + m)) := by
  induction m with
  | zero => exact .refl
  | succ m ih => exact ih.trans (ringWithZero_step hn w hw (k + m))

lemma wrap_rotate3 {n : ℕ} [NeZero n] (hn : 4 ≤ n) (w : List Bool) (hw : w.length = n - 3) :
    Relation.ReflTransGen Flip
      (fromList n (w ++ [false, false, false]))
      (fromList n (w.rotate 3 ++ [false, false, false])) := by
  have h := ringWithZero_steps hn w hw 0 n
  have h0 : ringWithZero n w 0 = fromList n (w ++ [false, false, false]) := by
    funext j; simp [ringWithZero]
  have hn' : ringWithZero n w (0 + n) = fromList n (w.rotate 3 ++ [false, false, false]) := by
    funext j
    simp only [ringWithZero, Nat.zero_add, ZMod.natCast_self, sub_zero]
    have hrot : w.rotate n = w.rotate 3 := by
      have : n = w.length + 3 := by omega
      rw [this, ← List.rotate_mod, Nat.add_mod_left, List.rotate_mod]
    rw [hrot]
  rw [h0, hn'] at h
  exact h

lemma wrap_rotate3_iter {n : ℕ} [NeZero n] (hn : 4 ≤ n) (w : List Bool) (hw : w.length = n - 3)
    (m : ℕ) :
    Relation.ReflTransGen Flip
      (fromList n (w ++ [false, false, false]))
      (fromList n (w.rotate (3 * m) ++ [false, false, false])) := by
  induction m with
  | zero => simp; exact .refl
  | succ m ih =>
    have hstep := wrap_rotate3 hn (w.rotate (3 * m)) (by simp [hw])
    rw [List.rotate_rotate, show 3 * m + 3 = 3 * (m + 1) by omega] at hstep
    exact ih.trans hstep

lemma fromList_flip_triple {n : ℕ} [NeZero n] (x y : List Bool) (b : Bool)
    (hlen : (x ++ [b, b, b] ++ y).length = n) :
    Relation.ReflTransGen Flip
      (fromList n (x ++ [b, b, b] ++ y))
      (fromList n (x ++ [!b, !b, !b] ++ y)) := by
  have hn : 3 ≤ n := by simp at hlen; omega
  have hstep := flip_at hn (fromList n (x ++ [b, b, b] ++ y)) (x.length : ZMod n) ?_ ?_
  · convert Relation.ReflTransGen.single hstep using 1
    funext j
    have hj_lt : j.val < n := ZMod.val_lt j
    have hlen2 : (x ++ [!b, !b, !b] ++ y).length = n := by simp at hlen ⊢; omega
    simp only [fromList, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some]
    have hne_check : ∀ (j : ZMod n), j.val < x.length ∨ x.length + 3 ≤ j.val →
        ¬ (j = (x.length : ZMod n) ∨ j = (x.length : ZMod n) + 1 ∨
          j = (x.length : ZMod n) + 2) := by
      intro j hj
      have hj_lt : j.val < n := ZMod.val_lt j
      have h1' : (x.length : ZMod n) + 1 = ((x.length + 1 : ℕ) : ZMod n) := by simp
      have h2' : (x.length : ZMod n) + 2 = ((x.length + 2 : ℕ) : ZMod n) := by simp
      rw [h1', h2']
      rintro (e | e | e)
      · have hjeq : j.val = x.length := zmod_natCast_inj_lt hj_lt
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)
          (by rw [ZMod.natCast_zmod_val]; exact e)
        rcases hj with hj | hj <;> omega
      · have hjeq : j.val = x.length + 1 := zmod_natCast_inj_lt hj_lt
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)
          (by rw [ZMod.natCast_zmod_val]; exact e)
        rcases hj with hj | hj <;> omega
      · have hjeq : j.val = x.length + 2 := zmod_natCast_inj_lt hj_lt
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)
          (by rw [ZMod.natCast_zmod_val]; exact e)
        rcases hj with hj | hj <;> omega
    by_cases h1 : j.val < x.length
    · rw [if_neg (hne_check j (Or.inl h1)),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
    · by_cases h2 : j.val < x.length + 3
      · have hcases : j.val = x.length ∨ j.val = x.length + 1 ∨ j.val = x.length + 2 := by omega
        have hpos : j = (x.length : ZMod n) ∨ j = (x.length : ZMod n) + 1 ∨
            j = (x.length : ZMod n) + 2 := by
          rcases hcases with hc | hc | hc
          · left; rw [← ZMod.natCast_zmod_val j, hc]
          · right; left; rw [← ZMod.natCast_zmod_val j, hc, Nat.cast_add, Nat.cast_one]
          · right; right; rw [← ZMod.natCast_zmod_val j, hc, Nat.cast_add]; rfl
        rw [if_pos hpos,
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rcases hcases with hc | hc | hc <;> simp [hc]
      · rw [if_neg (hne_check j (Or.inr (by omega))),
          List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil]
  · simp only [fromList, List.getD_eq_getElem?_getD]
    have hv0 : (x.length : ZMod n).val = x.length :=
      ZMod.val_natCast_of_lt (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)
    have hv1 : ((x.length : ZMod n) + 1).val = x.length + 1 := by
      rw [show (x.length : ZMod n) + 1 = ((x.length + 1 : ℕ) : ZMod n) by simp,
        ZMod.val_natCast_of_lt (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)]
    rw [hv0, hv1,
      List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega),
      List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega),
      Option.getD_some, Option.getD_some,
      List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_append_right (by omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_append_right (by omega)]
    simp
  · simp only [fromList, List.getD_eq_getElem?_getD]
    have hv1 : ((x.length : ZMod n) + 1).val = x.length + 1 := by
      rw [show (x.length : ZMod n) + 1 = ((x.length + 1 : ℕ) : ZMod n) by simp,
        ZMod.val_natCast_of_lt (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)]
    have hv2 : ((x.length : ZMod n) + 2).val = x.length + 2 := by
      rw [show (x.length : ZMod n) + 2 = ((x.length + 2 : ℕ) : ZMod n) by simp,
        ZMod.val_natCast_of_lt (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)]
    rw [hv1, hv2,
      List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega),
      List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega),
      Option.getD_some, Option.getD_some,
      List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_append_right (by omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_append_right (by omega)]
    simp

lemma fromList_slide_bit {n : ℕ} [NeZero n] (x y : List Bool) (c : Bool)
    (hlen : (x ++ [false, false, false, c] ++ y).length = n) :
    Relation.ReflTransGen Flip
      (fromList n (x ++ [false, false, false, c] ++ y))
      (fromList n (x ++ [c, false, false, false] ++ y)) := by
  cases c with
  | false => exact .refl
  | true =>
    have h1 : x ++ [false, false, false, true] ++ y =
        x ++ [false, false, false] ++ (true :: y) := by simp [List.append_assoc]
    have h2 : x ++ [true, true, true] ++ (true :: y) =
        (x ++ [true]) ++ [true, true, true] ++ y := by simp [List.append_assoc]
    have h3 : (x ++ [true]) ++ [false, false, false] ++ y =
        x ++ [true, false, false, false] ++ y := by simp [List.append_assoc]
    rw [h1]
    have s1 := fromList_flip_triple (n := n) x (true :: y) false (by rw [← h1]; exact hlen)
    simp only [Bool.not_false] at s1
    rw [h2] at s1
    have s2 := fromList_flip_triple (n := n) (x ++ [true]) y true (by
      simp at hlen ⊢; omega)
    simp only [Bool.not_true] at s2
    rw [h3] at s2
    exact s1.trans s2

lemma fromList_slide_list {n : ℕ} [NeZero n] (x z y : List Bool)
    (hlen : (x ++ [false, false, false] ++ z ++ y).length = n) :
    Relation.ReflTransGen Flip
      (fromList n (x ++ [false, false, false] ++ z ++ y))
      (fromList n (x ++ z ++ [false, false, false] ++ y)) := by
  induction z generalizing x with
  | nil => simp; exact .refl
  | cons c z ih =>
    have h1 : x ++ [false, false, false] ++ (c :: z) ++ y =
        x ++ [false, false, false, c] ++ (z ++ y) := by simp [List.append_assoc]
    have h2 : x ++ [c, false, false, false] ++ (z ++ y) =
        (x ++ [c]) ++ [false, false, false] ++ z ++ y := by simp [List.append_assoc]
    have h3 : (x ++ [c]) ++ z ++ [false, false, false] ++ y =
        x ++ (c :: z) ++ [false, false, false] ++ y := by simp [List.append_assoc]
    rw [h1]
    have s1 := fromList_slide_bit (n := n) x (z ++ y) c (by rw [← h1]; exact hlen)
    rw [h2] at s1
    have s2 := ih (x ++ [c]) (by simp at hlen ⊢; omega)
    rw [h3] at s2
    exact s1.trans s2

lemma fromList_slide_zeros {n : ℕ} [NeZero n] (x z y : List Bool) (t : ℕ)
    (hlen : (x ++ List.replicate (3 * t) false ++ z ++ y).length = n) :
    Relation.ReflTransGen Flip
      (fromList n (x ++ List.replicate (3 * t) false ++ z ++ y))
      (fromList n (x ++ z ++ List.replicate (3 * t) false ++ y)) := by
  induction t generalizing y with
  | zero => simp; exact .refl
  | succ t ih =>
    have hrep : List.replicate (3 * (t + 1)) false =
        List.replicate (3 * t) false ++ [false, false, false] := by
      rw [Nat.mul_succ, List.replicate_add]; rfl
    rw [hrep]
    have h1 : x ++ (List.replicate (3 * t) false ++ [false, false, false]) ++ z ++ y =
        (x ++ List.replicate (3 * t) false) ++ [false, false, false] ++ z ++ y := by
      simp [List.append_assoc]
    have h2 : (x ++ List.replicate (3 * t) false) ++ z ++ [false, false, false] ++ y =
        x ++ List.replicate (3 * t) false ++ z ++ ([false, false, false] ++ y) := by
      simp [List.append_assoc]
    have h3 : x ++ z ++ List.replicate (3 * t) false ++ ([false, false, false] ++ y) =
        x ++ z ++ (List.replicate (3 * t) false ++ [false, false, false]) ++ y := by
      simp [List.append_assoc]
    rw [h1]
    have s1 := fromList_slide_list (n := n) (x ++ List.replicate (3 * t) false) z y (by
      rw [← h1, ← hrep]; exact hlen)
    rw [h2] at s1
    have s2 := ih ([false, false, false] ++ y) (by simp at hlen ⊢; omega)
    rw [h3] at s2
    exact s1.trans s2

def pad (n : ℕ) (u : List Bool) : List Bool :=
  u ++ List.replicate (n - u.length) false

lemma pad_length {n : ℕ} {u : List Bool} (h : u.length ≤ n) : (pad n u).length = n := by
  simp [pad]; omega

lemma pad_del_triple {n : ℕ} [NeZero n] (x y : List Bool) (b : Bool)
    (hlen : (x ++ [b, b, b] ++ y).length < n)
    (hmod : (x ++ [b, b, b] ++ y).length ≡ n [MOD 3]) :
    Relation.ReflTransGen Flip
      (fromList n (pad n (x ++ [b, b, b] ++ y)))
      (fromList n (pad n (x ++ y))) := by
  set z := List.replicate (n - (x ++ [b, b, b] ++ y).length) false
  have hlen_p : (x ++ [b, b, b] ++ (y ++ z)).length = n := by
    simp only [z, List.length_replicate, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega
  have hpad1 : pad n (x ++ [b, b, b] ++ y) = x ++ [b, b, b] ++ (y ++ z) := by
    simp [pad, z, List.append_assoc]
  have hpad2 : pad n (x ++ y) = x ++ y ++ [false, false, false] ++ z := by
    simp only [pad, z]
    have hdiff : n - (x ++ y).length = 3 + (n - (x ++ [b, b, b] ++ y).length) := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
    rw [hdiff, List.replicate_add]
    simp [List.append_assoc]
  rw [hpad1, hpad2]
  have hstep1 : Relation.ReflTransGen Flip
      (fromList n (x ++ [b, b, b] ++ (y ++ z)))
      (fromList n (x ++ [false, false, false] ++ y ++ z)) := by
    cases b with
    | false =>
      simp only [List.append_assoc]; exact .refl
    | true =>
      have s := fromList_flip_triple (n := n) x (y ++ z) true hlen_p
      simpa [List.append_assoc] using s
  have hz_len : z.length = n - (x.length + 3 + y.length) := by
    simp only [z, List.length_replicate, List.length_append, List.length_cons, List.length_nil]
  have hstep2 := fromList_slide_list (n := n) x y z
    (by simp only [hz_len, List.length_append, List.length_cons, List.length_nil] at hlen hlen_p ⊢; omega)
  exact hstep1.trans hstep2

lemma pad_linReduce_prefix {n : ℕ} [NeZero n] (u : List Bool) :
    ∀ p : List Bool, (p ++ u).length < n → (p ++ u).length ≡ n [MOD 3] →
    Relation.ReflTransGen Flip
      (fromList n (pad n (p ++ u)))
      (fromList n (pad n (p ++ linReduce u))) := by
  induction u with
  | nil => intro p _ _; exact .refl
  | cons b u ih =>
    intro p hlt hmod
    have h1 : p ++ b :: u = (p ++ [b]) ++ u := by simp
    have s1 := ih (p ++ [b]) (by rw [← h1]; exact hlt) (by rw [← h1]; exact hmod)
    rw [← h1] at s1
    have h2 : (p ++ [b]) ++ linReduce u = p ++ b :: linReduce u := by simp
    rw [h2] at s1
    change Relation.ReflTransGen Flip
      (fromList n (pad n (p ++ b :: u)))
      (fromList n (pad n (p ++ pushBit b (linReduce u))))
    cases hl : linReduce u with
    | nil =>
      rw [hl] at s1; exact s1
    | cons b₁ rest1 =>
      cases rest1 with
      | nil =>
        rw [hl] at s1; exact s1
      | cons b₂ rest2 =>
        simp only [pushBit]
        split
        · rename_i heq
          rcases heq with ⟨rfl, rfl⟩
          rw [hl] at s1
          have h3 : p ++ b :: b :: b :: rest2 = p ++ [b, b, b] ++ rest2 := by simp
          rw [h3] at s1
          have hlt' : (p ++ [b, b, b] ++ rest2).length < n := by
            have hle := linReduce_length_le u
            rw [hl] at hle
            simp at hle hlt ⊢; omega
          have hmod' : (p ++ [b, b, b] ++ rest2).length ≡ n [MOD 3] := by
            have hm := linReduce_length_mod3 u
            rw [hl] at hm
            have hsame : (p ++ [b, b, b] ++ rest2).length ≡ (p ++ b :: u).length [MOD 3] := by
              simp only [List.length_append, List.length_cons, List.length_nil] at hm ⊢
              rw [Nat.ModEq] at hm ⊢; omega
            exact hsame.trans hmod
          exact s1.trans (pad_del_triple p rest2 b hlt' hmod')
        · rw [hl] at s1; exact s1

lemma pad_linReduce {n : ℕ} [NeZero n] (u : List Bool) (hlt : u.length < n)
    (hmod : u.length ≡ n [MOD 3]) :
    Relation.ReflTransGen Flip (fromList n (pad n u)) (fromList n (pad n (linReduce u))) :=
  pad_linReduce_prefix u [] (by simpa using hlt) (by simpa using hmod)

lemma pad_rotate3 {n : ℕ} [NeZero n] (u : List Bool) (hlt : u.length < n)
    (hmod : u.length ≡ n [MOD 3]) :
    Relation.ReflTransGen Flip (fromList n (pad n u)) (fromList n (pad n (u.rotate 3))) := by
  have hdiff3 : 3 ∣ (n - u.length) := by
    rw [Nat.ModEq] at hmod; omega
  obtain ⟨t, ht⟩ := hdiff3
  have ht_pos : 1 ≤ t := by omega
  have hn3 : 3 ≤ n := by omega
  by_cases hu0 : u.length < 2
  · have hrot : u.rotate 3 = u := by
      match u with
      | [] => rfl
      | [_] => simp
      | _ :: _ :: _ => simp at hu0
    rw [hrot]
  · by_cases hu2 : u.length = 2
    · -- u = [a, b], n = 3 * t + 2 >= 5
      match u with
      | [a, b] =>
        have hn4 : 4 ≤ n := by simp at hu2; omega
        set w := [a, b] ++ List.replicate (3 * (t - 1)) false
        have hw_len : w.length = n - 3 := by simp [w]; omega
        have hpad1 : pad n [a, b] = w ++ [false, false, false] := by
          simp only [pad, w]
          have h1 : n - [a, b].length = 3 * (t - 1) + 3 := by simp at ht ⊢; omega
          rw [h1, List.replicate_add]; simp
        have s1 := wrap_rotate3_iter hn4 w hw_len t
        have hrot_t : w.rotate (3 * t) = [b] ++ List.replicate (3 * (t - 1)) false ++ [a] := by
          have h3t : 3 * t = w.length + 1 := by simp [w]; omega
          rw [h3t, ← List.rotate_mod, Nat.add_mod_left, List.rotate_mod]
          simp [w, List.rotate_cons_succ]
        rw [← hpad1, hrot_t] at s1
        have hslide := fromList_slide_zeros (n := n) [b] [a] [false, false, false] (t - 1)
          (by simp; omega)
        have hpad2 : [b] ++ [a] ++ List.replicate (3 * (t - 1)) false ++ [false, false, false] =
            pad n ([a, b].rotate 3) := by
          have hrot3 : ([a, b] : List Bool).rotate 3 = [b, a] := by
            simp [List.rotate_cons_succ]
          rw [hrot3]
          simp only [pad]
          have h1 : n - [b, a].length = 3 * (t - 1) + 3 := by simp at ht ⊢; omega
          rw [h1, List.replicate_add]; simp [List.append_assoc]
        rw [hpad2] at hslide
        exact s1.trans hslide
      | [] => simp at hu2
      | [_] => simp at hu2
      | _ :: _ :: _ :: _ => simp at hu2
    · -- u.length >= 3, n >= 6
      have hu3 : 3 ≤ u.length := by omega
      have hn4 : 4 ≤ n := by omega
      set p := u.take 3
      set q := u.drop 3
      have hp_len : p.length = 3 := by simp [p]; omega
      have hsplit : u = p ++ q := (List.take_append_drop 3 u).symm
      have hrot3 : u.rotate 3 = q ++ p := List.rotate_eq_drop_append_take hu3
      set w := u ++ List.replicate (3 * (t - 1)) false
      have hw_len : w.length = n - 3 := by simp [w]; omega
      have hpad1 : pad n u = w ++ [false, false, false] := by
        simp only [pad, w]
        have h1 : n - u.length = 3 * (t - 1) + 3 := by omega
        rw [h1, List.replicate_add]; simp [List.append_assoc]
      have s1 := wrap_rotate3 hn4 w hw_len
      have hw_rot : w.rotate 3 = q ++ List.replicate (3 * (t - 1)) false ++ p := by
        have hw_split : w = p ++ (q ++ List.replicate (3 * (t - 1)) false) := by
          simp [w, hsplit, List.append_assoc]
        rw [hw_split, ← hp_len, List.rotate_append_length_eq]
      rw [← hpad1, hw_rot] at s1
      have hslide := fromList_slide_zeros (n := n) q p [false, false, false] (t - 1)
        (by simp [p, q]; omega)
      have hpad2 : q ++ p ++ List.replicate (3 * (t - 1)) false ++ [false, false, false] =
          pad n (u.rotate 3) := by
        rw [hrot3]
        simp only [pad]
        have h1 : n - (q ++ p).length = 3 * (t - 1) + 3 := by
          simp only [List.length_append, List.length_drop, List.length_take, p, q]; omega
        rw [h1, List.replicate_add]; simp [List.append_assoc]
      rw [hpad2] at hslide
      exact s1.trans hslide

lemma pad_rot3Eq {n : ℕ} [NeZero n] {u v : List Bool} (h : Rot3Eq u v)
    (hlt : u.length < n) (hmod : u.length ≡ n [MOD 3]) :
    Relation.ReflTransGen Flip (fromList n (pad n u)) (fromList n (pad n v)) := by
  obtain ⟨k, rfl⟩ := rot3Eq_symm h
  clear h
  induction k with
  | zero =>
    simp only [Nat.mul_zero, List.rotate_zero]
    exact .refl
  | succ k ih =>
    have hrot : u.rotate (3 * (k + 1)) = (u.rotate (3 * k)).rotate 3 := by
      rw [List.rotate_rotate, Nat.mul_succ]
    rw [hrot]
    exact ih.trans (pad_rotate3 (u.rotate (3 * k)) (by simpa using hlt) (by simpa using hmod))

lemma pad_cycReduceAux {n : ℕ} [NeZero n] : ∀ (k : ℕ) (u : List Bool),
    u.length < n → u.length ≡ n [MOD 3] →
    Relation.ReflTransGen Flip (fromList n (pad n u)) (fromList n (pad n (cycReduceAux k u))) := by
  intro k
  induction k with
  | zero =>
    intro u hlt hmod
    exact pad_linReduce u hlt hmod
  | succ k ih =>
    intro u hlt hmod
    simp only [cycReduceAux]
    set s1 := linReduce u
    have hs1_lt : s1.length < n := lt_of_le_of_lt (linReduce_length_le u) hlt
    have hs1_mod : s1.length ≡ n [MOD 3] := (linReduce_length_mod3 u).trans hmod
    have p1 := pad_linReduce u hlt hmod
    by_cases hlt3 : s1.length < 3
    · rw [if_pos hlt3]; exact p1
    · rw [if_neg hlt3]
      set s2 := linReduce (s1.rotate 3)
      have hs2_lt : s2.length < n := lt_of_le_of_lt (by simpa using linReduce_length_le (s1.rotate 3)) hs1_lt
      have hs2_mod : s2.length ≡ n [MOD 3] :=
        (by simpa using linReduce_length_mod3 (s1.rotate 3) : s2.length ≡ s1.length [MOD 3]).trans hs1_mod
      have p2 : Relation.ReflTransGen Flip (fromList n (pad n s1)) (fromList n (pad n s2)) :=
        (pad_rotate3 s1 hs1_lt hs1_mod).trans (pad_linReduce (s1.rotate 3)
          (by simpa using hs1_lt) (by simpa using hs1_mod))
      by_cases h2lt : s2.length < s1.length
      · rw [if_pos h2lt]
        exact (p1.trans p2).trans (ih s2 hs2_lt hs2_mod)
      · rw [if_neg h2lt]
        set s3 := linReduce (s2.rotate 3)
        have hs3_lt : s3.length < n := lt_of_le_of_lt (by simpa using linReduce_length_le (s2.rotate 3)) hs2_lt
        have hs3_mod : s3.length ≡ n [MOD 3] :=
          (by simpa using linReduce_length_mod3 (s2.rotate 3) : s3.length ≡ s2.length [MOD 3]).trans hs2_mod
        have p3 : Relation.ReflTransGen Flip (fromList n (pad n s2)) (fromList n (pad n s3)) :=
          (pad_rotate3 s2 hs2_lt hs2_mod).trans (pad_linReduce (s2.rotate 3)
            (by simpa using hs2_lt) (by simpa using hs2_mod))
        by_cases h3lt : s3.length < s2.length
        · rw [if_pos h3lt]
          exact ((p1.trans p2).trans p3).trans (ih s3 hs3_lt hs3_mod)
        · rw [if_neg h3lt]
          exact p1

lemma pad_cycReduce {n : ℕ} [NeZero n] (u : List Bool) (hlt : u.length < n)
    (hmod : u.length ≡ n [MOD 3]) :
    Relation.ReflTransGen Flip (fromList n (pad n u)) (fromList n (pad n (cycReduce u))) :=
  pad_cycReduceAux u.length u hlt hmod

lemma nonfrozen_to_some_pad {n : ℕ} [NeZero n] {A : Circle n} (hA : ¬ IsFrozen A) :
    ∃ u : List Bool, u.length = n - 3 ∧
      Relation.ReflTransGen Flip A (fromList n (pad n u)) := by
  obtain ⟨hn, i, h1, h2⟩ := (not_frozen_iff A).mp hA
  -- First ensure A' has false at i, i+1, i+2
  have hzero : ∃ A' : Circle n, Relation.ReflTransGen Flip A A' ∧
      A' i = false ∧ A' (i + 1) = false ∧ A' (i + 2) = false := by
    cases hb : A i with
    | false => exact ⟨A, .refl, hb, h1.symm.trans hb, h2.symm.trans (h1.symm.trans hb)⟩
    | true =>
      set A' : Circle n := fun j => if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j
      refine ⟨A', Relation.ReflTransGen.single (flip_at hn A i h1 h2), ?_, ?_, ?_⟩
      · simp [A', hb]
      · simp [A', ← h1, hb]
      · simp [A', ← h2, ← h1, hb]
  obtain ⟨A', hAA', hz0, hz1, hz2⟩ := hzero
  by_cases hn3 : n = 3
  · subst hn3
    refine ⟨[], rfl, hAA'.trans ?_⟩
    have hEq : A' = fromList 3 (pad 3 []) := by
      funext j
      have hj : j = i ∨ j = i + 1 ∨ j = i + 2 := by
        have hv : (j - i).val < 3 := ZMod.val_lt (j - i)
        have hval : ((j - i).val : ZMod 3) = j - i := ZMod.natCast_zmod_val (j - i)
        interval_cases h : (j - i).val
        · left; rw [Nat.cast_zero] at hval; linear_combination -hval
        · right; left; rw [Nat.cast_one] at hval; linear_combination -hval
        · right; right; rw [show ((2 : ℕ) : ZMod 3) = 2 from rfl] at hval; linear_combination -hval
      have hpad3 : fromList 3 (pad 3 []) j = false := by
        simp only [fromList, pad, List.length_nil, Nat.sub_zero, List.nil_append,
          List.getD_eq_getElem?_getD]
        have hjlt : j.val < 3 := ZMod.val_lt j
        rw [List.getElem?_eq_getElem (by simpa using hjlt), Option.getD_some, List.getElem_replicate]
      rw [hpad3]
      rcases hj with rfl | rfl | rfl
      · exact hz0
      · exact hz1
      · exact hz2
    rw [hEq]
  · have hn4 : 4 ≤ n := by omega
    set k0 := (i + 3).val
    have hk0_lt : k0 < n := ZMod.val_lt _
    set v : List Bool := (List.range (n - 3)).map fun (t : ℕ) => A' (i + 3 + (t : ZMod n))
    have hv_len : v.length = n - 3 := by simp [v]
    set w := v.rotate ((n - 3) * k0 - k0)
    have hw_len : w.length = n - 3 := by simp [w, hv_len]
    have hw_rot : w.rotate k0 = v := by
      simp only [w, List.rotate_rotate]
      have hsum : (n - 3) * k0 - k0 + k0 = (n - 3) * k0 := by
        have : k0 ≤ (n - 3) * k0 := Nat.le_mul_of_pos_left k0 (by omega)
        omega
      rw [hsum, ← List.rotate_mod, hv_len, Nat.mul_mod_right, List.rotate_zero]
    have hA'_eq : A' = ringWithZero n w k0 := by
      funext j
      simp only [ringWithZero, fromList, List.getD_eq_getElem?_getD, hw_rot]
      have hd_lt : (j - (k0 : ZMod n)).val < (v ++ [false, false, false]).length := by
        have := ZMod.val_lt (j - (k0 : ZMod n)); simp [hv_len]; omega
      rw [List.getElem?_eq_getElem hd_lt, Option.getD_some]
      set d := (j - (k0 : ZMod n)).val
      have hd_n : d < n := ZMod.val_lt _
      have hk0_eq : (k0 : ZMod n) = i + 3 := ZMod.natCast_zmod_val (i + 3)
      by_cases hlt : d < n - 3
      · rw [List.getElem_append_left (by omega)]
        have hv_get : v[d]'(by omega) = A' (i + 3 + (d : ZMod n)) := by
          have h1 := List.getElem_map (f := fun t : ℕ => A' (i + 3 + (t : ZMod n)))
            (l := List.range (n - 3)) (i := d) (h := by simpa using hlt)
          rw [List.getElem_range] at h1
          dsimp only [v]
          exact h1
        change A' j = v[d]'(by omega)
        rw [hv_get]
        congr 1
        have hval : (d : ZMod n) = j - (i + 3) := by
          rw [← hk0_eq]; exact ZMod.natCast_zmod_val _
        linear_combination -hval
      · rw [List.getElem_append_right (by omega)]
        have hd_cases : d = n - 3 ∨ d = n - 2 ∨ d = n - 1 := by omega
        have hj_eq : j = (i + 3) + (d : ZMod n) := by
          have : (d : ZMod n) = j - (i + 3) := by
            rw [← hk0_eq]; exact ZMod.natCast_zmod_val _
          linear_combination -this
        rcases hd_cases with hd3 | hd2 | hd1
        · have hj_i : j = i := by
            rw [hj_eq, hd3]
            have h3' : ((n - 3 : ℕ) : ZMod n) + 3 = 0 := by
              simpa using zmod_sub_natCast_add 3 (by omega : 3 ≤ n)
            linear_combination h3'
          have hAj : A' j = false := by rw [hj_i, hz0]
          have hidx : (j - (k0 : ZMod n)).val - v.length = 0 := by change d - v.length = 0; omega
          rw [hAj]; simp only [hidx]; rfl
        · have hj_i : j = i + 1 := by
            rw [hj_eq, hd2]
            have h2' : ((n - 2 : ℕ) : ZMod n) + 2 = 0 := by
              simpa using zmod_sub_natCast_add 2 (by omega : 2 ≤ n)
            linear_combination h2'
          have hAj : A' j = false := by rw [hj_i, hz1]
          have hidx : (j - (k0 : ZMod n)).val - v.length = 1 := by change d - v.length = 1; omega
          rw [hAj]; simp only [hidx]; rfl
        · have hj_i : j = i + 2 := by
            rw [hj_eq, hd1]
            have h1' : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
              simpa using zmod_sub_natCast_add 1 (by omega : 1 ≤ n)
            linear_combination h1'
          have hAj : A' j = false := by rw [hj_i, hz2]
          have hidx : (j - (k0 : ZMod n)).val - v.length = 2 := by change d - v.length = 2; omega
          rw [hAj]; simp only [hidx]; rfl
    have hsteps := ringWithZero_steps hn4 w hw_len k0 (n - k0)
    have hsum : k0 + (n - k0) = n := by omega
    rw [hsum] at hsteps
    have hfinal : ringWithZero n w n = fromList n (pad n (w.rotate n)) := by
      funext j
      simp only [ringWithZero, ZMod.natCast_self, sub_zero, pad]
      have hdiff : n - (w.rotate n).length = 3 := by simp [hw_len]; omega
      rw [hdiff]; rfl
    rw [← hA'_eq, hfinal] at hsteps
    exact ⟨w.rotate n, by simp [hw_len], hAA'.trans hsteps⟩

lemma nonfrozen_equiv_pad_cycReduce {n : ℕ} [NeZero n] {A : Circle n} (hA : ¬ IsFrozen A) :
    Relation.ReflTransGen Flip A (fromList n (pad n (cycReduce (toList A)))) := by
  obtain ⟨u, hu_len, hAu⟩ := nonfrozen_to_some_pad hA
  have hn3 : 3 ≤ n := ((not_frozen_iff A).mp hA).1
  have hu_lt : u.length < n := by omega
  have hu_mod : u.length ≡ n [MOD 3] := by rw [hu_len, Nat.ModEq]; omega
  have h1 : Relation.ReflTransGen Flip A (fromList n (pad n (cycReduce u))) :=
    hAu.trans (pad_cycReduce u hu_lt hu_mod)
  have hrot : Rot3Eq (cycReduce (toList A)) (cycReduce (toList (fromList n (pad n (cycReduce u))))) :=
    rel_implies_rot3Eq h1
  have hcu_lt : (cycReduce u).length < n := lt_of_le_of_lt (cycReduce_length_le u) hu_lt
  have hcu_mod : (cycReduce u).length ≡ n [MOD 3] := (cycReduce_length_mod3 u).trans hu_mod
  have hpad_len : (pad n (cycReduce u)).length = n := pad_length (by omega)
  have hpad_cr : cycReduce (toList (fromList n (pad n (cycReduce u)))) = cycReduce u := by
    rw [toList_fromList _ hpad_len]
    have hdiff3 : 3 ∣ (n - (cycReduce u).length) := by rw [Nat.ModEq] at hcu_mod; omega
    obtain ⟨t, ht⟩ := hdiff3
    have hlin : linReduce (pad n (cycReduce u)) = cycReduce u := by
      simp only [pad, ht]
      rw [← linReduce_append_linReduce, linReduce_replicate_three, List.append_nil,
        linReduce_of_linearReduced (linearReduced_of_isCycReduced (cycReduce_isCycReduced u))]
    have haux : ∀ k, 1 ≤ k → cycReduceAux k (pad n (cycReduce u)) = cycReduce u := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        simp only [cycReduceAux, hlin]
        set c := cycReduce u
        have hc : IsCycReduced c := cycReduce_isCycReduced u
        by_cases hlt3 : c.length < 3
        · rw [if_pos hlt3]
        · rw [if_neg hlt3]
          have hc2 : linReduce (c.rotate 3) = c.rotate 3 :=
            linReduce_of_linearReduced (linearReduced_of_isCycReduced (isCycReduced_rotate hc 3))
          rw [hc2]
          simp only [List.length_rotate, lt_self_iff_false, ↓reduceIte]
          have hc3 : linReduce ((c.rotate 3).rotate 3) = (c.rotate 3).rotate 3 :=
            linReduce_of_linearReduced (linearReduced_of_isCycReduced
              (isCycReduced_rotate (isCycReduced_rotate hc 3) 3))
          rw [hc3]
          simp only [List.length_rotate, lt_self_iff_false, ↓reduceIte]
    exact haux (pad n (cycReduce u)).length (by rw [hpad_len]; omega)
  rw [hpad_cr] at hrot
  exact h1.trans (pad_rot3Eq (rot3Eq_symm hrot) hcu_lt hcu_mod)

lemma cycReduce_pad_of_isCycReduced {n : ℕ} [NeZero n] {u : List Bool}
    (hu : IsCycReduced u) (hlt : u.length < n) (hmod : u.length ≡ n [MOD 3]) :
    cycReduce (pad n u) = u := by
  have hdiff3 : 3 ∣ (n - u.length) := by rw [Nat.ModEq] at hmod; omega
  obtain ⟨t, ht⟩ := hdiff3
  have hlin : linReduce (pad n u) = u := by
    simp only [pad, ht]
    rw [← linReduce_append_linReduce, linReduce_replicate_three, List.append_nil,
      linReduce_of_linearReduced (linearReduced_of_isCycReduced hu)]
  have hlen : (pad n u).length = n := pad_length (by omega)
  have hn1 : 1 ≤ n := by omega
  cases hpad_n : (pad n u).length with
  | zero => omega
  | succ k =>
    simp only [cycReduce, hpad_n, cycReduceAux, hlin]
    by_cases hlt3 : u.length < 3
    · rw [if_pos hlt3]
    · rw [if_neg hlt3]
      have h2 : linReduce (u.rotate 3) = u.rotate 3 :=
        linReduce_of_linearReduced (linearReduced_of_isCycReduced (isCycReduced_rotate hu 3))
      rw [h2]
      simp only [List.length_rotate, lt_self_iff_false, ↓reduceIte]
      have h3 : linReduce ((u.rotate 3).rotate 3) = (u.rotate 3).rotate 3 :=
        linReduce_of_linearReduced (linearReduced_of_isCycReduced
          (isCycReduced_rotate (isCycReduced_rotate hu 3) 3))
      rw [h3]
      simp only [List.length_rotate, lt_self_iff_false, ↓reduceIte]

lemma not_frozen_fromList_pad {n : ℕ} [NeZero n] {u : List Bool}
    (hlt : u.length < n) (hmod : u.length ≡ n [MOD 3]) :
    ¬ IsFrozen (fromList n (pad n u)) := by
  have hdiff3 : 3 ∣ (n - u.length) := by rw [Nat.ModEq] at hmod; omega
  have h3 : u.length + 3 ≤ n := by
    obtain ⟨t, ht⟩ := hdiff3
    have : 1 ≤ t := by omega
    omega
  rw [not_frozen_iff]
  refine ⟨by omega, ((n - 3 : ℕ) : ZMod n), ?_, ?_⟩
  · simp only [fromList, List.getD_eq_getElem?_getD, pad]
    have hv0 : ((n - 3 : ℕ) : ZMod n).val = n - 3 := ZMod.val_natCast_of_lt (by omega)
    have hv1 : (((n - 3 : ℕ) : ZMod n) + 1).val = n - 2 := by
      rw [← Nat.cast_one, ← Nat.cast_add, show n - 3 + 1 = n - 2 by omega,
        ZMod.val_natCast_of_lt (by omega)]
    rw [hv0, hv1,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, Option.getD_some,
      List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp
  · simp only [fromList, List.getD_eq_getElem?_getD, pad]
    have hv1 : (((n - 3 : ℕ) : ZMod n) + 1).val = n - 2 := by
      rw [← Nat.cast_one, ← Nat.cast_add, show n - 3 + 1 = n - 2 by omega,
        ZMod.val_natCast_of_lt (by omega)]
    have hv2 : (((n - 3 : ℕ) : ZMod n) + 2).val = n - 1 := by
      rw [show (((n - 3 : ℕ) : ZMod n) + 2) = ((n - 1 : ℕ) : ZMod n) by
        rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) from rfl, ← Nat.cast_add,
          show n - 3 + 2 = n - 1 by omega],
        ZMod.val_natCast_of_lt (by omega)]
    rw [hv1, hv2,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, Option.getD_some,
      List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp

end OMA.P_mo_357250_c3

open OMA.S_mo_357250_c3 OMA.P_mo_357250_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_357250_c3.main := by
  intro n inst
  refine ⟨?_, ?_⟩
  · intro A B
    constructor
    · intro hAB
      by_cases hA : IsFrozen A
      · left
        exact ⟨hA, (frozen_rel_iff hA).mp hAB⟩
      · right
        exact ⟨hA, not_frozen_of_rel hA hAB, rel_implies_rot3Eq hAB⟩
    · rintro (⟨hA, rfl⟩ | ⟨hA, hB, hrot⟩)
      · exact .refl
      · have hApad := nonfrozen_equiv_pad_cycReduce hA
        have hBpad := nonfrozen_equiv_pad_cycReduce hB
        have hltA : (cycReduce (toList A)).length < n :=
          lt_of_lt_of_eq (cycReduce_length_lt_of_not_isCycReduced (not_isCycReduced_of_not_frozen hA))
            (toList_length A)
        have hmodA : (cycReduce (toList A)).length ≡ n [MOD 3] :=
          (cycReduce_length_mod3 (toList A)).trans (by rw [toList_length A])
        have hmid := pad_rot3Eq hrot hltA hmodA
        exact (hApad.trans hmid).trans (flip_reflTransGen_symm hBpad)
  · intro u
    constructor
    · rintro ⟨A, hA, hrot⟩
      have hcrA := cycReduce_isCycReduced (toList A)
      have hltA : (cycReduce (toList A)).length < n :=
        lt_of_lt_of_eq (cycReduce_length_lt_of_not_isCycReduced (not_isCycReduced_of_not_frozen hA))
          (toList_length A)
      have hmodA : (cycReduce (toList A)).length ≡ n [MOD 3] :=
        (cycReduce_length_mod3 (toList A)).trans (by rw [toList_length A])
      have hlen_eq := rot3Eq_length hrot
      exact ⟨isCycReduced_of_rot3Eq hrot hcrA, by omega, by rw [← hlen_eq]; exact hmodA⟩
    · rintro ⟨hu, hlt, hmod⟩
      refine ⟨fromList n (pad n u), not_frozen_fromList_pad hlt hmod, ?_⟩
      rw [toList_fromList _ (pad_length (by omega)), cycReduce_pad_of_isCycReduced hu hlt hmod]
      exact rot3Eq_refl u
