import OMAStatements.S_mo_419579_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_419579_c2

namespace OMA.P_mo_419579_c2

open Finset

section Core

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

private def isIndep (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

private lemma isIndep_empty : isIndep G ∅ := by
  intro x hx; simp at hx

private lemma isIndep_erase {I : Finset V} (h : isIndep G I) (v : V) :
    isIndep G (I.erase v) := by
  intro x hx y hy
  exact h x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

private lemma isIndep_subset {I J : Finset V} (hIJ : I ⊆ J) (hJ : isIndep G J) :
    isIndep G I := by
  intro x hx y hy
  exact hJ x (hIJ hx) y (hIJ hy)

private lemma isIndep_insert {I : Finset V} {v : V} (hI : isIndep G I)
    (hv : ∀ w ∈ I, ¬ G.Adj v w) : isIndep G (insert v I) := by
  intro x hx y hy
  rw [mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact G.loopless.irrefl _
  · exact hv y hy
  · intro hadj; exact hv x hx hadj.symm
  · exact hI x hx y hy

/-- Reversed-order validity: every element except the last has a later neighbor. -/
private def GoodExceptLast : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => (∃ w ∈ b :: l, G.Adj a w) ∧ GoodExceptLast (b :: l)

private lemma valid_iff_goodExceptLast :
    ∀ {l : List V}, l.Nodup → (Valid G l ↔ GoodExceptLast G l)
  | [], _ => by simp [Valid, GoodExceptLast]
  | [a], _ => by
    simp only [Valid, GoodExceptLast, and_true, iff_true]
    exact { preconnected := fun x y => by
              have hxeq : x.val = a := by simpa using x.property
              have hyeq : y.val = a := by simpa using y.property
              have : x = y := Subtype.ext (hxeq.trans hyeq.symm)
              rw [this]
            nonempty := ⟨⟨a, by simp⟩⟩ }
  | a :: b :: l, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd'⟩ := hnd
    have ih := valid_iff_goodExceptLast hnd'
    simp only [Valid, GoodExceptLast]
    rw [← ih]
    constructor
    · rintro ⟨hconn, hvalid⟩
      refine ⟨?_, hvalid⟩
      have ha : a ∈ (↑(a :: b :: l).toFinset : Set V) := by simp
      have hb : b ∈ (↑(a :: b :: l).toFinset : Set V) := by simp
      obtain ⟨p⟩ := hconn ⟨a, ha⟩ ⟨b, hb⟩
      cases p with
      | nil =>
        exfalso
        exact ha_not (by simp)
      | @cons _ u _ hadj _ =>
        refine ⟨u.val, ?_, hadj⟩
        have hu_mem : u.val ∈ (a :: b :: l).toFinset := u.property
        rw [List.mem_toFinset, List.mem_cons] at hu_mem
        rcases hu_mem with hu_eq | hu'
        · exact False.elim (G.loopless.irrefl a (by rwa [show u = ⟨a, ha⟩ from Subtype.ext hu_eq] at hadj))
        · exact hu'
    · rintro ⟨⟨w, hw, haw⟩, hvalid⟩
      refine ⟨?_, hvalid⟩
      have hconn' : (G.induce (↑(b :: l).toFinset : Set V)).Connected := hvalid.1
      have hw_s : w ∈ (↑(b :: l).toFinset : Set V) := by simpa using hw
      have hw_big : w ∈ (↑(a :: b :: l).toFinset : Set V) := by
        simp only [SetLike.mem_coe, List.mem_toFinset, List.mem_cons]
        exact Or.inr (by simpa using hw)
      have ha_big : a ∈ (↑(a :: b :: l).toFinset : Set V) := by simp
      have hsub : ∀ x ∈ (↑(b :: l).toFinset : Set V), x ∈ (↑(a :: b :: l).toFinset : Set V) := by
        intro x hx; simp only [SetLike.mem_coe, List.mem_toFinset, List.mem_cons] at hx ⊢
        exact Or.inr hx
      have hreach_w : ∀ x : {v : V // v ∈ (↑(a :: b :: l).toFinset : Set V)},
          (G.induce (↑(a :: b :: l).toFinset : Set V)).Reachable ⟨w, hw_big⟩ x := by
        intro ⟨x, hx⟩
        have hx' : x = a ∨ x ∈ (↑(b :: l).toFinset : Set V) := by
          simpa using hx
        rcases hx' with rfl | hx_s
        · exact SimpleGraph.Adj.reachable haw.symm
        · obtain ⟨p⟩ := hconn' ⟨w, hw_s⟩ ⟨x, hx_s⟩
          let f : G.induce (↑(b :: l).toFinset : Set V) →g G.induce (↑(a :: b :: l).toFinset : Set V) :=
            { toFun := fun v => ⟨v.val, hsub v.val v.property⟩
              map_rel' := fun h => h }
          exact ⟨p.map f⟩
      exact { preconnected := fun x y => (hreach_w x).symm.trans (hreach_w y)
              nonempty := ⟨⟨a, ha_big⟩⟩ }

section Dec

variable [DecidableRel G.Adj]

/-- Vertices in `l` with no neighbor appearing strictly later in `l`. -/
private def sinks : List V → Finset V
  | [] => ∅
  | a :: l => if ∀ w ∈ l, ¬ G.Adj a w then insert a (sinks l) else sinks l

private lemma sinks_subset : ∀ l : List V, sinks G l ⊆ l.toFinset
  | [] => by simp [sinks]
  | a :: l => by
    simp only [sinks]
    split_ifs
    · intro x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · have := sinks_subset l hx
        simpa using Or.inr this
    · intro x hx
      have := sinks_subset l hx
      simpa using Or.inr this

private lemma isIndep_sinks : ∀ l : List V, isIndep G (sinks G l)
  | [] => by simp [sinks, isIndep_empty]
  | a :: l => by
    simp only [sinks]
    split_ifs with h
    · apply isIndep_insert G (isIndep_sinks l)
      intro w hw
      exact h w (by simpa using sinks_subset G l hw)
    · exact isIndep_sinks l

private lemma getLast_mem_sinks : ∀ (l : List V) (hl : l ≠ []), l.getLast hl ∈ sinks G l
  | [], hl => absurd rfl hl
  | [a], _ => by simp [sinks]
  | a :: b :: l, _ => by
    have ih := getLast_mem_sinks (b :: l) (List.cons_ne_nil b l)
    have heq : (a :: b :: l).getLast (List.cons_ne_nil _ _) =
        (b :: l).getLast (List.cons_ne_nil b l) := List.getLast_cons (List.cons_ne_nil b l)
    rw [heq, sinks]
    split_ifs
    · exact mem_insert_of_mem ih
    · exact ih

private lemma goodExceptLast_iff_sinks_erase_eq_empty :
    ∀ {l : List V}, l.Nodup → (hl : l ≠ []) →
      (GoodExceptLast G l ↔ (sinks G l).erase (l.getLast hl) = ∅)
  | [], _, hl => absurd rfl hl
  | [a], _, _ => by simp [GoodExceptLast, sinks]
  | a :: b :: l, hnd, _ => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd'⟩ := hnd
    have hne : b :: l ≠ [] := List.cons_ne_nil b l
    have heq : (a :: b :: l).getLast (List.cons_ne_nil _ _) = (b :: l).getLast hne :=
      List.getLast_cons hne
    have ha_ne_last : a ≠ (b :: l).getLast hne := by
      intro h; apply ha_not; rw [h]; exact List.getLast_mem hne
    have ih := goodExceptLast_iff_sinks_erase_eq_empty hnd' hne
    rw [GoodExceptLast, sinks, heq, ih]
    by_cases h : ∀ w ∈ b :: l, ¬ G.Adj a w
    · rw [if_pos h]
      constructor
      · rintro ⟨⟨w, hw, haw⟩, _⟩
        exact absurd haw (h w hw)
      · intro hempty
        exfalso
        have hmem : a ∈ (insert a (sinks G (b :: l))).erase ((b :: l).getLast hne) :=
          mem_erase.mpr ⟨ha_ne_last, mem_insert_self a _⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty a hmem
    · rw [if_neg h]
      push Not at h
      exact ⟨And.right, fun h' => ⟨h, h'⟩⟩

end Dec

/-- Forward condition on reversed order: no element is adjacent to any `w ∈ I` appearing at or after it. -/
private def Good (I : Finset V) : List V → Prop
  | [] => True
  | a :: l => (∀ w ∈ I, ¬ G.Adj a w) ∧ Good (I.erase a) l

private lemma good_empty : ∀ l : List V, Good G ∅ l
  | [] => trivial
  | _ :: l => ⟨by simp, by simpa using good_empty l⟩

private lemma good_append :
    ∀ (l₁ l₂ : List V) (I : Finset V),
      Good G I (l₁ ++ l₂) ↔ Good G I l₁ ∧ Good G (I \ l₁.toFinset) l₂
  | [], l₂, I => by simp [Good]
  | a :: l₁, l₂, I => by
    simp only [List.cons_append, Good]
    rw [good_append l₁ l₂ (I.erase a)]
    have heq : I.erase a \ l₁.toFinset = I \ (a :: l₁).toFinset := by
      ext x; simp [and_left_comm, not_or, and_assoc]
    rw [heq, and_assoc]

private lemma good_singleton (a : V) (I : Finset V) :
    Good G I [a] ↔ ∀ w ∈ I, ¬ G.Adj a w := by
  simp [Good]

private lemma good_insert_of_not_mem {a : V} :
    ∀ {r : List V}, a ∉ r → ∀ (I : Finset V),
      Good G (insert a I) r ↔ (∀ w ∈ r, ¬ G.Adj w a) ∧ Good G I r
  | [], _, I => by simp [Good]
  | x :: r, ha, I => by
    rw [List.mem_cons] at ha
    push Not at ha
    obtain ⟨hax, har⟩ := ha
    have he : (insert a I).erase x = insert a (I.erase x) := by
      ext z; simp only [mem_erase, mem_insert]; constructor
      · rintro ⟨hzx, rfl | hz⟩; exact Or.inl rfl; exact Or.inr ⟨hzx, hz⟩
      · rintro (rfl | ⟨hzx, hz⟩); exact ⟨hax, Or.inl rfl⟩; exact ⟨hzx, Or.inr hz⟩
    simp only [Good, he, good_insert_of_not_mem har (I.erase x),
      mem_insert, forall_eq_or_imp, List.mem_cons]
    tauto

private lemma subset_sinks_iff_good_reverse [DecidableRel G.Adj] :
    ∀ {l : List V}, l.Nodup → ∀ {I : Finset V}, I ⊆ l.toFinset →
      (I ⊆ sinks G l ↔ Good G I l.reverse)
  | [], _, I, hI => by
    have : I = ∅ := by simpa using hI
    subst this; simp [sinks, Good]
  | a :: l, hnd, I, hI => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd'⟩ := hnd
    have ha_rev : a ∉ l.reverse := by simpa using ha_not
    have hI_erase_sub : I.erase a ⊆ l.toFinset := by
      intro x hx
      have hx' := mem_erase.mp hx
      have := hI hx'.2
      simpa [hx'.1] using this
    rw [List.reverse_cons, good_append]
    have htail_true : Good G (I \ l.reverse.toFinset) [a] := by
      rw [good_singleton]
      intro w hw
      have hw' := mem_sdiff.mp hw
      have hw_in := hI hw'.1
      have hw_eq : w = a := by
        simp only [List.mem_toFinset, List.mem_cons] at hw_in
        rcases hw_in with rfl | hwl
        · rfl
        · exfalso; exact hw'.2 (by simpa using hwl)
      subst hw_eq
      exact G.loopless.irrefl _
    rw [and_iff_left htail_true]
    by_cases haI : a ∈ I
    · have hIeq : insert a (I.erase a) = I := insert_erase haI
      have hgood : Good G I l.reverse ↔ (∀ w ∈ l, ¬ G.Adj a w) ∧ Good G (I.erase a) l.reverse := by
        conv_lhs => rw [← hIeq]
        rw [good_insert_of_not_mem G ha_rev (I.erase a)]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun w hw hadj => h1 w (by simpa using hw) hadj.symm, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun w hw hadj => h1 w (by simpa using hw) hadj.symm, h2⟩
      rw [hgood, ← subset_sinks_iff_good_reverse hnd' hI_erase_sub]
      simp only [sinks]
      split_ifs with h
      · constructor
        · intro hsub
          refine ⟨h, fun x hx => ?_⟩
          have hx' := mem_erase.mp hx
          have := hsub hx'.2
          exact (mem_insert.mp this).resolve_left hx'.1
        · rintro ⟨_, hsub⟩ x hx
          by_cases hxa : x = a
          · subst hxa; exact mem_insert_self x _
          · exact mem_insert_of_mem (hsub (mem_erase.mpr ⟨hxa, hx⟩))
      · constructor
        · intro hsub
          exfalso
          have := hsub haI
          exact ha_not (by simpa using sinks_subset G l this)
        · rintro ⟨h', _⟩; exact absurd h' h
    · have hIsub : I ⊆ l.toFinset := by
        intro x hx
        have hxa : x ≠ a := fun h => haI (h ▸ hx)
        simpa [hxa] using hI hx
      rw [← subset_sinks_iff_good_reverse hnd' hIsub]
      simp only [sinks]
      split_ifs
      · constructor
        · intro hsub x hx
          have hxa : x ≠ a := fun h => haI (h ▸ hx)
          exact (mem_insert.mp (hsub hx)).resolve_left hxa
        · intro hsub x hx
          exact mem_insert_of_mem (hsub hx)
      · rfl

section Weights

variable [Fintype V] [DecidableRel G.Adj]

private lemma subset_closedN (I : Finset V) : I ⊆ closedN G I := by
  intro x hx
  simp [closedN, hx]

private lemma card_closedN_pos {I : Finset V} (hI : I.Nonempty) : 0 < (closedN G I).card :=
  Finset.card_pos.mpr (hI.mono (subset_closedN G I))

private lemma closedN_erase_subset {I : Finset V} (v : V) :
    closedN G (I.erase v) ⊆ closedN G I := by
  intro x hx
  simp only [closedN, mem_filter, mem_univ, true_and] at hx ⊢
  rcases hx with hx | ⟨y, hy, hxy⟩
  · exact Or.inl (mem_of_mem_erase hx)
  · exact Or.inr ⟨y, mem_of_mem_erase hy, hxy⟩

private lemma not_mem_closedN_erase {I : Finset V} (hI : isIndep G I) {v : V} (hv : v ∈ I) :
    v ∉ closedN G (I.erase v) := by
  simp only [closedN, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
  exact ⟨Finset.notMem_erase v I, fun y hy => hI v hv y (mem_of_mem_erase hy)⟩

private lemma closedN_erase_subset_erase {I : Finset V} (hI : isIndep G I) {v : V} (hv : v ∈ I) :
    closedN G (I.erase v) ⊆ (closedN G I).erase v := by
  intro x hx
  exact mem_erase.mpr ⟨fun h => not_mem_closedN_erase G hI hv (h ▸ hx), closedN_erase_subset G v hx⟩

private lemma forall_not_adj_iff_mem_or_not_mem_closedN {I : Finset V} (hI : isIndep G I) (a : V) :
    (∀ w ∈ I, ¬ G.Adj a w) ↔ a ∈ I ∨ a ∉ closedN G I := by
  constructor
  · intro h
    by_cases ha : a ∈ I
    · exact Or.inl ha
    · right
      simp only [closedN, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
      exact ⟨ha, h⟩
  · rintro (ha | hna) w hw
    · exact hI a ha w hw
    · simp only [closedN, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at hna
      exact hna.2 w hw

private def wt : ℕ → Finset V → ℚ
  | 0, _ => 1
  | k + 1, I => (∑ v ∈ I, wt k (I.erase v)) / (closedN G I).card

private def bWeight (I : Finset V) : ℚ :=
  wt G I.card I

private lemma bWeight_empty : bWeight G ∅ = 1 := rfl

private lemma bWeight_nonempty {I : Finset V} (hI : I.Nonempty) :
    bWeight G I = (∑ v ∈ I, bWeight G (I.erase v)) / (closedN G I).card := by
  unfold bWeight
  have hpos : 0 < I.card := Finset.card_pos.mpr hI
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hk, wt]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hcard : (I.erase v).card = k := by
    rw [Finset.card_erase_of_mem hv, hk]
    simp
  rw [hcard]

private lemma card_closedN_mul_bWeight {I : Finset V} (hI : I.Nonempty) :
    ((closedN G I).card : ℚ) * bWeight G I = ∑ v ∈ I, bWeight G (I.erase v) := by
  rw [bWeight_nonempty G hI]
  have hne : ((closedN G I).card : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (card_closedN_pos G hI))
  field_simp [hne]

/-- All permutations of a finset `U`, as nodup lists. -/
private noncomputable def permsOf (U : Finset V) : Finset (List V) :=
  U.toList.permutations.toFinset

private lemma mem_permsOf {U : Finset V} {l : List V} :
    l ∈ permsOf U ↔ l.Nodup ∧ l.toFinset = U := by
  simp only [permsOf, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hp
    refine ⟨hp.nodup_iff.mpr (Finset.nodup_toList U), ?_⟩
    ext x
    simp only [List.mem_toFinset]
    rw [hp.mem_iff, Finset.mem_toList]
  · rintro ⟨hnd, hset⟩
    refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList U)).mpr ?_
    intro x
    rw [Finset.mem_toList, ← hset, List.mem_toFinset]

private lemma permsOf_empty : permsOf (∅ : Finset V) = {[]} := by
  ext l
  simp only [mem_permsOf, mem_singleton]
  constructor
  · rintro ⟨_, hset⟩
    cases l with
    | nil => rfl
    | cons a l =>
      exfalso
      have : a ∈ (∅ : Finset V) := by rw [← hset]; simp
      simp at this
  · rintro rfl; simp

private lemma permsOf_eq_biUnion {U : Finset V} (hU : U.Nonempty) :
    permsOf U = U.biUnion fun a => (permsOf (U.erase a)).image (List.cons a) := by
  ext l
  simp only [mem_permsOf, mem_biUnion, mem_image]
  constructor
  · rintro ⟨hnd, hset⟩
    cases l with
    | nil =>
      exfalso
      obtain ⟨x, hx⟩ := hU
      rw [← hset] at hx; simp at hx
    | cons a l' =>
      rw [List.nodup_cons] at hnd
      have ha : a ∈ U := by rw [← hset]; simp
      refine ⟨a, ha, l', ⟨hnd.2, ?_⟩, rfl⟩
      ext x
      simp only [List.mem_toFinset, mem_erase]
      constructor
      · intro hx
        refine ⟨fun h => hnd.1 (h ▸ hx), ?_⟩
        rw [← hset]; simp [hx]
      · rintro ⟨hxa, hxU⟩
        rw [← hset] at hxU
        simpa [hxa] using hxU
  · rintro ⟨a, ha, l', ⟨hnd', hset'⟩, rfl⟩
    have ha_not : a ∉ l' := by
      intro h
      have : a ∈ U.erase a := by rw [← hset']; simpa using h
      exact Finset.notMem_erase a U this
    refine ⟨List.nodup_cons.mpr ⟨ha_not, hnd'⟩, ?_⟩
    ext x
    simp only [List.mem_toFinset, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact ha
      · exact mem_of_mem_erase (by rw [← hset']; simpa using hx)
    · intro hxU
      by_cases hxa : x = a
      · exact Or.inl hxa
      · right
        have : x ∈ l'.toFinset := by rw [hset']; exact mem_erase.mpr ⟨hxa, hxU⟩
        simpa using this

private lemma pairwiseDisjoint_permsOf_cons (U : Finset V) :
    (U : Set V).PairwiseDisjoint fun a => (permsOf (U.erase a)).image (List.cons a) := by
  intro a _ b _ hab
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l hla hlb
  simp only [mem_image] at hla hlb
  obtain ⟨la, _, rfl⟩ := hla
  obtain ⟨lb, _, h⟩ := hlb
  exact hab (List.cons.inj h).1.symm

private lemma card_permsOf (U : Finset V) : (permsOf U).card = U.card.factorial := by
  unfold permsOf
  rw [List.toFinset_card_of_nodup]
  · rw [List.length_permutations, Finset.length_toList]
  · exact (List.nodup_permutations_iff).mpr (Finset.nodup_toList U)

private noncomputable def goodPerms (I U : Finset V) : Finset (List V) := by
  classical
  exact (permsOf U).filter (Good G I)

private lemma card_goodPerms :
    ∀ (n : ℕ) (U I : Finset V), U.card = n → isIndep G I → closedN G I ⊆ U →
      ((goodPerms G I U).card : ℚ) = (U.card.factorial : ℚ) * bWeight G I
  | 0, U, I, hU, _, hsub => by
    classical
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hU
    subst hU0
    have hI0 : I = ∅ := Finset.subset_empty.mp ((subset_closedN G I).trans hsub)
    subst hI0
    simp [goodPerms, permsOf_empty, bWeight_empty, good_empty]
  | n + 1, U, I, hU, hI, hsub => by
    classical
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hI0 : I = ∅
    · subst hI0
      have : goodPerms G ∅ U = permsOf U := by
        ext l; simp [goodPerms, good_empty]
      rw [this, card_permsOf, bWeight_empty, mul_one]
    · have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI0
      have hdecomp : (goodPerms G I U).card =
          ∑ a ∈ U, if ∀ w ∈ I, ¬ G.Adj a w then
            (goodPerms G (I.erase a) (U.erase a)).card else 0 := by
        unfold goodPerms
        rw [permsOf_eq_biUnion hUne, Finset.filter_biUnion,
          Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro a _
          rw [Finset.filter_image]
          by_cases ha : ∀ w ∈ I, ¬ G.Adj a w
          · rw [if_pos ha, Finset.card_image_of_injective _ (List.cons_injective)]
            refine congrArg Finset.card ?_
            exact Finset.filter_congr fun l' _ => ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
          · rw [if_neg ha]
            rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
            intro l' _
            simp [Good, ha]
        · intro a ha b hb hab
          exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (pairwiseDisjoint_permsOf_cons U ha hb hab)
      have hcast : ((goodPerms G I U).card : ℚ) =
          ∑ a ∈ U, if a ∈ I ∨ a ∉ closedN G I then
            ((goodPerms G (I.erase a) (U.erase a)).card : ℚ) else 0 := by
        rw [hdecomp]
        push_cast
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : ∀ w ∈ I, ¬ G.Adj a w
        · rw [if_pos ha, if_pos ((forall_not_adj_iff_mem_or_not_mem_closedN G hI a).mp ha)]
        · rw [if_neg ha, if_neg (mt (forall_not_adj_iff_mem_or_not_mem_closedN G hI a).mpr ha)]
      rw [hcast]
      have hsplit : (∑ a ∈ U, if a ∈ I ∨ a ∉ closedN G I then
            ((goodPerms G (I.erase a) (U.erase a)).card : ℚ) else 0) =
          (∑ a ∈ I, ((goodPerms G (I.erase a) (U.erase a)).card : ℚ)) +
          (∑ a ∈ U \ closedN G I, ((goodPerms G (I.erase a) (U.erase a)).card : ℚ)) := by
        have hIU : I ⊆ U := (subset_closedN G I).trans hsub
        have hdisj : Disjoint I (U \ closedN G I) := by
          rw [Finset.disjoint_left]
          intro a ha hna
          exact (mem_sdiff.mp hna).2 (subset_closedN G I ha)
        rw [← Finset.sum_union hdisj]
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext a
          simp only [mem_filter, mem_union, mem_sdiff]
          constructor
          · rintro ⟨haU, haI | hna⟩
            · exact Or.inl haI
            · exact Or.inr ⟨haU, hna⟩
          · rintro (haI | ⟨haU, hna⟩)
            · exact ⟨hIU haI, Or.inl haI⟩
            · exact ⟨haU, Or.inr hna⟩
        · intro _ _; rfl
      rw [hsplit]
      have hsum1 : (∑ a ∈ I, ((goodPerms G (I.erase a) (U.erase a)).card : ℚ)) =
          (n.factorial : ℚ) * ∑ a ∈ I, bWeight G (I.erase a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        have haU : a ∈ U := (subset_closedN G I).trans hsub ha
        have hcardU : (U.erase a).card = n := by rw [Finset.card_erase_of_mem haU, hU, Nat.add_sub_cancel]
        have hsub' : closedN G (I.erase a) ⊆ U.erase a :=
          (closedN_erase_subset_erase G hI ha).trans (Finset.erase_subset_erase a hsub)
        rw [card_goodPerms n (U.erase a) (I.erase a) hcardU (isIndep_erase G hI a) hsub', hcardU]
      have hsum2 : (∑ a ∈ U \ closedN G I, ((goodPerms G (I.erase a) (U.erase a)).card : ℚ)) =
          ((U \ closedN G I).card : ℚ) * ((n.factorial : ℚ) * bWeight G I) := by
        trans ∑ _a ∈ U \ closedN G I, ((n.factorial : ℚ) * bWeight G I)
        · apply Finset.sum_congr rfl
          intro a ha
          have haU : a ∈ U := (mem_sdiff.mp ha).1
          have hna : a ∉ closedN G I := (mem_sdiff.mp ha).2
          have haI : a ∉ I := fun h => hna (subset_closedN G I h)
          have hcardU : (U.erase a).card = n := by rw [Finset.card_erase_of_mem haU, hU, Nat.add_sub_cancel]
          have hsub' : closedN G I ⊆ U.erase a :=
            fun x hx => mem_erase.mpr ⟨fun h => hna (h ▸ hx), hsub hx⟩
          rw [Finset.erase_eq_of_notMem haI, card_goodPerms n (U.erase a) I hcardU hI hsub', hcardU]
        · simp
      rw [hsum1, hsum2, ← card_closedN_mul_bWeight G hIne]
      have hcard_sdiff : ((U \ closedN G I).card : ℚ) = (U.card : ℚ) - ((closedN G I).card : ℚ) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      rw [hcard_sdiff, hU, Nat.factorial_succ]
      push_cast
      ring

private lemma card_sinks_erase_supset {I : Finset V} (hI : isIndep G I) (hn : 0 < Fintype.card V) :
    (((permsOf (univ : Finset V)).filter fun l =>
      ∃ hl : l ≠ [], I ⊆ (sinks G l).erase (l.getLast hl)).card : ℚ) =
    ((Fintype.card V - 1).factorial : ℚ) * (((univ \ closedN G I).card : ℚ) * bWeight G I) := by
  classical
  have hrev_bij : ((permsOf (univ : Finset V)).filter fun l =>
      ∃ hl : l ≠ [], I ⊆ (sinks G l).erase (l.getLast hl)).card =
      ((permsOf (univ : Finset V)).filter fun r =>
        ∃ hr : r ≠ [], r.head hr ∉ closedN G I ∧ Good G I r.tail).card := by
    apply Finset.card_bij (fun (l : List V) _ => l.reverse)
    · intro l hl
      simp only [mem_filter, mem_permsOf] at hl ⊢
      obtain ⟨⟨hnd, hset⟩, hne, hsub⟩ := hl
      have hrne : l.reverse ≠ [] := by simpa using hne
      have hhead : l.reverse.head hrne = l.getLast hne := List.head_reverse hrne
      refine ⟨⟨List.nodup_reverse.mpr hnd, by simpa using hset⟩, hrne, ?_⟩
      have hx_not_I : l.getLast hne ∉ I := fun hx => (mem_erase.mp (hsub hx)).1 rfl
      have hsub_sinks : I ⊆ sinks G l := fun y hy => mem_of_mem_erase (hsub hy)
      have hgood_r : Good G I l.reverse :=
        (subset_sinks_iff_good_reverse G hnd (by rw [hset]; exact subset_univ _)).mp hsub_sinks
      have hcons : l.reverse = l.reverse.head hrne :: l.reverse.tail :=
        (List.cons_head_tail hrne).symm
      rw [hcons, hhead] at hgood_r
      simp only [Good, Finset.erase_eq_of_notMem hx_not_I] at hgood_r
      refine ⟨?_, hgood_r.2⟩
      rw [hhead]
      exact ((forall_not_adj_iff_mem_or_not_mem_closedN G hI _).mp hgood_r.1).resolve_left hx_not_I
    · intro l₁ _ l₂ _ h
      exact List.reverse_injective h
    · intro r hr
      simp only [mem_filter, mem_permsOf] at hr ⊢
      obtain ⟨⟨hnd, hset⟩, hrne, hna, htail⟩ := hr
      refine ⟨r.reverse, ?_, List.reverse_reverse r⟩
      have hne : r.reverse ≠ [] := by simpa using hrne
      have hlast : r.reverse.getLast hne = r.head hrne := by
        simpa using List.head_reverse (l := r.reverse) (by simpa using hne)
      have hnd_rev : r.reverse.Nodup := List.nodup_reverse.mpr hnd
      have hset_rev : r.reverse.toFinset = univ := by simpa using hset
      refine ⟨⟨hnd_rev, hset_rev⟩, hne, ?_⟩
      have hx_not_I : r.head hrne ∉ I := fun h => hna (subset_closedN G I h)
      have hna_adj : ∀ w ∈ I, ¬ G.Adj (r.head hrne) w :=
        (forall_not_adj_iff_mem_or_not_mem_closedN G hI _).mpr (Or.inr hna)
      have hgood_r : Good G I r := by
        rw [← List.cons_head_tail hrne]
        exact ⟨hna_adj, by rw [Finset.erase_eq_of_notMem hx_not_I]; exact htail⟩
      have hsub_sinks : I ⊆ sinks G r.reverse := by
        rw [subset_sinks_iff_good_reverse G hnd_rev (by rw [hset_rev]; exact subset_univ _)]
        simpa using hgood_r
      intro y hy
      rw [hlast]
      exact mem_erase.mpr ⟨fun h => hx_not_I (h ▸ hy), hsub_sinks hy⟩
  rw [hrev_bij]
  have hdecomp : ((permsOf (univ : Finset V)).filter fun r =>
        ∃ hr : r ≠ [], r.head hr ∉ closedN G I ∧ Good G I r.tail).card =
      ∑ x ∈ univ \ closedN G I, (goodPerms G I (univ.erase x)).card := by
    have huniv_ne : (univ : Finset V).Nonempty := Fintype.card_pos_iff.mp hn |> Finset.univ_nonempty_iff.mpr
    rw [permsOf_eq_biUnion huniv_ne, Finset.filter_biUnion, Finset.card_biUnion]
    · trans ∑ x ∈ univ, if x ∈ univ \ closedN G I then (goodPerms G I (univ.erase x)).card else 0
      · apply Finset.sum_congr rfl
        intro x _
        rw [Finset.filter_image]
        by_cases hx : x ∉ closedN G I
        · rw [if_pos (mem_sdiff.mpr ⟨mem_univ x, hx⟩),
            Finset.card_image_of_injective _ List.cons_injective]
          congr 1
          ext l'; simp [goodPerms, hx]
        · rw [if_neg (fun h => hx (mem_sdiff.mp h).2)]
          rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
          intro l' _; simp [hx]
      · rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_filter, Finset.mem_sdiff]
    · intro a ha b hb hab
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (pairwiseDisjoint_permsOf_cons univ ha hb hab)
  rw [hdecomp]
  push_cast
  trans ∑ _x ∈ univ \ closedN G I, ((Fintype.card V - 1).factorial : ℚ) * bWeight G I
  · apply Finset.sum_congr rfl
    intro x hx
    have hna : x ∉ closedN G I := (mem_sdiff.mp hx).2
    have hcard : (univ.erase x).card = Fintype.card V - 1 := by
      simp [Finset.card_erase_of_mem]
    have hsub : closedN G I ⊆ univ.erase x :=
      fun y hy => mem_erase.mpr ⟨fun h => hna (h ▸ hy), mem_univ y⟩
    rw [card_goodPerms G (Fintype.card V - 1) (univ.erase x) I hcard hI hsub, hcard]
  · simp; ring

private lemma mem_independentSets_iff :
    ∀ (vs : List V) (I : Finset V),
      I ∈ independentSets G vs ↔ I ⊆ vs.toFinset ∧ isIndep G I
  | [], I => by
    simp only [independentSets, List.mem_singleton, List.toFinset_nil, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨rfl, isIndep_empty G⟩
    · rintro ⟨rfl, _⟩; rfl
  | v :: vs, I => by
    simp only [independentSets, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq, List.toFinset_cons]
    constructor
    · rintro (hI | ⟨J, ⟨hJ, hvn⟩, rfl⟩)
      · rw [mem_independentSets_iff vs I] at hI
        exact ⟨hI.1.trans (Finset.subset_insert v _), hI.2⟩
      · rw [mem_independentSets_iff vs J] at hJ
        exact ⟨Finset.insert_subset_insert v hJ.1, isIndep_insert G hJ.2 hvn⟩
    · rintro ⟨hsub, hind⟩
      by_cases hvI : v ∈ I
      · right
        refine ⟨I.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvI⟩
        · rw [mem_independentSets_iff vs (I.erase v)]
          refine ⟨?_, isIndep_erase G hind v⟩
          intro x hx
          have hx' := mem_erase.mp hx
          have := hsub hx'.2
          exact (mem_insert.mp this).resolve_left hx'.1
        · intro w hw
          exact hind v hvI w (mem_of_mem_erase hw)
      · left
        rw [mem_independentSets_iff vs I]
        refine ⟨?_, hind⟩
        intro x hx
        have hxv : x ≠ v := fun h => hvI (h ▸ hx)
        exact (mem_insert.mp (hsub hx)).resolve_left hxv

private lemma independentSets_nodup :
    ∀ {vs : List V}, vs.Nodup → (independentSets G vs).Nodup
  | [], _ => by simp [independentSets]
  | v :: vs, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hv_not, hnd'⟩ := hnd
    have ih : (independentSets G vs).Nodup := independentSets_nodup hnd'
    have hv_not_mem : ∀ I ∈ independentSets G vs, v ∉ I := by
      intro I hI hvI
      have hsub := ((mem_independentSets_iff G vs I).mp hI).1
      exact hv_not (by simpa using hsub hvI)
    simp only [independentSets]
    refine List.nodup_append.mpr ⟨ih, ?_, ?_⟩
    · apply List.Nodup.map_on
      · intro I hI J hJ heq
        have hIv : v ∉ I := hv_not_mem I (List.mem_of_mem_filter hI)
        have hJv : v ∉ J := hv_not_mem J (List.mem_of_mem_filter hJ)
        have := congrArg (fun s => s.erase v) heq
        simpa [Finset.erase_insert hIv, Finset.erase_insert hJv] using this
      · exact ih.filter _
    · intro I hI J hJ heq
      subst heq
      simp only [List.mem_map, List.mem_filter] at hJ
      obtain ⟨K, _, rfl⟩ := hJ
      exact hv_not_mem (insert v K) hI (mem_insert_self v K)

private lemma foldl_insert_spec [Hashable V] [LawfulHashable (Finset V)]
    (prev : Std.HashMap (Finset V) ℚ) (k : ℕ)
    (hprev : ∀ J : Finset V, isIndep G J → J.card ≤ k → prev[J]? = some (bWeight G J)) :
    ∀ (ls : List (Finset V)) (m₀ : Std.HashMap (Finset V) ℚ),
      (∀ I ∈ ls, isIndep G I ∧ I.card = k + 1) →
      let res := ls.foldl (fun m I =>
        m.insert I ((∑ v ∈ I, prev[I.erase v]!) / (closedN G I).card)) m₀
      (∀ J : Finset V, J ∉ ls → res[J]? = m₀[J]?) ∧
      (∀ I ∈ ls, res[I]? = some (bWeight G I))
  | [], m₀, _ => by simp
  | A :: ls, m₀, hls => by
    have hA := hls A List.mem_cons_self
    have hls' : ∀ I ∈ ls, isIndep G I ∧ I.card = k + 1 :=
      fun I hI => hls I (List.mem_cons_of_mem A hI)
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hval : (∑ v ∈ A, prev[A.erase v]!) / (closedN G A).card = bWeight G A := by
      rw [bWeight_nonempty G hAne]
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      have hcard_e : (A.erase v).card = k := by
        rw [Finset.card_erase_of_mem hv, hA.2, Nat.add_sub_cancel]
      have hsome := hprev (A.erase v) (isIndep_erase G hA.1 v) (by omega)
      simp [getElem!_def, hsome]
    simp only [List.foldl_cons, hval]
    have ih := foldl_insert_spec prev k hprev ls (m₀.insert A (bWeight G A)) hls'
    refine ⟨?_, ?_⟩
    · intro J hJ
      rw [List.mem_cons, not_or] at hJ
      rw [ih.1 J hJ.2]
      rw [Std.HashMap.getElem?_insert, if_neg (by simp [Ne.symm hJ.1])]
    · intro I hI
      by_cases hI_ls : I ∈ ls
      · exact ih.2 I hI_ls
      · have hIA : I = A := by
          rw [List.mem_cons] at hI
          exact hI.resolve_right hI_ls
        subst hIA
        rw [ih.1 I hI_ls, Std.HashMap.getElem?_insert, if_pos (by simp)]

private lemma weights_getElem?_eq_some [Hashable V]
    {sets : List (Finset V)} (hsets : ∀ I : Finset V, I ∈ sets ↔ isIndep G I) :
    ∀ (k : ℕ) (I : Finset V), isIndep G I → I.card ≤ k →
      (weights G sets k)[I]? = some (bWeight G I)
  | 0, I, _, hcard => by
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hI0
    have : LawfulHashable (Finset V) := ⟨fun a b h => by
      have hab : a = b := eq_of_beq h
      subst hab; rfl⟩
    simp [weights, bWeight_empty]
  | k + 1, I, hI, hcard => by
    have : LawfulHashable (Finset V) := ⟨fun a b h => by
      have hab : a = b := eq_of_beq h
      subst hab; rfl⟩
    have hprev := weights_getElem?_eq_some hsets k
    have hls : ∀ A ∈ sets.filter fun A => A.card == k + 1, isIndep G A ∧ A.card = k + 1 := by
      intro A hA
      rw [List.mem_filter] at hA
      exact ⟨(hsets A).mp hA.1, beq_iff_eq.mp hA.2⟩
    have hspec := foldl_insert_spec G (weights G sets k) k hprev
      (sets.filter fun A => A.card == k + 1) (weights G sets k) hls
    simp only [weights]
    by_cases hk : I.card = k + 1
    · exact hspec.2 I (List.mem_filter.mpr ⟨(hsets I).mpr hI, beq_iff_eq.mpr hk⟩)
    · have hle : I.card ≤ k := by omega
      have hnot : I ∉ sets.filter fun A => A.card == k + 1 := by
        intro h
        rw [List.mem_filter] at h
        exact hk (beq_iff_eq.mp h.2)
      rw [hspec.1 I hnot]
      exact hprev I hI hle

private lemma main_proof [Hashable V] (hconn : G.Connected)
    (vs : List V) (hnd : vs.Nodup) (huniv : vs.toFinset = univ) :
    ((sweepouts G vs).card : ℚ) = countByIndependentSets G vs := by
  have : Nonempty V := hconn.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hperms_eq : vs.permutations.toFinset = permsOf (univ : Finset V) := by
    ext l
    simp only [List.mem_toFinset, List.mem_permutations, mem_permsOf]
    constructor
    · intro hp
      exact ⟨hp.nodup_iff.mpr hnd, by
        ext x; simp only [List.mem_toFinset]
        rw [hp.mem_iff, ← huniv, List.mem_toFinset]⟩
    · rintro ⟨hlnd, hlset⟩
      exact (List.perm_ext_iff_of_nodup hlnd hnd).mpr fun x => by
        rw [← List.mem_toFinset, hlset, ← huniv, List.mem_toFinset]
  have hne_of_perm : ∀ l ∈ permsOf (univ : Finset V), l ≠ [] := by
    intro l hl hnil
    subst hnil
    have hset := (mem_permsOf.mp hl).2
    simp only [List.toFinset_nil] at hset
    obtain ⟨v⟩ := ‹Nonempty V›
    have : v ∈ (∅ : Finset V) := hset.symm ▸ mem_univ v
    exact Finset.notMem_empty v this
  let indepSet : Finset (Finset V) := (independentSets G vs).toFinset
  have hmem_indep : ∀ I : Finset V, I ∈ independentSets G vs ↔ isIndep G I := by
    intro I
    rw [mem_independentSets_iff G vs I, huniv]
    simp
  have hmem_indepSet : ∀ I : Finset V, I ∈ indepSet ↔ isIndep G I := by
    intro I
    simpa [indepSet] using hmem_indep I
  have hstep1 : ((sweepouts G vs).card : ℚ) =
      ∑ l ∈ permsOf (univ : Finset V),
        if (∃ hl : l ≠ [], (sinks G l).erase (l.getLast hl) = ∅) then (1 : ℚ) else 0 := by
    have hsw : sweepouts G vs = (permsOf (univ : Finset V)).filter
        (fun l => ∃ hl : l ≠ [], (sinks G l).erase (l.getLast hl) = ∅) := by
      classical
      ext l
      simp only [sweepouts, mem_filter, hperms_eq]
      constructor
      · rintro ⟨hl, hv⟩
        have hne := hne_of_perm l hl
        have hlnd := (mem_permsOf.mp hl).1
        refine ⟨hl, hne, ?_⟩
        exact (goodExceptLast_iff_sinks_erase_eq_empty G hlnd hne).mp
          ((valid_iff_goodExceptLast G hlnd).mp hv)
      · rintro ⟨hl, hne, hempty⟩
        have hlnd := (mem_permsOf.mp hl).1
        refine ⟨hl, ?_⟩
        exact (valid_iff_goodExceptLast G hlnd).mpr
          ((goodExceptLast_iff_sinks_erase_eq_empty G hlnd hne).mpr hempty)
    rw [hsw, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _; split_ifs <;> simp
  have hstep2 : (∑ l ∈ permsOf (univ : Finset V),
        if (∃ hl : l ≠ [], (sinks G l).erase (l.getLast hl) = ∅) then (1 : ℚ) else 0) =
      ∑ l ∈ permsOf (univ : Finset V), ∑ I ∈ indepSet,
        if (∃ hl : l ≠ [], I ⊆ (sinks G l).erase (l.getLast hl)) then (-1 : ℚ) ^ I.card else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    have hne := hne_of_perm l hl
    have hsimp_lhs : (if (∃ hl : l ≠ [], (sinks G l).erase (l.getLast hl) = ∅) then (1 : ℚ) else 0) =
        if (sinks G l).erase (l.getLast hne) = ∅ then (1 : ℚ) else 0 := by
      congr 1; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨hne, h⟩⟩
    rw [hsimp_lhs]
    have hie : (if (sinks G l).erase (l.getLast hne) = ∅ then (1 : ℚ) else 0) =
        ∑ I ∈ ((sinks G l).erase (l.getLast hne)).powerset, (-1 : ℚ) ^ I.card := by
      have hz := Finset.sum_powerset_neg_one_pow_card (x := (sinks G l).erase (l.getLast hne))
      have hq : (∑ I ∈ ((sinks G l).erase (l.getLast hne)).powerset, (-1 : ℚ) ^ I.card) =
          if (sinks G l).erase (l.getLast hne) = ∅ then 1 else 0 := by
        exact_mod_cast hz
      exact hq.symm
    rw [hie]
    have hsub_indep : ((sinks G l).erase (l.getLast hne)).powerset ⊆ indepSet := by
      intro I hI
      rw [mem_powerset] at hI
      rw [hmem_indepSet]
      exact isIndep_subset G (hI.trans (Finset.erase_subset _ _)) (isIndep_sinks G l)
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext I
      simp only [mem_filter, mem_powerset]
      constructor
      · intro hI
        exact ⟨hsub_indep (mem_powerset.mpr hI), hne, hI⟩
      · rintro ⟨_, _, hI⟩
        exact hI
    · intro _ _; rfl
  have hstep3 : (∑ l ∈ permsOf (univ : Finset V), ∑ I ∈ indepSet,
        if (∃ hl : l ≠ [], I ⊆ (sinks G l).erase (l.getLast hl)) then (-1 : ℚ) ^ I.card else 0) =
      ((Fintype.card V - 1).factorial : ℚ) * ∑ I ∈ indepSet,
        (-1 : ℚ) ^ I.card * ((univ \ closedN G I).card : ℚ) * bWeight G I := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    have hI_ind : isIndep G I := (hmem_indepSet I).mp hI
    have hinner : (∑ l ∈ permsOf (univ : Finset V),
          if (∃ hl : l ≠ [], I ⊆ (sinks G l).erase (l.getLast hl)) then (-1 : ℚ) ^ I.card else 0) =
        (-1 : ℚ) ^ I.card * (((permsOf (univ : Finset V)).filter fun l =>
          ∃ hl : l ≠ [], I ⊆ (sinks G l).erase (l.getLast hl)).card : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hinner, card_sinks_erase_supset G hI_ind hn]
    ring
  rw [hstep1, hstep2, hstep3]
  unfold countByIndependentSets
  congr 1
  have hsets_nd : (independentSets G vs).Nodup := independentSets_nodup G hnd
  rw [← List.sum_toFinset _ hsets_nd]
  apply Finset.sum_congr rfl
  intro I hI
  have hI_ind : isIndep G I := (hmem_indepSet I).mp hI
  have hcard_le : I.card ≤ Fintype.card V := Finset.card_le_univ I
  have hsome := weights_getElem?_eq_some G hmem_indep (Fintype.card V) I hI_ind hcard_le
  simp [getElem!_def, hsome]

end Weights

end Core

end OMA.P_mo_419579_c2

theorem OMA.solution : type_of% @OMA.S_mo_419579_c2.main := by
  intro V _ _ _ G _ hconn vs hnd huniv
  exact OMA.P_mo_419579_c2.main_proof G hconn vs hnd huniv

