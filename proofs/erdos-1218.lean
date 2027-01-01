import OMAStatements.S_erdos_1218
import Mathlib
-- Source: https://github.com/tokengr1nder/Erdos1218/tree/75031a0c31ad96045de1eed8d2a62eadde6c14ff
-- Credit: tokengr1nder (tokengr1nder/Erdos1218), licence Apache-2.0
-- The mathematics and the Lean proof are by the author of that repository (Tokengrinder); see its CREDITS.md for the earlier work it uses.
-- Portions: Copyright 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0,
-- https://www.apache.org/licenses/LICENSE-2.0 (on an AS IS basis, without warranties or conditions of any kind).
-- Changes in this file: comments and catalogue tags removed, wrapped in one namespace, two definitions and one lemma of Formal Conjectures copied in, and a bridge to this statement added.

open Cardinal Ordinal

namespace OMA.P_erdos_1218

namespace Cardinal
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)
theorem GCH.aleph_succ (h : GCH) (o : Ordinal.{0}) :
    ℵ_ (Order.succ o) = (2 : Cardinal.{0}) ^ ℵ_ o := (h o).symm
end Cardinal

namespace Combinatorics
open Cardinal
universe u
def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i
end Combinatorics

open Cardinal Ordinal Combinatorics

namespace Erdos1218

noncomputable def targets (κ₀ κ : Cardinal.{0}) : (ω : Ordinal.{0}).ToType → Cardinal.{0} :=
  fun i ↦ if typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0 then κ₀ else κ

theorem targets_zero (κ₀ κ : Cardinal.{0}) :
    targets κ₀ κ (enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨0, by simp [omega0_pos]⟩) =
      κ₀ := by
  simp only [targets]
  erw [typein_enum]
  exact if_pos rfl

theorem targets_one (κ₀ κ : Cardinal.{0}) :
    targets κ₀ κ (enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨1, by simp [one_lt_omega0]⟩) =
      κ := by
  simp only [targets]
  erw [typein_enum]
  exact if_neg one_ne_zero

theorem mk_colours : #(ω : Ordinal.{0}).ToType = ℵ₀ := by
  simp

theorem cof_omega_omega_add_one : (ω_ (ω_ (ω + 1))).cof = ℵ_ (ω + 1) := by
  rw [cof_omega (isSuccLimit_omega _), cof_omega_add_one]

theorem aleph_omega_add_one_lt : ℵ_ (ω + 1) < ℵ_ (ω_ (ω + 1)) := by
  rw [aleph_lt_aleph, lt_omega_iff_card_lt]
  simp

end Erdos1218

section

open Cardinal Ordinal Combinatorics
namespace Erdos1218

noncomputable def index (n : ℕ) : (ω : Ordinal.{0}).ToType :=
  enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨n, by simp⟩

theorem index_rank (n : ℕ) :
    typein (α := (ω : Ordinal.{0}).ToType) (· < ·) (index n) = n := by
  unfold index
  erw [typein_enum]

theorem index_injective : Function.Injective index := by
  intro m n h
  have e := congrArg (typein (α := (ω : Ordinal.{0}).ToType) (· < ·)) h
  rw [index_rank, index_rank] at e
  exact_mod_cast e

theorem index_target (κ : Cardinal.{0}) (n : ℕ) :
    targets κ 4 (index n) = if n = 0 then κ else 4 := by
  simp [targets, index_rank]

variable {V : Type} [LinearOrder V]

def Homogeneous (c : V → V → V → ℕ) (H : Set V) (i : ℕ) : Prop :=
  ∀ ⦃x y z⦄, x ∈ H → y ∈ H → z ∈ H → x < y → y < z → c x y z = i

def NoFour (c : V → V → V → ℕ) : Prop :=
  ∀ ⦃x y z w : V⦄ ⦃i : ℕ⦄, x < y → y < z → z < w → i ≠ 0 →
    c x y z = i → c x y w = i → c x z w = i → c y z w = i → False

noncomputable def sortTriple (c : V → V → V → ℕ)
    (s : {u : Finset V // u.card = 3}) : (ω : Ordinal.{0}).ToType :=
  let f := s.val.orderEmbOfFin s.property
  index (c (f 0) (f 1) (f 2))

theorem sorted_face (c : V → V → V → ℕ) {i : (ω : Ordinal.{0}).ToType} {H : Set V}
    (hc : ∀ (s : Finset V) (hs : s.card = 3), (s : Set V) ⊆ H → sortTriple c ⟨s, hs⟩ = i)
    {x y z : V} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) (h : x < y) (k : y < z) :
    index (c x y z) = i := by
  let s : Finset V := {x, y, z}
  have hs : s.card = 3 := by simp [s, h.ne, k.ne, (h.trans k).ne]
  have hsH : (s : Set V) ⊆ H := by
    intro a ha
    simp [s] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  let f : Fin 3 → V := ![x, y, z]
  have he : f = s.orderEmbOfFin hs := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      fin_cases j <;> simp [f, s]
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      fin_cases j
      · exact h
      · exact k
  have hh := hc s hs hsH
  change index (c (s.orderEmbOfFin hs 0) (s.orderEmbOfFin hs 1)
    (s.orderEmbOfFin hs 2)) = i at hh
  rw [← he] at hh
  exact hh

theorem refute {κ₀ : Cardinal.{0}} (c : V → V → V → ℕ)
    (hf : NoFour c) (hz : ∀ H : Set V, #H = κ₀ → ¬ Homogeneous c H 0) :
    ¬ cardinalPartitionRel (#V) 3 ω (targets κ₀ 4) := by
  intro hp
  obtain ⟨i, H, hH, hc⟩ := hp V rfl (sortTriple c)
  have face := @sorted_face V _ c i H hc
  by_cases hi : i = index 0
  · subst i
    rw [index_target, if_pos rfl] at hH
    exact hz H hH fun _ _ _ hx hy hz h k => index_injective (face hx hy hz h k)
  · have hr : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i ≠ 0 := by
      intro h
      apply hi
      apply (typein (α := (ω : Ordinal.{0}).ToType) (· < ·)).injective
      rw [index_rank, h, Nat.cast_zero]
    simp only [targets, if_neg hr] at hH
    have he : #H = ((4 : ℕ) : Cardinal) := by simpa using hH
    obtain ⟨s, hs, h4⟩ := Cardinal.mk_set_eq_nat_iff_finset.mp he
    let p := s.orderEmbOfFin h4
    have mem (j : Fin 4) : p j ∈ H := hs ▸ s.orderEmbOfFin_mem h4 j
    have h01 : p 0 < p 1 := p.strictMono (by decide)
    have h12 : p 1 < p 2 := p.strictMono (by decide)
    have h23 : p 2 < p 3 := p.strictMono (by decide)
    have e := face (mem 0) (mem 1) (mem 2) h01 h12
    subst i
    apply hf h01 h12 h23 (i := c (p 0) (p 1) (p 2)) (fun h => hi (congrArg index h)) rfl
    · exact index_injective (face (mem 0) (mem 1) (mem 3) h01 (h12.trans h23))
    · exact index_injective (face (mem 0) (mem 2) (mem 3) (h01.trans h12) h23)
    · exact index_injective (face (mem 1) (mem 2) (mem 3) h12 h23)

end Erdos1218

end

section

open Cardinal Ordinal Combinatorics

namespace Erdos1218

structure Paint (B : Type) where
  edge : B → B → ℕ
  loop : ∀ a, edge a a = 0
  symm : ∀ a b, edge a b = edge b a
  triangle : ∀ a b c t, t ≠ 0 → edge a b = t → edge a c = t → edge b c = t → False

variable {B : Type} {V : Type} [LinearOrder V]

def Paint.Free (p : Paint B) (s : Set B) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, p.edge a b = 0

def combine (r s : ℕ) := if r = 0 then 2 * s else 2 * r + 1

theorem combine_zero {r s : ℕ} : combine r s = 0 ↔ r = 0 ∧ s = 0 := by
  unfold combine
  split <;> omega

theorem combine_row {r s t : ℕ} (he : combine r s = t) (ho : t % 2 ≠ 0) :
    r = t / 2 ∧ r ≠ 0 := by
  unfold combine at he
  split at he <;> omega

theorem combine_col {r s t : ℕ} (he : combine r s = t) (ho : t % 2 = 0) :
    s = t / 2 := by
  unfold combine at he
  split at he <;> omega

variable (r s : Paint B) (q : V → V → B)

def test (x y z : V) : ℕ :=
  combine (r.edge (q x y) (q x z)) (s.edge (q x z) (q y z))

theorem test_noFour : NoFour (test r s q) := by
  intro x y z w t _ _ _ ht h₁ h₂ h₃ h₄
  unfold test at *
  by_cases ho : t % 2 = 0
  · exact s.triangle _ _ _ (t / 2) (by omega)
      (combine_col h₂ ho) (combine_col h₃ ho) (combine_col h₄ ho)
  · have e := combine_row h₁ ho
    exact r.triangle _ _ _ (t / 2) (by omega)
      e.1 (combine_row h₂ ho).1 (combine_row h₃ ho).1

def row (H : Set V) (x : V) : Set B := (fun y => q x y) '' {y ∈ H | x < y}

def col (H : Set V) (z : V) : Set B := (fun x => q x z) '' {x ∈ H | x < z}

variable {r s q} {H : Set V}

theorem row_free (h : Homogeneous (test r s q) H 0) {x : V} (hx : x ∈ H) :
    r.Free (row q H x) := by
  rintro _ ⟨y, ⟨hy, hxy⟩, rfl⟩ _ ⟨z, ⟨hz, hxz⟩, rfl⟩
  rcases lt_trichotomy y z with h' | h' | h'
  · exact (combine_zero.mp (h hx hy hz hxy h')).1
  · subst z
    exact r.loop _
  · rw [r.symm]
    exact (combine_zero.mp (h hx hz hy hxz h')).1

theorem col_free (h : Homogeneous (test r s q) H 0) {z : V} (hz : z ∈ H) :
    s.Free (col q H z) := by
  rintro _ ⟨x, ⟨hx, hxz⟩, rfl⟩ _ ⟨y, ⟨hy, hyz⟩, rfl⟩
  rcases lt_trichotomy x y with h' | h' | h'
  · exact (combine_zero.mp (h hx hy hz h' hyz)).2
  · subst y
    exact s.loop _
  · rw [s.symm]
    exact (combine_zero.mp (h hy hx hz h' hxz)).2

theorem test_refute {κ : Cardinal.{0}} (r s : Paint B) (q : V → V → B)
    (h : ∀ H : Set V, #H = κ →
      (∀ x ∈ H, r.Free (row q H x)) → (∀ z ∈ H, s.Free (col q H z)) → False) :
    ¬ cardinalPartitionRel (#V) 3 ω (targets κ 4) := by
  refine refute _ (test_noFour r s q) ?_
  intro H hH h0
  exact h H hH (fun _ hx => row_free h0 hx) (fun _ hz => col_free h0 hz)

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

abbrev Pt (κ : Cardinal.{0}) := κ.ord.ToType

variable {κ θ : Cardinal.{0}}

theorem pt_ord : (#(Pt κ)).ord = typeLT (Pt κ) := by
  rw [type_toType, mk_ord_toType]

theorem initial_lt (x : Pt κ) : #(Set.Iio x) < κ :=
  (mk_Iio_lt x pt_ord).trans_eq (mk_ord_toType κ)

theorem closed_initial_lt (hκ : ℵ₀ ≤ κ) (x : Pt κ) : #(Set.Iic x) < κ :=
  (mk_Iic_lt x pt_ord (hκ.trans_eq (mk_ord_toType κ).symm)).trans_eq (mk_ord_toType κ)

theorem above_small {A : Type} [LinearOrder A] {S : Set A}
    (h : #S < Order.cof A) : ∃ a : A, ∀ b ∈ S, b < a := by
  by_contra! h'
  exact h.not_ge (Order.cof_le (s := S) h')

theorem above_image {A I : Type} [LinearOrder A] (f : I → A)
    (h : #I < Order.cof A) : ∃ a : A, ∀ i, f i < a := by
  obtain ⟨a, ha⟩ := above_small (mk_range_le (f := f) |>.trans_lt h)
  exact ⟨a, fun i => ha _ ⟨i, rfl⟩⟩

theorem cofinal_map (hc : κ.ord.cof = θ) :
    ∃ u : Pt θ → Pt κ, ∀ a, ∃ i, a ≤ u i := by
  obtain ⟨S, hs, hS⟩ := Order.exists_cof_eq (Pt κ)
  rw [cof_toType, hc] at hS
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType θ).trans hS.symm)
  refine ⟨fun i => (e i).val, fun a => ?_⟩
  obtain ⟨x, hx, hax⟩ := hs a
  exact ⟨e.symm ⟨x, hx⟩, by simpa⟩

def Capacity {V : Type} [LinearOrder V] (κ : Cardinal.{0}) (q : V → V → Pt θ) : Prop :=
  ∀ S : Set (Pt θ), #S < θ → ∃ ρ < κ, ∀ z : V, #{x | x < z ∧ q x z ∈ S} ≤ ρ

theorem exists_matrix (hc : κ.ord.cof = θ) (hθ : 0 < θ) :
    ∃ q : Pt (Order.succ κ) → Pt (Order.succ κ) → Pt θ, Capacity κ q := by
  classical
  obtain ⟨u, hu⟩ := cofinal_map hc
  choose label hlabel using hu
  have inj (z : Pt (Order.succ κ)) : Nonempty (Set.Iio z ↪ Pt κ) := by
    rw [← Cardinal.le_def, mk_ord_toType]
    exact Order.lt_succ_iff.mp (initial_lt z)
  let f := fun z => Classical.choice (inj z)
  have hne : 0 < #(Pt θ) := hθ.trans_eq (mk_ord_toType θ).symm
  have ne : Nonempty (Pt θ) := by
    by_contra! hem
    have hzero : #(Pt θ) = 0 := by simp
    exact hne.ne hzero.symm
  let base : Pt θ := Classical.choice ne
  let q := fun x z : Pt (Order.succ κ) =>
    if h : x < z then label (f z ⟨x, h⟩) else base
  refine ⟨q, ?_⟩
  intro S hs
  have hc' : #S < Order.cof (Pt κ) := by rwa [cof_toType, hc]
  obtain ⟨a, ha⟩ := above_image (fun i : S => u i.val) hc'
  refine ⟨#(Set.Iio a), initial_lt a, fun z => ?_⟩
  let g : {x // x < z ∧ q x z ∈ S} → Set.Iio a := fun x =>
    ⟨f z ⟨x.val, x.property.1⟩, by
      have hm := x.property.2
      simp only [q, dif_pos x.property.1] at hm
      exact lt_of_le_of_lt (hlabel _) (ha ⟨_, hm⟩)⟩
  apply mk_le_of_injective (f := g)
  intro x y e
  have eq := (f z).injective (congrArg Subtype.val e)
  exact Subtype.ext (congrArg (fun t : Set.Iio z => t.val) eq)

end Erdos1218

end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

variable {θ : Cardinal.{0}} {A : Type}

theorem small_union {I : Type} (hθ : θ.IsRegular) (hI : #I < θ)
    (F : I → Set A) (hF : ∀ i, #(F i) < θ) : #(⋃ i, F i) < θ := by
  have hib : #I < θ.ord.cof := hI.trans_eq hθ.cof_ord.symm
  exact (mk_iUnion_le F).trans_lt
    (mul_lt_of_lt hθ.aleph0_le hI (iSup_lt_of_lt_cof_ord hib hF))

theorem small_initial_segment (hθ : θ.IsRegular) (T : Set (Pt θ)) (hT : #T < θ) :
    ∃ b : Pt θ, ∀ a ∈ T, a < b := by
  apply above_small
  rwa [cof_toType, hθ.cof_ord]

def Separated (F : Pt θ → Set (Pt θ)) : Prop :=
  ∀ ⦃i j⦄, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b

theorem separate (hθ : θ.IsRegular) (L : A → Set (Pt θ))
    (hsmall : ∀ x, #(L x) < θ)
    (htail : ∀ b : Pt θ, ∃ x : A, ∀ a ∈ L x, b < a) :
    ∃ x : Pt θ → A, Separated (fun i => L (x i)) := by
  classical
  have step (j : Pt θ) (g : ∀ i : Pt θ, i < j → A) :
      ∃ x : A, ∀ i (h : i < j), ∀ a ∈ L (g i h), ∀ b ∈ L x, a < b := by
    let K := fun i : Set.Iio j => L (g i.val i.property)
    have hk := small_union hθ (initial_lt j) K (fun _ => hsmall _)
    obtain ⟨b, hb⟩ := small_initial_segment hθ _ hk
    obtain ⟨x, hx⟩ := htail b
    exact ⟨x, fun i h a ha c hc =>
      (hb _ (Set.mem_iUnion.mpr ⟨⟨i, h⟩, ha⟩)).trans (hx c hc)⟩
  choose f hf using step
  let x : Pt θ → A := wellFounded_lt.fix (C := fun _ => A) f
  refine ⟨x, ?_⟩
  intro i j hij a ha b hb
  have he : x j = f j (fun k _ => x k) := WellFounded.fix_eq _ _ j
  change b ∈ L (x j) at hb
  rw [he] at hb
  exact hf j (fun k _ => x k) i hij a ha b hb

def Thin (r : Paint (Pt θ)) : Prop := ∀ S, r.Free S → #S < θ

end Erdos1218
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

noncomputable abbrev theta : Cardinal.{0} := ℵ_ (ω + 1)
theorem theta_regular : theta.IsRegular := by
  rw [theta, ← succ_aleph]
  exact isRegular_succ (aleph0_le_aleph _)

end Erdos1218
end

section

open Cardinal Ordinal
namespace Erdos1218

variable {A B I V : Type} {ν : Cardinal.{0}}

theorem bounded_union (hν : ℵ₀ ≤ ν) (hI : #I ≤ ν)
    (S : I → Set V) (hS : ∀ i, #(S i) ≤ ν) : #(⋃ i, S i) ≤ ν := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    exact (mk_iUnion_le S).trans ((mul_le_mul' hI (ciSup_le hS)).trans_eq (mul_eq_self hν))

def Apart (P : I → Set V) : Prop :=
  ∀ ⦃i j : I⦄ ⦃v : V⦄, v ∈ P i → v ∈ P j → i = j

def meets (P : I → Set V) (T : Set V) := {i | (P i ∩ T).Nonempty}

theorem Apart.meets_le {P : I → Set V} (hp : Apart P) (T : Set V) :
    #(meets P T) ≤ #T := by
  have hit (i : meets P T) : ∃ v : T, v.val ∈ P i.val := by
    obtain ⟨x, hx, ht⟩ := i.property
    exact ⟨⟨x, ht⟩, hx⟩
  choose f hf using hit
  apply mk_le_of_injective (f := f)
  intro i j hij
  have hi := hf i
  rw [hij] at hi
  exact Subtype.ext (hp hi (hf j))

theorem avoid_small {T : Set A} (hT : #T < #A) : ∃ a, a ∉ T := by
  by_contra! h
  rw [Set.eq_univ_of_forall h, mk_univ] at hT
  exact lt_irrefl _ hT

def halo (back : V → Set V) (T : Set V) : Set V :=
  T ∪ ⋃ v : T, back v.val

theorem halo_le (hν : ℵ₀ ≤ ν) {back : V → Set V}
    (hb : ∀ v, #(back v) ≤ ν) {T : Set V} (ht : #T ≤ ν) :
    #(halo back T) ≤ ν :=
  (mk_union_le _ _).trans ((add_le_add ht
    (bounded_union hν ht _ (fun _ => hb _))).trans_eq (add_eq_self hν))

theorem greedy [LinearOrder A] [WellFoundedLT A] (bad : A → Set A)
    (hb : ∀ a, #(bad a) < #B) :
    ∃ c : A → B, ∀ i j, i < j → i ∈ bad j → c i ≠ c j := by
  classical
  have step (j : A) (c : ∀ i, i < j → B) :
      ∃ b, ∀ i (h : i < j), i ∈ bad j → c i h ≠ b := by
    let I := {i : A | i ∈ bad j ∧ i < j}
    let f := fun i : I => c i.val i.property.2
    have hsub : I ⊆ bad j := fun _ h => h.1
    obtain ⟨b, h⟩ := avoid_small ((mk_range_le (f := f)).trans_lt
      ((mk_le_mk_of_subset hsub).trans_lt (hb j)))
    exact ⟨b, fun i hi hm he => h ⟨⟨i, hm, hi⟩, he⟩⟩
  choose f hf using step
  let c := wellFounded_lt.fix (C := fun _ : A => B) f
  refine ⟨c, ?_⟩
  intro i j hij h
  have e : c j = f j (fun k _ => c k) := WellFounded.fix_eq _ _ _
  rw [e]
  exact hf j (fun k _ => c k) i hij h

theorem large_fibre (hν : ℵ₀ ≤ ν) (c : A → B) (hb : #B ≤ ν) (ha : ν < #A) :
    ∃ b : B, ν < #{a | c a = b} := by
  by_contra! h
  let F (b : B) := {a | c a = b}
  have hU : (⋃ b, F b) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨c x, rfl⟩
  have hle := bounded_union hν hb F h
  rw [hU, mk_univ] at hle
  exact ha.not_ge hle

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

variable {V I J : Type} {ν : Cardinal.{0}} {back : V → Set V}

abbrev Trial (ν : Cardinal.{0}) := Pt (Order.succ (Order.succ ν))

def sample (P : I → J → Set V) (u : I → J) := ⋃ i, P i (u i)

theorem sample_le (hν : ℵ₀ ≤ ν) (hi : #I ≤ ν) {P : I → J → Set V}
    (hs : ∀ i j, #(P i j) ≤ ν) (u : I → J) : #(sample P u) ≤ ν :=
  bounded_union hν hi _ (fun i => hs i (u i))

theorem sample_sequence (hν : ℵ₀ ≤ ν) (hi : #I ≤ ν)
    (hj : Order.succ ν < #J) (hb : ∀ v, #(back v) ≤ ν)
    {P : I → J → Set V} (hs : ∀ i j, #(P i j) ≤ ν) (hd : ∀ i, Apart (P i)) :
    ∃ f : Trial ν → I → J, ∀ a b, a < b →
      Disjoint (sample P (f b)) (halo back (sample P (f a))) := by
  classical
  have step (b : Trial ν) (g : ∀ a : Trial ν, a < b → I → J) :
      ∃ u : I → J, ∀ a (ha : a < b),
        Disjoint (sample P u) (halo back (sample P (g a ha))) := by
    let W (a : Set.Iio b) := halo back (sample P (g a.val a.property))
    let D := ⋃ a, W a
    have hw (a) : #(W a) ≤ ν := halo_le hν hb (sample_le hν hi hs _)
    have hD : #D ≤ Order.succ ν := bounded_union (hν.trans (Order.le_succ _))
      (Order.lt_succ_iff.mp (initial_lt b)) W (fun a => (hw a).trans (Order.le_succ _))
    have h (i) : ∃ j, j ∉ meets (P i) D :=
      avoid_small (((hd i).meets_le D).trans_lt (hD.trans_lt hj))
    choose u hu using h
    refine ⟨u, fun a ha => Set.disjoint_left.mpr ?_⟩
    intro x hx hxa
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact hu i ⟨x, hxi, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩⟩
  choose F hF using step
  let f := wellFounded_lt.fix (C := fun _ : Trial ν => I → J) F
  refine ⟨f, fun a b hab => ?_⟩
  have e : f b = F b (fun k _ => f k) := WellFounded.fix_eq _ _ _
  rw [e]
  exact hF b (fun k _ => f k) a hab

theorem nonconflicting (hν : ℵ₀ ≤ ν) (hi : #I ≤ ν)
    (hb : ∀ v, #(back v) ≤ ν) {W : Trial ν → Set V}
    (hw : ∀ a, #(W a) ≤ ν) (hf : ∀ a b, a < b → Disjoint (W b) (halo back (W a))) :
    ∃ f : I → Trial ν, ∀ i j, i ≠ j → Disjoint (W (f i)) (halo back (W (f j))) := by
  have hsep : Apart W := by
    intro a b v ha h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact (Set.disjoint_left.mp (hf _ _ h') h (.inl ha)).elim
    · exact h'
    · exact (Set.disjoint_left.mp (hf _ _ h') ha (.inl h)).elim
  let B := Pt (Order.succ ν)
  let bad (a) := meets W (halo back (W a))
  have hb' (a) : #(bad a) < #B := by
    rw [mk_ord_toType]
    exact Order.lt_succ_iff.mpr ((hsep.meets_le _).trans (halo_le hν hb (hw a)))
  obtain ⟨c, hc⟩ := greedy bad hb'
  have ht : Order.succ ν < #(Trial ν) := by
    rw [mk_ord_toType]
    exact Order.lt_succ _
  obtain ⟨b, hh⟩ := large_fibre (hν.trans (Order.le_succ _)) c
    (mk_ord_toType _).le ht
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp ((hi.trans (Order.le_succ _)).trans hh.le)
  refine ⟨fun i => (u i).val, fun i j hij => ?_⟩
  rcases lt_trichotomy (u i).val (u j).val with h | h | h
  · apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hc _ _ h ⟨x, hx, hx'⟩ ((u i).property.trans (u j).property.symm)
  · exact (hij (u.injective (Subtype.ext h))).elim
  · exact hf _ _ h

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

variable {V I J : Type} {ν : Cardinal.{0}} {back : V → Set V}

def Avoids (back : V → Set V) (T : Set V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ∉ back y

theorem whole_pieces (hν : ℵ₀ ≤ ν) (hi : #I ≤ ν)
    (hj : Order.succ ν < #J) (hb : ∀ v, #(back v) ≤ ν)
    {P : I → J → Set V} (hs : ∀ i j, #(P i j) ≤ ν) (hd : ∀ i, Apart (P i))
    (hf : ∀ i j, Avoids back (P i j)) :
    ∃ u : I → J, #(sample P u) ≤ ν ∧ Avoids back (sample P u) := by
  obtain ⟨f, h⟩ := sample_sequence hν hi hj hb hs hd
  obtain ⟨g, hg⟩ := nonconflicting hν hi hb
    (W := fun a => sample P (f a)) (fun a => sample_le hν hi hs _) h
  let u := fun i => f (g i) i
  refine ⟨u, sample_le hν hi hs u, ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
  by_cases hij : i = j
  · subst j
    exact hf i (u i) x hxi y hyj hxy
  · have hy' : y ∈ sample P (f (g j)) := Set.mem_iUnion.mpr ⟨j, hyj⟩
    exact Set.disjoint_left.mp (hg i j hij) (Set.mem_iUnion.mpr ⟨i, hxi⟩)
      (.inr (Set.mem_iUnion.mpr ⟨⟨y, hy'⟩, hxy⟩))

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

noncomputable abbrev mu : Cardinal.{0} := ℵ_ ω
noncomputable abbrev level (n : ℕ) : Cardinal.{0} := ℵ_ (n : Ordinal)

theorem theta_eq : theta = Order.succ mu := (succ_aleph _).symm

theorem mu_infinite : ℵ₀ ≤ mu := aleph0_le_aleph _

theorem level_infinite (n : ℕ) : ℵ₀ ≤ level n := aleph0_le_aleph _

theorem level_mono : Monotone level := fun _ _ h =>
  aleph_le_aleph.mpr (Nat.cast_le.mpr h)

theorem level_lt_mu (n : ℕ) : level n < mu :=
  aleph_lt_aleph.mpr (natCast_lt_omega0 _)

theorem succ_level_lt (n : ℕ) : Order.succ (level n) < mu := by
  rw [level, succ_aleph, ← Nat.cast_succ]
  exact level_lt_mu _

theorem mu_le {c : Cardinal.{0}} (h : ∀ n, level n ≤ c) : mu ≤ c := by
  rw [mu, aleph_limit isSuccLimit_omega0]
  let _ : Nonempty (Set.Iio (ω : Ordinal.{0})) := ⟨⟨0, omega0_pos⟩⟩
  apply ciSup_le
  intro a
  obtain ⟨n, hn⟩ := lt_omega0.mp a.property
  rw [hn]
  exact h n

theorem exists_level {c : Cardinal.{0}} (h : c < mu) : ∃ n, c ≤ level n := by
  by_contra! hn
  exact h.not_ge (mu_le fun n => (hn n).le)

abbrev Slot := Σ n : ℕ, Pt (level n)

theorem slot_size : mu ≤ #Slot := by
  rw [mk_sigma]
  apply mu_le
  intro n
  exact (mk_ord_toType _).symm.trans_le (Cardinal.le_sum _ n)

def slots (n : ℕ) : Set Slot := {s | s.1 ≤ n}

theorem slots_le (n : ℕ) : #(slots n) ≤ level n := by
  let S := fun i : Set.Iic n => Set.range (fun x : Pt (level i.val) => (⟨i.val, x⟩ : Slot))
  have hsub : slots n ⊆ ⋃ i, S i := by
    rintro ⟨i, a⟩ hi
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, a, rfl⟩
  apply (mk_le_mk_of_subset hsub).trans
  have hi : #(Set.Iic n) ≤ level n :=
    (mk_set_le _).trans (mk_nat.trans_le (level_infinite _))
  apply bounded_union (level_infinite n) hi
  intro i
  exact mk_range_le.trans ((mk_ord_toType _).trans_le (level_mono i.property))

abbrev Task := Pt mu → Pt mu → Pt theta

def parts (u : Task) (i : Pt mu) := Set.range (u i)

theorem task_size (h : GCH) : #Task = theta := by
  have hpow : theta ^ mu = theta := by
    have he : theta = 2 ^ mu := h.aleph_succ ω
    rw [he, ← power_mul, mul_eq_self mu_infinite]
  rw [mk_arrow, mk_arrow]
  simp only [Cardinal.lift_id, mk_ord_toType, hpow]

structure Schedule where
  group : Pt theta → ℕ → Set Task
  size : ∀ b n, #(group b n) ≤ level n
  due : ∀ u, ∃ t : Pt theta, ∀ b, t < b → ∀ k : ℕ, ∃ n, k ≤ n ∧ u ∈ group b n

theorem schedule_exists (h : GCH) : Nonempty Schedule := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((task_size h).trans (mk_ord_toType theta).symm)
  have hs (b : Pt theta) : Nonempty (Set.Iio b ↪ Slot) := by
    have hlt := (initial_lt b).trans_eq theta_eq
    exact (Cardinal.le_def _ _).mp ((Order.lt_succ_iff.mp hlt).trans slot_size)
  let f (b) := Classical.choice (hs b)
  let G (b : Pt theta) (n : ℕ) :=
    {u : Task | ∃ h : e u < b, (f b ⟨e u, h⟩).1 ≤ n}
  refine ⟨G, ?_, ?_⟩
  · intro b n
    let g : G b n → slots n := fun u =>
      ⟨f b ⟨e u.val, u.property.choose⟩, u.property.choose_spec⟩
    refine (mk_le_of_injective (f := g) ?_).trans (slots_le n)
    intro u v huv
    have he := (f b).injective (congrArg Subtype.val huv)
    exact Subtype.ext (e.injective (congrArg Subtype.val he))
  · intro u
    refine ⟨e u, fun b hb k => ?_⟩
    exact ⟨max k (f b ⟨e u, hb⟩).1, le_max_left _ _, hb, le_max_right _ _⟩

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

abbrev Label := Pt theta

structure Eligible (n : ℕ) (b : Label) (R : Label → Set Label) (u : Task) : Prop where
  apart : Apart (parts u)
  size : ∀ i, #(parts u i) ≤ level n
  earlier : ∀ i, parts u i ⊆ Set.Iio b
  safe : ∀ i, Avoids R (parts u i)

def Serves (G : Schedule) (n : ℕ) (b : Label) (R : Label → Set Label)
    (T : Set Label) : Prop :=
  ∀ u ∈ G.group b n, Eligible n b R u → ∃ i, parts u i ⊆ T

theorem select_neighbours (G : Schedule) (n : ℕ) (b : Label) (R : Label → Set Label)
    (hr : ∀ a, #(R a) ≤ level n) :
    ∃ T : {S : Set Label // #S ≤ level n},
      T.val ⊆ Set.Iio b ∧ Avoids R T.val ∧ Serves G n b R T.val := by
  let D := {u | u ∈ G.group b n ∧ Eligible n b R u}
  have hd : #D ≤ level n :=
    (mk_le_mk_of_subset (show D ⊆ G.group b n from fun _ h => h.1)).trans (G.size b n)
  have hj : Order.succ (level n) < #(Pt mu) :=
    (succ_level_lt n).trans_eq (mk_ord_toType _).symm
  let P (u : D) := parts u.val
  obtain ⟨f, hs, hf⟩ := whole_pieces (level_infinite n) hd hj hr (P := P)
    (fun u => u.property.2.size) (fun u => u.property.2.apart) (fun u => u.property.2.safe)
  refine ⟨⟨sample P f, hs⟩, ?_, hf, ?_⟩
  · intro v hv
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hv
    exact u.property.2.earlier _ hu
  · intro u hu he
    let v : D := ⟨u, hu, he⟩
    exact ⟨f v, fun x hx => Set.mem_iUnion.mpr ⟨v, hx⟩⟩

structure Neighbours (G : Schedule) (n : ℕ) where
  R : Label → Set Label
  size : ∀ b, #(R b) ≤ level n
  earlier : ∀ b, R b ⊆ Set.Iio b
  safe : ∀ b, Avoids R (R b)
  serves : ∀ b, Serves G n b R (R b)

theorem neighbours_exist (G : Schedule) (n : ℕ) : Nonempty (Neighbours G n) := by
  let Small := {S : Set Label // #S ≤ level n}
  let prev (b : Label) (f : ∀ a, a < b → Small) (a : Label) :=
    if h : a < b then (f a h).val else ∅
  have hp (b : Label) (f : ∀ a, a < b → Small) (a) : #(prev b f a) ≤ level n := by
    unfold prev
    split
    · exact (f _ _).property
    · simp
  choose nextT hnext using fun b f => select_neighbours G n b (prev b f) (hp b f)
  let T := wellFounded_lt.fix (C := fun _ : Label => Small) nextT
  let R (b) := (T b).val
  let init (b) := prev b (fun a _ => T a)
  have earlier (b) : R b ⊆ Set.Iio b ∧ Avoids (init b) (R b) ∧ Serves G n b (init b) (R b) := by
    have e : T b = nextT b (fun a _ => T a) := WellFounded.fix_eq _ _ _
    unfold R
    rw [e]
    exact hnext b (fun a _ => T a)
  have agree (b a : Label) (ha : a ∈ Set.Iio b) : init b a = R a :=
    dif_pos (show a < b from ha)
  refine ⟨R, fun b => (T b).property, fun b => (earlier b).1, ?_, ?_⟩
  · intro b x hx y hy
    rw [← agree b y ((earlier b).1 hy)]
    exact (earlier b).2.1 x hx y hy
  · intro b u hu he
    apply (earlier b).2.2 u hu
    refine ⟨he.apart, he.size, he.earlier, ?_⟩
    intro i x hx y hy
    rw [agree b y (he.earlier i hy)]
    exact he.safe i x hx y hy

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

variable {G : Schedule} (N : ∀ n, Neighbours G n)

def linked (x y : Label) (n : ℕ) : Prop :=
  x ∈ (N n).R y ∨ y ∈ (N n).R x

noncomputable def firstLevel (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ n, P n then Nat.find h + 1 else 0

noncomputable def tag (x y : Label) : ℕ := firstLevel (linked N x y)

theorem tag_pos {x y : Label} {n : ℕ} (h : linked N x y n) : tag N x y ≠ 0 := by
  classical
  rw [tag, firstLevel, dif_pos (show ∃ m, linked N x y m from ⟨n, h⟩)]
  exact Nat.succ_ne_zero _

theorem tag_level {x y : Label} {t : ℕ} (ht : t ≠ 0) (h : tag N x y = t) :
    linked N x y (t - 1) := by
  classical
  unfold tag firstLevel at h
  split at h
  · rename_i h'
    rw [← h, Nat.add_sub_cancel]
    exact Nat.find_spec h'
  · exact (ht h.symm).elim

theorem linked_no_triangle {n : ℕ} {x y z : Label} (h₁ : linked N x y n)
    (h₂ : linked N x z n) (h₃ : linked N y z n) : False := by
  let R := (N n).R
  have lt (a b) (h : a ∈ R b) : a < b := (N n).earlier b h
  have bad (a b c) (h : a ∈ R c) (k : b ∈ R c) : a ∉ R b := (N n).safe c a h b k
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃
  · exact bad _ _ _ h₂ h₃ h₁
  · exact bad _ _ _ h₁ h₃ h₂
  · exact lt_asymm (lt _ _ h₁) ((lt _ _ h₃).trans (lt _ _ h₂))
  · exact bad _ _ _ h₃ h₁ h₂
  · exact bad _ _ _ h₃ h₂ h₁
  · exact lt_asymm (lt _ _ h₁) ((lt _ _ h₂).trans (lt _ _ h₃))
  · exact bad _ _ _ h₁ h₂ h₃
  · exact bad _ _ _ h₂ h₁ h₃

noncomputable def palette : Paint Label where
  edge := tag N
  loop x := by
    by_contra h
    have he := tag_level N h rfl
    rcases he with he | he <;> exact lt_irrefl x ((N _).earlier x he)
  symm x y := by
    have e : linked N x y = linked N y x := by
      funext n
      exact propext or_comm
    exact congrArg firstLevel e
  triangle _ _ _ _ ht h₁ h₂ h₃ :=
    linked_no_triangle N (tag_level N ht h₁) (tag_level N ht h₂) (tag_level N ht h₃)

theorem palette_free {S : Set Label} (h : (palette N).Free S) (n : ℕ) :
    Avoids (N n).R S :=
  fun x hx y hy he => tag_pos N (n := n) (.inl he) (h x hx y hy)

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

theorem mu_lt_theta : mu < theta := (Order.lt_succ _).trans_eq theta_eq.symm

theorem pt_nonempty {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) : Nonempty (Pt κ) := by
  apply mk_ne_zero_iff.mp
  rw [mk_ord_toType]
  exact (aleph0_pos.trans_le h).ne'

theorem enumerate_list {S : Set Label} (hne : S.Nonempty) (hle : #S ≤ mu) :
    ∃ u : Pt mu → Label, Set.range u = S := by
  let _ : Nonempty S := hne.to_subtype
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hle.trans_eq (mk_ord_toType mu).symm)
  refine ⟨fun i => (Function.invFun e i).val, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact Subtype.property _
  · intro hx
    obtain ⟨i, hi⟩ := Function.invFun_surjective e.injective (⟨x, hx⟩ : S)
    exact ⟨i, congrArg Subtype.val hi⟩

def HitsLists (p : Paint Label) : Prop :=
  ∀ F : Pt mu → Set Label, Apart F → (∀ i, (F i).Nonempty) →
    (∃ k, ∀ i, #(F i) ≤ level k) → (∀ i, p.Free (F i)) →
    ∃ t : Label, ∀ b, t < b → ∃ i, ∀ x ∈ F i, p.edge x b ≠ 0

theorem palette_hits {G : Schedule} (N : ∀ n, Neighbours G n) :
    HitsLists (palette N) := by
  rintro F hd hn ⟨k, hk⟩ hf
  have hle (i) := (hk i).trans (level_lt_mu k).le
  choose u hu using fun i => enumerate_list (hn i) (hle i)
  have he : parts u = F := funext hu
  obtain ⟨s, hs⟩ := G.due u
  have hsmall : #(⋃ i, F i) < theta :=
    (bounded_union mu_infinite (mk_ord_toType _).le F hle).trans_lt mu_lt_theta
  obtain ⟨a, ha⟩ := small_initial_segment theta_regular _ hsmall
  refine ⟨max a s, ?_⟩
  intro b hb
  obtain ⟨hab, hsb⟩ := max_lt_iff.mp hb
  obtain ⟨n, hkn, hnu⟩ := hs b hsb k
  have eligible : Eligible n b (N n).R u := by
    constructor
    · rwa [he]
    · rw [he]
      exact fun i => (hk i).trans (level_mono hkn)
    · rw [he]
      exact fun i x hx => (ha x (Set.mem_iUnion.mpr ⟨i, hx⟩)).trans hab
    · rw [he]
      exact fun i => palette_free N (hf i) n
  obtain ⟨i, hi⟩ := (N n).serves b u hnu eligible
  rw [he] at hi
  refine ⟨i, fun x hx => ?_⟩
  exact tag_pos N (n := n) (.inl (hi hx))

theorem hits_lists_of_gch (h : GCH) : ∃ p : Paint Label, HitsLists p := by
  obtain ⟨G⟩ := schedule_exists h
  let N := fun n => Classical.choice (neighbours_exist G n)
  exact ⟨palette N, palette_hits N⟩

end Erdos1218

end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

variable {p : Paint Label} {F : Label → Set Label}

def HitsPoints (p : Paint Label) : Prop :=
  ∀ f : Pt mu ↪ Label, ∃ t : Label, ∀ b, t < b → ∃ i, p.edge (f i) b ≠ 0

theorem HitsLists.points (hp : HitsLists p) : HitsPoints p := by
  intro f
  let S := fun i => ({f i} : Set Label)
  have hd : Apart S := by
    intro i j x hi hj
    exact f.injective ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj))
  have hs (i) : #(S i) ≤ level 0 := by
    rw [show S i = {f i} from rfl, mk_singleton]
    exact one_le_aleph0.trans (level_infinite _)
  have hf (i) : p.Free (S i) := by
    intro a ha b hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact p.loop _
  obtain ⟨t, ht⟩ := hp S hd (fun _ => Set.singleton_nonempty _) ⟨0, hs⟩ hf
  refine ⟨t, fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := ht b hb
  exact ⟨i, hi (f i) rfl⟩

theorem HitsPoints.thin (hp : HitsPoints p) : Thin p := by
  intro S hs
  by_contra! h
  have hle : #(Pt mu) ≤ #S := (mk_ord_toType mu).trans_le (mu_lt_theta.le.trans h)
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp hle
  let f := u.trans (Function.Embedding.subtype (· ∈ S))
  obtain ⟨t, ht⟩ := hp f
  have sub : S ⊆ Set.Iic t := by
    intro b hb
    change b ≤ t
    apply le_of_not_gt
    intro htb
    obtain ⟨i, hi⟩ := ht b htb
    exact hi (hs (f i) (u i).property b hb)
  exact (closed_initial_lt theta_regular.aleph0_le t).not_ge
    (h.trans (mk_le_mk_of_subset sub))

theorem Separated.apart (hs : Separated F) : Apart F := by
  intro i j x hxi hxj
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl x (hs h x hxi x hxj)).elim
  · exact h
  · exact (lt_irrefl x (hs h x hxj x hxi)).elim

theorem Apart.above (hd : Apart F) (t : Label) {B : Set Label} (hB : #B < theta) :
    ∃ i, i ∉ B ∧ ∀ x ∈ F i, t < x := by
  have hm := (hd.meets_le (Set.Iic t)).trans_lt (closed_initial_lt theta_regular.aleph0_le _)
  have h := (mk_union_le _ _).trans_lt (add_lt_of_lt theta_regular.aleph0_le hB hm)
  obtain ⟨i, hi⟩ := avoid_small (h.trans_eq (mk_ord_toType theta).symm)
  refine ⟨i, fun h => hi (.inl h), fun x hx => ?_⟩
  exact lt_of_not_ge fun h => hi (.inr ⟨x, hx, h⟩)

end Erdos1218
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

theorem slice_sets {U : Set Label} (h : #U ≤ mu) :
    ∃ T : ℕ → Set Label, Monotone T ∧ (∀ n, #(T n) ≤ level n) ∧ (⋃ n, T n) = U := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (h.trans slot_size)
  let T (n : ℕ) := (Subtype.val : U → Label) '' (e ⁻¹' slots n)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro m n hmn
    rintro x ⟨i, hi, rfl⟩
    exact ⟨i, (show (e i).1 ≤ m from hi).trans hmn, rfl⟩
  · intro n
    exact mk_image_le.trans ((mk_preimage_of_injective e _ e.injective).trans (slots_le n))
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, i, _, rfl⟩
      exact i.property
    · intro hx
      let i : U := ⟨x, hx⟩
      exact ⟨(e i).1, i, show (e i).1 ≤ (e i).1 from le_rfl, rfl⟩

end Erdos1218
end

section

open Cardinal Ordinal
namespace Erdos1218

variable {κ : Cardinal.{0}} {I : Type} [LinearOrder I] [WellFoundedLT I]

theorem close_sequence (hκ : κ.IsRegular) (hi : #I < κ) (f : Pt κ → Pt κ) :
    ∃ (u : I → Pt κ) (d : Pt κ), StrictMono u ∧ (∀ i, u i < d) ∧
      (∀ x, x < d → ∃ i, x ≤ u i) ∧ ∀ i j, i < j → f (u i) < u j := by
  have step (j : I) (g : ∀ i, i < j → Pt κ) :
      ∃ b, ∀ i (h : i < j), g i h < b ∧ f (g i h) < b := by
    let w : Set.Iio j → Pt κ := fun i => max (g i.val i.property) (f (g i.val i.property))
    obtain ⟨b, hb⟩ := small_initial_segment hκ (Set.range w)
      (mk_range_le.trans_lt ((mk_set_le _).trans_lt hi))
    exact ⟨b, fun i h => max_lt_iff.mp (hb (w ⟨i,h⟩) ⟨⟨i,h⟩, rfl⟩)⟩
  choose G hG using step
  let u := wellFounded_lt.fix (C := fun _ : I => Pt κ) G
  have grow (i j) (h : i < j) : u i < u j ∧ f (u i) < u j := by
    have e : u j = G j (fun k _ => u k) := WellFounded.fix_eq _ _ _
    rw [e]
    exact hG j (fun k _ => u k) i h
  let T := {d | ∀ i, u i < d}
  obtain ⟨t, ht⟩ := small_initial_segment hκ (Set.range u) (mk_range_le.trans_lt hi)
  have hT : T.Nonempty := ⟨t, fun i => ht _ ⟨i, rfl⟩⟩
  refine ⟨u, wellFounded_lt.min T hT, fun i j h => (grow i j h).1,
    wellFounded_lt.min_mem T hT, ?_, fun i j h => (grow i j h).2⟩
  intro x hx
  by_contra! hn
  exact wellFounded_lt.not_lt_min T (show x ∈ T from hn) hx

omit [WellFoundedLT I] in

theorem bound_below_cut {u : I → Pt κ} {d : Pt κ} (hu : StrictMono u)
    (hc : ∀ x, x < d → ∃ i, x ≤ u i) {A : Type} (ha : #A < Order.cof I)
    (w : A → Pt κ) (hw : ∀ a, w a < d) : ∃ j, ∀ a, w a < u j := by
  choose i hi using fun a => hc _ (hw a)
  obtain ⟨j, hj⟩ := above_image i ha
  exact ⟨j, fun a => (hi a).trans_lt (hu (hj a))⟩

end Erdos1218

end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

theorem level_succ (n : ℕ) : level (n + 1) = Order.succ (level n) := by
  rw [level, level, Nat.cast_succ, succ_aleph]

theorem reg_level_succ (n : ℕ) : (level (n + 1)).IsRegular := by
  rw [level_succ]
  exact isRegular_succ (level_infinite n)

end Erdos1218
end

section

open Cardinal Ordinal Combinatorics
namespace Erdos1218

variable {V : Type} [LinearOrder V] {B : Type}

def FourFree (R : V → V → V → Prop) : Prop :=
  ∀ ⦃x y z w⦄, x < y → y < z → z < w →
    R x y z → R x y w → R x z w → R y z w → False

def AvoidsRule (R : V → V → V → Prop) (H : Set V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ H → y ∈ H → z ∈ H → x < y → y < z → ¬ R x y z

variable (R : ℕ → V → V → V → Prop)

noncomputable def leastRule (x y z : V) : ℕ := by
  classical
  exact if h : ∃ n, R n x y z then Nat.find h + 1 else 0

omit [LinearOrder V] in
theorem leastRule_sound {x y z : V} {t : ℕ} (ht : t ≠ 0) (hc : leastRule R x y z = t) :
    R (t - 1) x y z := by
  classical
  unfold leastRule at hc
  split at hc
  · rename_i h
    rw [← hc, Nat.add_sub_cancel]
    exact Nat.find_spec h
  · exact (ht hc.symm).elim

theorem leastRule_safe (h : ∀ n, FourFree (R n)) : NoFour (leastRule R) := by
  intro x y z w t hxy hyz hzw ht h₁ h₂ h₃ h₄
  exact h _ hxy hyz hzw (leastRule_sound R ht h₁) (leastRule_sound R ht h₂)
    (leastRule_sound R ht h₃) (leastRule_sound R ht h₄)

theorem leastRule_zero {H : Set V} (h : Homogeneous (leastRule R) H 0) (n : ℕ) :
    AvoidsRule (R n) H := by
  intro x y z hx hy hz hxy hyz hr
  have he := h hx hy hz hxy hyz
  rw [leastRule, dif_pos (show ∃ m, R m x y z from ⟨n,hr⟩)] at he
  exact Nat.succ_ne_zero _ he

theorem pair_with_rules {κ : Cardinal.{0}} (r s : Paint B) (q : V → V → B)
    (hsafe : ∀ n, FourFree (R n))
    (h : ∀ H : Set V, #H = κ → (∀ x ∈ H, r.Free (row q H x)) →
      (∀ z ∈ H, s.Free (col q H z)) → (∀ n, AvoidsRule (R n) H) → False) :
    ¬ cardinalPartitionRel (#V) 3 ω (targets κ 4) := by
  let c := test r s q
  let f := leastRule R
  apply refute (fun x y z => combine (c x y z) (f x y z))
  · intro x y z w t hxy hyz hzw ht h₁ h₂ h₃ h₄
    by_cases ho : t % 2 = 0
    · exact leastRule_safe R hsafe hxy hyz hzw (i := t / 2) (by omega)
        (combine_col h₁ ho) (combine_col h₂ ho) (combine_col h₃ ho) (combine_col h₄ ho)
    · have hx := combine_row h₁ ho
      exact test_noFour r s q hxy hyz hzw (i := t / 2) (hx.1 ▸ hx.2) hx.1 (combine_row h₂ ho).1
        (combine_row h₃ ho).1 (combine_row h₄ ho).1
  intro H hH h0
  have hc : Homogeneous c H 0 := fun _ _ _ hx hy hz hxy hyz =>
    (combine_zero.mp (h0 hx hy hz hxy hyz)).1
  have hf : Homogeneous f H 0 := fun _ _ _ hx hy hz hxy hyz =>
    (combine_zero.mp (h0 hx hy hz hxy hyz)).2
  exact h H hH (fun _ hx => row_free hc hx) (fun _ hz => col_free hc hz)
    (leastRule_zero R hf)

def broken (a : V → V → B) (x y z : V) : Prop :=
  a x y = a y z ∧ a x z ≠ a x y

theorem broken_safe (a : V → V → B) : FourFree (broken a) := by
  intro x y z w _ _ _ h₁ _ h₃ h₄
  exact h₁.2 (h₃.1.trans (h₁.1.trans h₄.1).symm)

theorem unbroken {a : V → V → B} {H : Set V} (h : AvoidsRule (broken a) H)
    {x y z} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) (hxy : x < y) (hyz : y < z)
    (he : a x y = a y z) : a x z = a x y :=
  by_contra fun hn => h hx hy hz hxy hyz ⟨he, hn⟩

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

noncomputable abbrev bigK : Cardinal.{0} := ℵ_ (ω_ (ω + 1))

theorem bigK_cof : bigK.ord.cof = theta := by
  rw [bigK, ord_aleph]
  exact cof_omega_omega_add_one

theorem bigK_big : theta < bigK := aleph_omega_add_one_lt

theorem bigK_strong (h : GCH) : bigK.IsStrongLimit := by
  have lim := isSuccLimit_omega (ω + 1 : Ordinal.{0})
  refine ⟨(aleph0_pos.trans_le (aleph0_le_aleph _)).ne', ?_⟩
  intro c hc
  have bound : ∃ a : Set.Iio (ω_ (ω + 1) : Ordinal.{0}), c ≤ ℵ_ a.val := by
    by_contra! hn
    let _ : Nonempty (Set.Iio (ω_ (ω + 1) : Ordinal.{0})) := ⟨⟨0, omega_pos _⟩⟩
    apply hc.not_ge
    rw [bigK, aleph_limit lim]
    exact ciSup_le fun a => (hn a).le
  obtain ⟨a, ha⟩ := bound
  refine (power_le_power_left (by norm_num : (2 : Cardinal.{0}) ≠ 0) ha).trans_lt ?_
  rw [h a.val]
  exact aleph_lt_aleph.mpr (lim.succ_lt a.property)

variable {κ : Cardinal.{0}} {A B : Type}

theorem map_small (hk : κ.IsStrongLimit) (ha : #A < κ) (hb : #B < κ) : #(A → B) < κ := by
  rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  apply (power_le_power_right (cantor #B).le).trans_lt
  rw [← power_mul]
  exact hk.isStrongPrelimit (mul_lt_of_lt hk.aleph0_le hb ha)

theorem large_bounded_fibre (hc : κ.ord.cof = theta) (hlt : theta < κ)
    (t : Pt κ) (f : Pt κ → B) (hb : #B < κ) {ρ : Cardinal.{0}} (hr : ρ < κ) :
    ∃ (S : Set (Pt κ)) (s : Pt κ) (b : B), ρ < #S ∧
      ∀ x ∈ S, t < x ∧ x ≤ s ∧ f x = b := by
  classical
  obtain ⟨u, hu⟩ := cofinal_map hc
  choose j hj using hu
  let c (x) : Set.Iic t ⊕ Label × B :=
    if h : x ≤ t then Sum.inl ⟨x,h⟩ else Sum.inr (j x, f x)
  have hκ := theta_regular.aleph0_le.trans hlt.le
  have hcode : #(Set.Iic t ⊕ Label × B) < κ := by
    rw [mk_sum, mk_prod]
    simp only [Cardinal.lift_id, mk_ord_toType]
    exact add_lt_of_lt hκ (closed_initial_lt hκ t) (mul_lt_of_lt hκ hlt hb)
  let v := max (max ρ theta) #(Set.Iic t ⊕ Label × B)
  have hv : v < κ := max_lt (max_lt hr hlt) hcode
  have hinf : ℵ₀ ≤ v := theta_regular.aleph0_le.trans
    ((le_max_right ρ _).trans (le_max_left _ _))
  obtain ⟨s, hs⟩ := large_fibre hinf c (le_max_right _ _)
    (hv.trans_eq (mk_ord_toType κ).symm)
  have hv' : ρ ≤ v := (le_max_left _ theta).trans (le_max_left _ _)
  rcases s with y | ⟨k, b⟩
  · have sub : {x | c x = Sum.inl y} ⊆ {y.val} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, c] at hx
      split at hx
      · exact (congrArg Subtype.val (Sum.inl.inj hx))
      · contradiction
    have hle := mk_le_mk_of_subset sub
    rw [mk_singleton] at hle
    exact (hs.not_ge (hle.trans (one_le_aleph0.trans hinf))).elim
  · refine ⟨_, u k, b, hv'.trans_lt hs, ?_⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, c] at hx
    split at hx
    · contradiction
    · rename_i hn
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj hx)
      exact ⟨lt_of_not_ge hn, h₁ ▸ hj x, h₂⟩

end Erdos1218

end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

abbrev Position := Pt bigK

end Erdos1218
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

abbrev Table := Label → Label → Label

end Erdos1218
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

def Late (T : Set Label) : Prop := ∀ b, ∃ k ∈ T, b < k

end Erdos1218
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

variable {V : Type} [LinearOrder V] {p : Paint Label} {q u : V → V → Label}

def observed (p : Paint Label) (q u : V → V → Label) (x y z : V) :=
  combine (test p p q x y z) (test p p u x y z)

theorem observed_safe (p : Paint Label) (q u : V → V → Label) : NoFour (observed p q u) := by
  intro x y z w t hxy hyz hzw ht h₁ h₂ h₃ h₄
  unfold observed at *
  by_cases he : t % 2 = 0
  · exact test_noFour p p u hxy hyz hzw (i := t / 2) (by omega)
      (combine_col h₁ he) (combine_col h₂ he) (combine_col h₃ he) (combine_col h₄ he)
  · obtain ⟨ha, hb⟩ := combine_row h₁ he
    exact test_noFour p p q hxy hyz hzw (i := t / 2) (ha ▸ hb)
      ha (combine_row h₂ he).1 (combine_row h₃ he).1 (combine_row h₄ he).1

abbrev TopPoint := Pt (Order.succ bigK)

end Erdos1218
end

section

open Cardinal Ordinal
namespace Erdos1218

variable {V : Type} [LinearOrder V]

structure Differences (d : V → V → Label) : Prop where
  short : ∀ ⦃x y z⦄, x < y → y < z → d x y < d y z → d x z = d x y
  long : ∀ ⦃x y z⦄, x < y → y < z → d y z < d x y → d x z = d y z
  high : ∀ t, ∃ ρ < bigK, ∀ S : Set V, ρ < #S →
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ t < d x y

theorem first_disagreement {A : Label → Type} (u : V → ∀ i, A i)
    (hu : Function.Injective u) :
    ∃ d : V → V → Label, ∀ x y, x < y →
      u x (d x y) ≠ u y (d x y) ∧ ∀ i, i < d x y → u x i = u y i := by
  classical
  obtain ⟨a⟩ := pt_nonempty theta_regular.aleph0_le
  have ne (x y) (h : x < y) : {i | u x i ≠ u y i}.Nonempty := by
    by_contra hn
    apply h.ne
    apply hu
    exact funext fun i => of_not_not fun hi => hn ⟨i,hi⟩
  let d (x y : V) : Label :=
    if h : x < y then wellFounded_lt.min _ (ne x y h) else a
  refine ⟨d, ?_⟩
  intro x y hxy
  have e : d x y = wellFounded_lt.min _ (ne x y hxy) := dif_pos hxy
  rw [e]
  exact ⟨wellFounded_lt.min_mem _ (ne x y hxy), fun i hi =>
    by_contra fun he => hi.not_ge (wellFounded_lt.min_le
      (show i ∈ {j | u x j ≠ u y j} from he))⟩

theorem differences_exist (h : GCH) :
    ∃ d : TopPoint → TopPoint → Label, Differences d := by
  classical
  obtain ⟨v, hv⟩ := cofinal_map bigK_cof
  have ht : #TopPoint ≤ #(Set Position) := by
    rw [mk_set, mk_ord_toType, mk_ord_toType, Order.succ_le_iff]
    exact cantor _
  obtain ⟨f⟩ := Cardinal.le_def _ _ |>.mp ht
  let u (x : TopPoint) (i : Label) : Set (Set.Iic (v i)) := {a | a.val ∈ f x}
  have hu : Function.Injective u := by
    intro x y hxy
    apply f.injective
    ext a
    obtain ⟨i, hi⟩ := hv a
    change (⟨a, hi⟩ : Set.Iic (v i)) ∈ u x i ↔ (⟨a, hi⟩ : Set.Iic (v i)) ∈ u y i
    rw [hxy]
  obtain ⟨d, hd⟩ := first_disagreement u hu
  have eq (x y z) (hxy : x < y) (hyz : y < z) (hed : d x y ≠ d y z) :
      d x z = min (d x y) (d y z) := by
    have h₁ := hd x y hxy
    have h₂ := hd y z hyz
    have h₃ := hd x z (hxy.trans hyz)
    apply le_antisymm
    · by_contra! hn
      rcases hed.lt_or_gt with hl | hl
      · rw [min_eq_left hl.le] at hn
        exact h₁.1 ((h₃.2 _ hn).trans (h₂.2 _ hl).symm)
      · rw [min_eq_right hl.le] at hn
        exact h₂.1 ((h₁.2 _ hl).symm.trans (h₃.2 _ hn))
    · by_contra! hn
      obtain ⟨hl,hr⟩ := lt_min_iff.mp hn
      exact h₃.1 ((h₁.2 _ hl).trans (h₂.2 _ hr))
  refine ⟨d, fun x y z hxy hyz he => (eq x y z hxy hyz he.ne).trans (min_eq_left he.le),
    fun x y z hxy hyz he => (eq x y z hxy hyz he.ne').trans (min_eq_right he.le), ?_⟩
  intro t
  have hsmall : #(Set.Iic t) < Order.cof Position := by
    rw [cof_toType, bigK_cof]
    exact closed_initial_lt theta_regular.aleph0_le _
  obtain ⟨b,hb⟩ := above_image (fun i : Set.Iic t => v i.val) hsmall
  refine ⟨#(Set (Set.Iio b)), ?_, ?_⟩
  · rw [mk_set]
    exact (bigK_strong h).isStrongPrelimit (initial_lt b)
  intro S hs
  let g (x : S) : Set (Set.Iio b) := {a | a.val ∈ f x.val}
  by_contra! hn
  have sep (x y : S) (hxy : x < y) : g x ≠ g y := by
    intro he
    let i := d x.val y.val
    have hi : i ≤ t := hn x x.property y y.property hxy
    apply (hd x y hxy).1
    ext a
    have ha : a.val < b := a.property.trans_lt (hb ⟨i,hi⟩)
    change (⟨a.val, ha⟩ : Set.Iio b) ∈ g x ↔ (⟨a.val, ha⟩ : Set.Iio b) ∈ g y
    rw [he]
  apply hs.not_ge
  exact mk_le_of_injective (f := g) fun x y hxy =>
    le_antisymm (le_of_not_gt fun h => sep y x h hxy.symm) (le_of_not_gt fun h => sep x y h hxy)

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

variable {V : Type} [LinearOrder V] {e : Position → V}
  {H : Set V} {p : Paint Label} {d : V → V → Label}

theorem position_bound {I : Type} (f : I → Position) (hs : #I < theta) :
    ∃ z, ∀ i, f i < z := by
  apply above_image
  rwa [cof_toType, bigK_cof]

theorem position_later (x : Position) : ∃ z, x < z := by
  obtain ⟨z,hz⟩ := position_bound (fun _ : Unit => x) (by simpa using theta_regular.nat_lt 1)
  exact ⟨z, hz ()⟩

def Steady (d : V → V → Label) (e : Position → V) (a : Label) (t : Position) : Prop :=
  ∀ x, t < x → ∃ y, x < y ∧ ∀ z, y ≤ z → d (e x) (e z) = a

theorem Differences.min_of_unbroken (hd : Differences d) (he : StrictMono e)
    (hh : ∀ x, e x ∈ H) (hn : AvoidsRule (broken d) H)
    {x y z} (hxy : x < y) (hyz : y < z) :
    d (e x) (e z) = min (d (e x) (e y)) (d (e y) (e z)) := by
  rcases lt_trichotomy (d (e x) (e y)) (d (e y) (e z)) with h | h | h
  · exact (hd.short (he hxy) (he hyz) h).trans (min_eq_left h.le).symm
  · exact (unbroken hn (hh _) (hh _) (hh _) (he hxy) (he hyz) h).trans (min_eq_left h.le).symm
  · exact (hd.long (he hxy) (he hyz) h).trans (min_eq_right h.le).symm

theorem Differences.steady (hd : Differences d) (he : StrictMono e)
    (hh : ∀ x, e x ∈ H) (hn : AvoidsRule (broken d) H)
    (ht : Thin p) (hc : ∀ z ∈ H, p.Free (col d H z)) :
    ∃ a t, Steady d e a t := by
  classical
  let S (x : Position) := {a | ∃ y, x < y ∧ d (e x) (e y) = a}
  have ne (x) : (S x).Nonempty := by
    obtain ⟨y,h⟩ := position_later x
    exact ⟨_, y, h, rfl⟩
  let f (x : Position) := wellFounded_lt.min _ (ne x)
  have att (x) : ∃ y, x < y ∧ d (e x) (e y) = f x :=
    wellFounded_lt.min_mem _ (ne x)
  choose u hu hv using att
  have tail (x z) (hxz : u x ≤ z) : d (e x) (e z) = f x := by
    rcases hxz.eq_or_lt with eq | h
    · subst z
      exact hv _
    apply le_antisymm
    · rw [hd.min_of_unbroken he hh hn (hu x) h, hv]
      exact min_le_left _ _
    · exact wellFounded_lt.min_le (show d (e x) (e z) ∈ S x from
        ⟨z,(hu x).trans h,rfl⟩)
  have member (x z) (h : u x ≤ z) : f x ∈ col d H (e z) :=
    ⟨_, ⟨hh x,he ((hu x).trans_le h)⟩,tail x z h⟩
  have fr : p.Free (Set.range f) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hc _ (hh (max (u x) (u y))) _ (member x _ (le_max_left _ _))
      _ (member y _ (le_max_right _ _))
  have mono : Monotone f := by
    intro x y h
    rcases h.eq_or_lt with h | h
    · exact h ▸ le_rfl
    let z := max (u x) (u y)
    have xl : u x ≤ z := le_max_left _ _
    have yl : u y ≤ z := le_max_right _ _
    rw [← tail x _ xl, ← tail y _ yl, hd.min_of_unbroken he hh hn h ((hu y).trans_le yl)]
    exact min_le_right _ _
  choose rep hr using fun a : Set.range f => a.property
  obtain ⟨t,ht⟩ := position_bound rep (ht _ fr)
  refine ⟨f t,t, fun x hx => ⟨u x,hu x,fun z hz => (tail x z hz).trans ?_⟩⟩
  exact le_antisymm ((hr ⟨f x,x,rfl⟩).symm.trans_le (mono (ht _).le)) (mono hx.le)

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

variable {V : Type} [LinearOrder V] {e : Position → V}
  {H : Set V} {p : Paint Label} {d q : V → V → Label}

theorem Differences.high_after (hd : Differences d) (he : StrictMono e)
    (t : Position) (b : Label) :
    ∃ y z, t < y ∧ y < z ∧ b < d (e y) (e z) := by
  obtain ⟨ρ,hρ,hh⟩ := hd.high b
  obtain ⟨S,_,_,hs,ht⟩ := large_bounded_fibre bigK_cof bigK_big t
    (fun _ => b) ((mk_ord_toType _).trans_lt bigK_big) hρ
  obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,_,rfl⟩,hyz,hb⟩ :=
    hh (e '' S) (hs.trans_eq (mk_image_eq he.injective).symm)
  exact ⟨y,z,(ht y hy).1,he.lt_iff_lt.mp hyz,hb⟩

theorem Differences.high_pairs (hd : Differences d) (he : StrictMono e) :
    ∃ y z : Label → Position, (∀ j, y j < z j ∧ j < d (e (y j)) (e (z j))) ∧
      ∀ t : Position, ∃ b, ∀ j, b < j → t < y j := by
  obtain ⟨u,hu⟩ := cofinal_map bigK_cof
  have aux (j : Label) : ∃ t : Position, ∀ i ≤ j, u i < t := by
    obtain ⟨t,ht⟩ := position_bound (fun i : Set.Iic j => u i.val)
      (closed_initial_lt theta_regular.aleph0_le _)
    exact ⟨t, fun i hi => ht ⟨i,hi⟩⟩
  choose t ht using aux
  choose y z hy hz using fun j => hd.high_after he (t j) j
  refine ⟨y,z,hz,fun a => ?_⟩
  obtain ⟨b,hb⟩ := hu a
  exact ⟨b,fun j hj => (hb.trans_lt (ht j b hj.le)).trans (hy j)⟩

def sectionAt (q : V → V → Label) (e : Position → V)
    (z : Label → Position) (x : Position) :=
  {a | ∃ j, x < z j ∧ q (e x) (e (z j)) = a}

theorem separated_sections (hq : Capacity bigK q) (he : StrictMono e)
    (hh : ∀ x, e x ∈ H) (hp : Thin p) (hr : ∀ x ∈ H, p.Free (row q H x))
    (z : Label → Position) (t : Position) :
    ∃ x : Label → Position, (∀ i, t < x i) ∧
      Separated (fun i => sectionAt q e z (x i)) ∧
      ∀ i, p.Free (sectionAt q e z (x i)) := by
  let L := fun x : Set.Ioi t => sectionAt q e z x.val
  have free (x) : p.Free (L x) := by
    have sub : L x ⊆ row q H (e x.val) := by
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨_,⟨hh _,he hj⟩,rfl⟩
    exact fun _ ha _ hb => hr _ (hh _) _ (sub ha) _ (sub hb)
  have tail (b : Label) : ∃ x, ∀ a ∈ L x, b < a := by
    obtain ⟨ρ,hρ,hb⟩ := hq _ (closed_initial_lt theta_regular.aleph0_le b)
    let bad (j : Label) := {x | x < e (z j) ∧ q x (e (z j)) ∈ Set.Iic b}
    let _ : Nonempty Label := ⟨b⟩
    have hbad : #(⋃ j, bad j) < bigK := by
      apply (mk_iUnion_le bad).trans_lt
      rw [mk_ord_toType]
      exact mul_lt_of_lt (theta_regular.aleph0_le.trans bigK_big.le) bigK_big
        ((ciSup_le (fun j => hb (e (z j)) : ∀ j, #(bad j) ≤ ρ)).trans_lt hρ)
    obtain ⟨S,_,_,hs,ht⟩ := large_bounded_fibre bigK_cof bigK_big t
      (fun _ => b) ((mk_ord_toType _).trans_lt bigK_big) hbad
    by_contra! hn
    have sub : e '' S ⊆ ⋃ j, bad j := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨_,⟨j,hj,rfl⟩,ha⟩ := hn ⟨x,(ht x hx).1⟩
      exact Set.mem_iUnion.mpr ⟨j,he hj,ha⟩
    exact hs.not_ge ((mk_image_eq (s := S) he.injective).symm.trans_le
      (mk_le_mk_of_subset sub))
  obtain ⟨x,hx⟩ := separate theta_regular L (fun t => hp _ (free t)) tail
  exact ⟨fun i => (x i).val,fun i => (x i).property,hx,fun _ => free _⟩

end Erdos1218

end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

theorem late_all : Late Set.univ := by
  intro b
  obtain ⟨a, ha⟩ := small_initial_segment theta_regular ({b} : Set Label)
    (by simpa using theta_regular.nat_lt 1)
  exact ⟨a, Set.mem_univ _, ha b rfl⟩

end Erdos1218
end

section

open Cardinal Ordinal Combinatorics
namespace Erdos1218

structure GroupGraph where
  edge : Label → Label → Label → Label → ℕ
  up : ∀ ⦃a r b s⦄, edge a r b s ≠ 0 → a < b
  triangle : ∀ ⦃a r b s c t n⦄, n ≠ 0 →
    edge a r b s = n → edge a r c t = n → edge b s c t = n → False

variable {V : Type} [LinearOrder V] {d q : V → V → Label} {H : Set V}
  {p : Paint Label} {g : GroupGraph}

def GroupGraph.testAt (g : GroupGraph) (q d : V → V → Label) (x y z : V) :=
  g.edge (d x z) (q x z) (d y z) (q y z)

theorem GroupGraph.safe (g : GroupGraph) (q d : V → V → Label) :
    NoFour (g.testAt q d) := by
  intro x y z w n _ _ _ hn _ h₂ h₃ h₄
  exact g.triangle hn h₂ h₃ h₄

noncomputable def groupedTest (p : Paint Label) (g : GroupGraph) (q d : V → V → Label)
    (x y z : V) :=
  combine (observed p q d x y z)
    (combine (leastRule (fun _ => broken d) x y z) (g.testAt q d x y z))

theorem combine_safe {f k : V → V → V → ℕ} (hf : NoFour f) (hk : NoFour k) :
    NoFour (fun x y z => combine (f x y z) (k x y z)) := by
  intro x y z w n h₁ h₂ h₃ hn e₁ e₂ e₃ e₄
  by_cases he : n % 2 = 0
  · exact hk h₁ h₂ h₃ (i := n / 2) (by omega)
      (combine_col e₁ he) (combine_col e₂ he) (combine_col e₃ he) (combine_col e₄ he)
  · obtain ⟨ha,hb⟩ := combine_row e₁ he
    exact hf h₁ h₂ h₃ (i := n / 2) (ha ▸ hb)
      ha (combine_row e₂ he).1 (combine_row e₃ he).1 (combine_row e₄ he).1

theorem grouped_safe (p : Paint Label) (g : GroupGraph) (q d : V → V → Label) :
    NoFour (groupedTest p g q d) :=
  combine_safe (observed_safe p q d)
    (combine_safe (leastRule_safe (fun _ => broken d) (fun _ => broken_safe d)) (g.safe q d))

theorem grouped_zero (hz : Homogeneous (groupedTest p g q d) H 0) :
    Homogeneous (test p p q) H 0 ∧ Homogeneous (test p p d) H 0 ∧
    AvoidsRule (broken d) H ∧ Homogeneous (g.testAt q d) H 0 := by
  have sep {x y z} (hx : x ∈ H) (hy : y ∈ H) (hu : z ∈ H) (hxy : x < y) (hyz : y < z) :=
    combine_zero.mp (hz hx hy hu hxy hyz)
  refine ⟨fun _ _ _ x y z i j => (combine_zero.mp (sep x y z i j).1).1,
    fun _ _ _ x y z i j => (combine_zero.mp (sep x y z i j).1).2,
    leastRule_zero (fun _ => broken d) ?_ 0,
    fun _ _ _ x y z i j => (combine_zero.mp (sep x y z i j).2).2⟩
  exact fun _ _ _ x y z i j => (combine_zero.mp (sep x y z i j).2).1

structure Panel (p : Paint Label) (g : GroupGraph)
    (a : Label) (b s : Label → Label) (M : Table) (t : Label → Label) : Prop where
  high : ∀ j, j < b j
  sep : Separated fun i => M i '' Set.Ioi (t i)
  rows : ∀ i, p.Free (M i '' Set.Ioi (t i))
  cols : ∀ j, p.Free ((fun i => M i j) '' {i | t i < j})
  miss : ∀ i j, t i < j → g.edge a (M i j) (b j) (s j) = 0

theorem extract_panel [WellFoundedLT V] (hd : Differences d) (hq : Capacity bigK q)
    (hp : Thin p) (hH : #H = bigK) (hz : Homogeneous (groupedTest p g q d) H 0) :
    ∃ a b s M t, Panel p g a b s M t := by
  have ht : typeLT Position ≤ typeLT H := by
    rw [type_toType]
    exact (congrArg Cardinal.ord hH.symm).trans_le (ord_le_type _)
  obtain ⟨v⟩ := Ordinal.type_le_iff'.mp ht
  let e := fun x => (v x).val
  have he : StrictMono e := fun _ _ h => v.map_rel_iff.mpr h
  have hh (x) : e x ∈ H := (v x).property
  obtain ⟨h₁,h₂,hn,hg⟩ := grouped_zero hz
  obtain ⟨a,w,hw⟩ := hd.steady he hh hn hp (fun _ hu => col_free h₂ hu)
  obtain ⟨y,z,hyz,hy⟩ := hd.high_pairs he
  obtain ⟨x,hx,hs,hf⟩ :=
    separated_sections hq he hh hp (fun _ hu => row_free h₁ hu) z w
  choose u hu ha using fun i => hw _ (hx i)
  choose t ht using fun i => hy (u i)
  let b (j) := d (e (y j)) (e (z j))
  let s (j) := q (e (y j)) (e (z j))
  let M (i j) := q (e (x i)) (e (z j))
  have lt (i j) (h : t i < j) := (hu i).trans (ht i j h)
  have sub (i) : M i '' Set.Ioi (t i) ⊆ sectionAt q e z (x i) := by
    rintro _ ⟨j,h,rfl⟩
    exact ⟨j,(lt i j h).trans (hyz j).1,rfl⟩
  refine ⟨a,b,s,M,t,fun j => (hyz j).2, ?_, ?_, ?_, ?_⟩
  · exact fun i j hij _ hi _ hj => hs hij _ (sub i hi) _ (sub j hj)
  · exact fun i _ hi _ hj => hf i _ (sub i hi) _ (sub i hj)
  · intro j
    have incl : (fun i => M i j) '' {i | t i < j} ⊆ col q H (e (z j)) := by
      rintro _ ⟨i,h,rfl⟩
      exact ⟨_,⟨hh _,he ((lt i j h).trans (hyz j).1)⟩,rfl⟩
    exact fun _ hi _ hj => col_free h₁ (hh _) _ (incl hi) _ (incl hj)
  · intro i j h
    have h0 := hg (hh _) (hh _) (hh _) (he (lt i j h)) (he (hyz j).1)
    unfold GroupGraph.testAt at h0
    rw [ha i _ ((ht i j h).trans (hyz j).1).le] at h0
    exact h0

theorem erdos_1218_of_groups (h : GCH) {p : Paint Label} (hp : Thin p)
    (g : GroupGraph) (hn : ∀ a b s M t, ¬ Panel p g a b s M t) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  obtain ⟨d,hd⟩ := differences_exist h
  obtain ⟨q,hq⟩ := exists_matrix bigK_cof theta_regular.pos
  change ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets bigK 4)
  rw [← succ_aleph, ← mk_ord_toType (Order.succ bigK)]
  apply refute _ (grouped_safe p g q d)
  intro H hH hz
  obtain ⟨a,b,s,M,t,hm⟩ := extract_panel hd hq hp hH hz
  exact hn a b s M t hm

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

structure Roster where
  earlier : ℕ → Label → Set Label
  small : ∀ j c, #(earlier j c) ≤ level j
  below : ∀ j c, earlier j c ⊆ Set.Iio c
  ready : ∀ a c, a < c → ∃ m, ∀ j, m ≤ j → a ∈ earlier j c

def Roster.Transitive (L : Roster) :=
  ∀ j c, ∀ b ∈ L.earlier j c, L.earlier j b ⊆ L.earlier j c

theorem roster_exists : ∃ L : Roster, L.Transitive := by
  have aux (c : Label) := slice_sets (Order.lt_succ_iff.mp ((initial_lt c).trans_eq theta_eq))
  choose A hA ha he using aux
  let Small (j : ℕ) (c : Label) := {S : Set Label // S ⊆ Set.Iio c ∧ #S ≤ level j}
  have sub (c : Label) (j : ℕ) : A c j ⊆ Set.Iio c := by
    intro x hx
    rw [← he c]
    exact Set.mem_iUnion.mpr ⟨j,hx⟩
  let step (j : ℕ) (c : Label) (f : ∀ b, b < c → Small j b) : Small j c :=
    ⟨A c j ∪ ⋃ b : A c j, (f b (sub c j b.property)).val, by
      constructor
      · intro x hx
        rcases hx with hx | hx
        · exact sub c j hx
        obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
        have hbc : b.val < c := sub c j b.property
        exact lt_trans ((f b hbc).property.1 hb) hbc
      · apply (mk_union_le _ _).trans
        exact (add_le_add (ha c j)
          (bounded_union (level_infinite j) (ha c j) _
            (fun b => (f b (sub c j b.property)).property.2))).trans_eq
              (add_eq_self (level_infinite j))⟩
  let S := fun j => wellFounded_lt.fix (C := Small j) (step j)
  let U (j : ℕ) (c : Label) := (S j c).val
  have eq (j c) : U j c = A c j ∪ ⋃ b : A c j, U j b.val := by
    have e : S j c = step j c (fun b _ => S j b) := WellFounded.fix_eq _ _ c
    exact congrArg Subtype.val e
  have ready (a c) (h : a < c) : ∃ m, ∀ j, m ≤ j → a ∈ U j c := by
    have hv : a ∈ ⋃ j, A c j := by rwa [he]
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hv
    refine ⟨m, fun j hj => ?_⟩
    rw [eq]
    exact .inl (hA c hj hm)
  refine ⟨⟨U,fun j c => (S j c).property.2,fun j c => (S j c).property.1,ready⟩,?_⟩
  intro j
  change ∀ c, ∀ b ∈ U j c, U j b ⊆ U j c
  intro c
  refine (wellFounded_lt (α := Label)).induction
    (C := fun d : Label => ∀ b ∈ U j d, U j b ⊆ U j d) c ?_
  · intro c ih b hb x hx
    rw [eq] at hb ⊢
    right
    rcases hb with hb | hb
    · exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩,hx⟩
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hb
    have hdc : d.val < c := sub c j d.property
    exact Set.mem_iUnion.mpr ⟨d,ih d.val hdc _ hd hx⟩

end Erdos1218

end

section

open Cardinal Ordinal Combinatorics
namespace Erdos1218

def Windows (g : GroupGraph) : Prop :=
  ∀ (a : Label) (b s : Label → Label), (∀ j, j < b j) →
    ∃ l : Label, ∀ u, l ≤ u →
      Late {j | ∀ r ∈ Set.Icc l u, g.edge a r (b j) (s j) ≠ 0}

variable {p : Paint Label} {g : GroupGraph} {a : Label} {b s t : Label → Label} {M : Table}

theorem Panel.gaps (hp : Thin p) (h : Panel p g a b s M t) (l : Label) :
    ∃ u, l ≤ u ∧ ∃ k, ∀ j, k < j →
      ∃ r ∈ Set.Icc l u, g.edge a r (b j) (s j) = 0 := by
  obtain ⟨i,_,hi⟩ := h.sep.apart.above l (B := ∅) (by simpa using theta_regular.pos)
  obtain ⟨u,hu⟩ := small_initial_segment theta_regular _ (hp _ (h.rows i))
  have sub (j) (hj : t i < j) : M i j ∈ M i '' Set.Ioi (t i) := ⟨j,hj,rfl⟩
  obtain ⟨v,_,hv⟩ := late_all (t i)
  refine ⟨u, ((hi _ (sub v hv)).trans (hu _ (sub v hv))).le,t i,fun j hj =>
    ⟨M i j,?_,h.miss i j hj⟩⟩
  exact ⟨(hi _ (sub j hj)).le,(hu _ (sub j hj)).le⟩

theorem Windows.blocks (hw : Windows g) (hp : Thin p) :
    ¬ Panel p g a b s M t := by
  intro h
  obtain ⟨l,hl⟩ := hw a b s h.high
  obtain ⟨u,hu,k,hk⟩ := h.gaps hp l
  obtain ⟨j,hj,hkj⟩ := hl u hu k
  obtain ⟨r,hr,hm⟩ := hk j hkj
  exact hj r hr hm

theorem erdos_1218_of_windows (h : GCH) {g : GroupGraph} (hw : Windows g) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  obtain ⟨p,hp⟩ := hits_lists_of_gch h
  exact erdos_1218_of_groups h hp.points.thin g fun _ _ _ _ _ => hw.blocks hp.points.thin

end Erdos1218

end

section

open Cardinal Ordinal Combinatorics
namespace Erdos1218

def Lights (g : GroupGraph) (a b s l u : Label) :=
  ∀ r ∈ Set.Icc l u, g.edge a r b s ≠ 0

def Deadlines (g : GroupGraph) : Prop :=
  ∀ (a : Label) (u : Label → Label), (∀ l, l ≤ u l) →
    ∃ t : Label, ∀ b, t < b → ∀ s, ∃ l, l ≤ t ∧ Lights g a b s l (u l)

variable {g : GroupGraph}

theorem Windows.deadlines (h : Windows g) : Deadlines g := by
  intro a u hu
  by_contra! hn
  choose b hb s hs using hn
  obtain ⟨l,hl⟩ := h a b s hb
  obtain ⟨j,hj,hlj⟩ := hl (u l) (hu l) l
  exact hs j l hlj.le hj

theorem Deadlines.windows (h : Deadlines g) : Windows g := by
  intro a b s hb
  by_contra hn
  have fail (l) : ∃ u, l ≤ u ∧ ∃ k, ∀ j, k < j → ¬ Lights g a (b j) (s j) l u := by
    by_contra! hf
    apply hn
    refine ⟨l,fun u hu k => ?_⟩
    obtain ⟨j,hj,he⟩ := hf u hu k
    exact ⟨j,he,hj⟩
  choose u hu k hk using fail
  obtain ⟨t,ht⟩ := h a u hu
  obtain ⟨w,hw⟩ := small_initial_segment theta_regular (k '' Set.Iic t)
    (mk_image_le.trans_lt (closed_initial_lt theta_regular.aleph0_le _))
  let j := max w t
  obtain ⟨l,hl,he⟩ := ht (b j) ((le_max_right _ _).trans_lt (hb j)) (s j)
  exact hk l j ((hw _ ⟨l,hl,rfl⟩).trans_le (le_max_left _ _)) he

theorem windows_iff_deadlines : Windows g ↔ Deadlines g :=
  ⟨Windows.deadlines, Deadlines.windows⟩

theorem erdos_1218_of_deadlines (h : GCH) (hd : Deadlines g) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) :=
  erdos_1218_of_windows h hd.windows

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

abbrev Tag := Label → ℕ

def differsOn (w : Tag) (Y : Set Tag) (T : Set Label) : Prop :=
  ∀ r ∈ T, ∀ v ∈ Y, w r ≠ v r

def Separators (j : ℕ) (X : Set Tag) : Prop :=
  ∀ u : Label → Label, (∀ l, l ≤ u l) →
    ∃ t, ∀ Y ⊆ X, #Y ≤ level j →
      ∃ w ∈ X, ∃ l, l ≤ t ∧ differsOn w Y (Set.Icc l (u l))

def separableTask (j : ℕ) (X : Set Tag) (F : Task) : Prop :=
  ∀ Y ⊆ X, #Y ≤ level j → ∃ w ∈ X, ∃ i, differsOn w Y (parts F i)

theorem encode_prefix (u : Label → Label) (hu : ∀ l, l ≤ u l) (s : Label) :
    ∃ (F : Task) (v : Pt mu → Set.Iic s), Function.Surjective v ∧
      ∀ i, parts F i = Set.Icc (v i).val (u (v i).val) := by
  have hs := Order.lt_succ_iff.mp ((closed_initial_lt theta_regular.aleph0_le s).trans_eq
    theta_eq)
  obtain ⟨l,hl⟩ := enumerate_list (show (Set.Iic s).Nonempty from ⟨s,Set.mem_Iic.mpr le_rfl⟩) hs
  have hm (i) : l i ∈ Set.Iic s := by rw [← hl]; exact Set.mem_range_self _
  let v := fun i => (⟨l i,hm i⟩ : Set.Iic s)
  let I (i) := Set.Icc (l i) (u (l i))
  have hi (i) : #(I i) ≤ mu :=
    Order.lt_succ_iff.mp (((mk_le_mk_of_subset Set.Icc_subset_Iic_self).trans_lt
      (closed_initial_lt theta_regular.aleph0_le _)).trans_eq theta_eq)
  choose F hf using fun i => enumerate_list (show (I i).Nonempty from
    ⟨_,le_rfl,hu _⟩) (hi i)
  refine ⟨F,v,?_,hf⟩
  intro x
  have hx : x.val ∈ Set.range l := hl.ge x.property
  obtain ⟨i,he⟩ := hx
  exact ⟨i,Subtype.ext he⟩

theorem separator_task {X : ℕ → Set Tag} (h : ∀ j, Separators j (X j))
    {u : Label → Label} (hu : ∀ l, l ≤ u l) :
    ∃ (s : Label) (F : Task) (v : Pt mu → Label),
      (∀ i, v i ≤ s) ∧ (∀ i, parts F i = Set.Icc (v i) (u (v i))) ∧
        ∀ j, separableTask j (X j) F := by
  choose t ht using fun j => h j u hu
  obtain ⟨s,hs⟩ := above_image t (by
    rw [cof_toType,theta_regular.cof_ord,mk_nat]
    exact mu_infinite.trans_lt mu_lt_theta)
  obtain ⟨F,v,hv,he⟩ := encode_prefix u hu s
  refine ⟨s,F,fun i => (v i).val,fun i => (v i).property,he,fun j Y hy hY => ?_⟩
  obtain ⟨w,hw,l,hl,hd⟩ := ht j Y hy hY
  obtain ⟨i,hi⟩ := hv ⟨l,hl.trans (hs j).le⟩
  refine ⟨w,hw,i,?_⟩
  rw [he,hi]
  exact hd

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

def priorTags (L : Roster) (j : ℕ) (W : Label → Set Tag) (c : Label) :=
  ⋃ b : L.earlier j c, W b.val

structure Picks (L : Roster) (G : Schedule) (j : ℕ) (X : Set Tag) where
  tags : Label → Set Tag
  sub : ∀ c, tags c ⊆ X
  small : ∀ c, #(tags c) ≤ level j
  fresh : ∀ c F, F ∈ G.group c j → separableTask j X F →
    ∃ w ∈ tags c, ∃ i, differsOn w (priorTags L j tags c) (parts F i)

abbrev FewTags (j : ℕ) (X : Set Tag) :=
  {Y : Set Tag // Y ⊆ X ∧ #Y ≤ level j}

variable (L : Roster) (G : Schedule) (j : ℕ) (X : Set Tag)

theorem next_tags (c : Label) (W : Label → FewTags j X) :
    ∃ B : FewTags j X, ∀ F ∈ G.group c j, separableTask j X F →
      ∃ w ∈ B.val, ∃ i, differsOn w (priorTags L j (fun b => (W b).val) c) (parts F i) := by
  let D := {F | F ∈ G.group c j ∧ separableTask j X F}
  have hd : #D ≤ level j := (mk_le_mk_of_subset
    (show D ⊆ G.group c j from fun _ h => h.1)).trans (G.size _ _)
  let Y := priorTags L j (fun b => (W b).val) c
  have hy : Y ⊆ X := Set.iUnion_subset fun b => (W b.val).property.1
  have hY : #Y ≤ level j := bounded_union (level_infinite j) (L.small j c) _
    (fun b => (W b.val).property.2)
  choose w hw i hi using fun F : D => F.property.2 Y hy hY
  refine ⟨⟨Set.range w,Set.range_subset_iff.mpr hw,mk_range_le.trans hd⟩,?_⟩
  intro F hf hs
  let d : D := ⟨F,hf,hs⟩
  exact ⟨w d,Set.mem_range_self _,i d,hi d⟩

theorem picks_exist : Nonempty (Picks L G j X) := by
  let B := FewTags j X
  let prev (c : Label) (f : ∀ b, b < c → B) (b : Label) : B :=
    if h : b < c then f b h else ⟨∅,Set.empty_subset _,by simp⟩
  choose step ht using fun c f => next_tags L G j X c (prev c f)
  let S := wellFounded_lt.fix (C := fun _ : Label => B) step
  let W := fun c => (S c).val
  refine ⟨W,fun c => (S c).property.1,fun c => (S c).property.2,?_⟩
  intro c F hf hs
  have heq : S c = step c (fun b _ => S b) := WellFounded.fix_eq _ _ _
  obtain ⟨w,hw,i,hi⟩ := ht c (fun b _ => S b) F hf hs
  refine ⟨w,?_,i,fun r hr v hv => hi r hr v ?_⟩
  · unfold W
    rw [heq]
    exact hw
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hv
    refine Set.mem_iUnion.mpr ⟨b,?_⟩
    simpa only [prev,dif_pos (show b.val < c from L.below j c b.property)] using hb

end Erdos1218

end

section

open Cardinal Ordinal Combinatorics
namespace Erdos1218

variable {L : Roster} {G : Schedule} {X : ℕ → Set Tag} (P : ∀ j, Picks L G j (X j))

def tagged (a r c : Label) (v : ℕ) : Prop :=
  let j := (Nat.unpair v).1
  let k := (Nat.unpair v).2
  a ∈ L.earlier j c ∧ (∃ w ∈ (P j).tags c, w r = k) ∧
    ∀ w ∈ priorTags L j (P j).tags c, k ≠ w r

theorem tagged_sound {a r c : Label} {v : ℕ}
    (hv : v ≠ 0) (he : firstLevel (tagged P a r c) = v) :
    tagged P a r c (v-1) := by
  classical
  unfold firstLevel at he
  split at he
  · rename_i h
    rw [← he,Nat.add_sub_cancel]
    exact Nat.find_spec h
  · exact (hv he.symm).elim

noncomputable def tagGraph : GroupGraph where
  edge a r c _ := firstLevel (tagged P a r c)
  up _ _ _ _ h := L.below _ _ (tagged_sound P h rfl).1
  triangle a r b s c _ v hv h₁ h₂ h₃ := by
    have e₁ := tagged_sound P hv h₁
    have e₂ := tagged_sound P hv h₂
    have e₃ := tagged_sound P hv h₃
    obtain ⟨w,hw,he⟩ := e₁.2.1
    exact e₂.2.2 w (Set.mem_iUnion.mpr ⟨⟨b,e₃.1⟩,hw⟩) he.symm

theorem tagGraph.serves {a c : Label} {j : ℕ} {F : Task} (hf : separableTask j (X j) F)
    (ha : a ∈ L.earlier j c) (h : F ∈ G.group c j) :
    ∃ i, ∀ r ∈ parts F i, ∀ s, (tagGraph P).edge a r c s ≠ 0 := by
  classical
  obtain ⟨w,hw,i,hi⟩ := (P j).fresh c F h hf
  refine ⟨i,fun r hr s => ?_⟩
  have ex : ∃ v, tagged P a r c v := by
    refine ⟨Nat.pair j (w r),?_⟩
    rw [tagged,Nat.unpair_pair]
    exact ⟨ha,⟨w,hw,rfl⟩,hi r hr⟩
  change firstLevel (tagged P a r c) ≠ 0
  rw [firstLevel,dif_pos ex]
  exact Nat.succ_ne_zero _

theorem tagGraph.deadlines (h : ∀ j, Separators j (X j)) : Deadlines (tagGraph P) := by
  intro a u hu
  obtain ⟨s,F,l,hl,he,hF⟩ := separator_task h hu
  obtain ⟨w,hw⟩ := G.due F
  refine ⟨max s (max a w),fun c hc v => ?_⟩
  obtain ⟨hac,hwc⟩ := max_lt_iff.mp (max_lt_iff.mp hc).2
  obtain ⟨m,hm⟩ := L.ready a c hac
  obtain ⟨j,hj,hu'⟩ := hw c hwc m
  obtain ⟨i,hi⟩ := tagGraph.serves P (hF j) (hm j hj) hu'
  rw [he] at hi
  exact ⟨l i,(hl i).trans (le_max_left _ _),fun r hr => hi r hr v⟩

theorem erdos_1218_of_separators (h : GCH) (hs : ∀ j, Separators j (X j)) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  obtain ⟨L,_⟩ := roster_exists
  obtain ⟨G⟩ := schedule_exists h
  let P := fun j => Classical.choice (picks_exist L G j (X j))
  exact erdos_1218_of_deadlines h (tagGraph.deadlines P hs)

end Erdos1218

end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1218

def StationaryCuts (S : Set Label) :=
  ∀ u : Label → Label, Late {d ∈ S | ∀ l, l < d → u l < d}

def HighCut (j : ℕ) (d : Label) :=
  ∀ A : Set Label, #A ≤ level j → A ⊆ Set.Iio d →
    ∃ l, l < d ∧ A ⊆ Set.Iio l

theorem Late.sample {C : Set Label} (h : Late C) :
    ∃ B : Set Label, B ⊆ C ∧ #B = mu := by
  have hs : theta ≤ #C := by
    by_contra! hlt
    obtain ⟨s,hs⟩ := small_initial_segment theta_regular _ hlt
    obtain ⟨k,hk,hsk⟩ := h s
    exact lt_asymm hsk (hs k hk)
  obtain ⟨g⟩ := (Cardinal.le_def (Pt mu) C).mp
    ((mk_ord_toType _).trans_le (mu_lt_theta.le.trans hs))
  let v := fun i => (g i).val
  have hi : Function.Injective v := fun _ _ he => g.injective (Subtype.ext he)
  exact ⟨Set.range v,Set.range_subset_iff.mpr fun i => (g i).property,
    (mk_range_eq v hi).trans (mk_ord_toType _)⟩

end Erdos1218
end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

abbrev O := Ordinal.{0}
abbrev Fee := Label → O

noncomputable def unitCost (n : ℕ) : O := ω ^ (n : O)

theorem unitCost_pos (n : ℕ) : 0 < unitCost n := opow_pos _ omega0_pos

theorem cheap_add {x k : O} {n : ℕ} (hx : x < ω ^ k) (h : (n : O) < k) :
    x + unitCost n < ω ^ k := by
  obtain ⟨i,hi,m,hm⟩ := (lt_omega0_opow (zero_le.trans_lt h).ne').mp hx
  let v := max i (n : O)
  have hv : v < k := max_lt hi h
  have h₁ : x ≤ ω ^ v * (m : O) :=
    hm.le.trans (mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_left _ _)) _)
  have h₂ : unitCost n ≤ ω ^ v := opow_le_opow_right omega0_pos (le_max_right _ _)
  apply (add_le_add h₁ h₂).trans_lt
  rw [← mul_add_one]
  exact opow_mul_lt_opow (by simpa only [Nat.cast_succ] using natCast_lt_omega0 (m+1)) hv

theorem step_lt {x a k : O} {n : ℕ} (hx : x < a + ω ^ k) (h : (n : O) < k) :
    x + unitCost n < a + ω ^ k := by
  rcases le_total x a with hxa|hax
  · exact (add_le_add_left hxa _).trans_lt
      (add_lt_add_right ((opow_lt_opow_iff_right one_lt_omega0).mpr h) a)
  obtain ⟨y,rfl⟩ := exists_add_of_le hax
  rw [add_lt_add_iff_left] at hx
  rw [add_assoc,add_lt_add_iff_left]
  exact cheap_add hx h

abbrev Token := ((ω : O) ^ (ω : O)).ToType

theorem token_count : #Token = ℵ₀ := by
  rw [Token,mk_toType,card_omega0_opow omega0_ne_zero,card_omega0,max_self]

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

def part {I : Type} (S : Set Label) (p : Label → I) (i : I) :=
  {r ∈ S | p r = i}

inductive Built : Set Label → Fee → Prop
  | leaf {S : Set Label} {f : Fee} (hs : S.Subsingleton) : Built S f
  | node {S : Set Label} {f : Fee} (n : ℕ) (p : Label → Pt (level n)) (g : Fee)
      (hp : MonotoneOn p S) (child : ∀ i, Built (part S p i) g)
      (bound : ∀ r ∈ S, g r + unitCost n ≤ f r) : Built S f

variable {S T : Set Label} {f g : Fee} {k : O} {n : ℕ}

theorem Built.restrict (h : Built S f) (hs : T ⊆ S) (hg : ∀ r ∈ T, f r ≤ g r) :
    Built T g := by
  induction h generalizing T g with
  | leaf hu => exact .leaf (fun _ hx _ hy => hu (hs hx) (hs hy))
  | node n p v hp _ hb ih =>
    refine .node n p v (hp.mono hs) (fun i => ih i ?_ (fun _ _ => le_rfl)) ?_
    · exact fun _ h => ⟨hs h.1,h.2⟩
    exact fun r hr => (hb _ (hs hr)).trans (hg _ hr)

def Under (k : O) (g : Fee) (S : Set Label) :=
  ∃ f, Built S f ∧ ∀ r ∈ S, f r < g r + ω ^ k

theorem Built.under (h : Built S g) (k : O) : Under k g S :=
  ⟨g,h,fun _ _ => lt_add_of_pos_right _ (opow_pos k omega0_pos)⟩

theorem Under.mono (h : Under k g S) (hs : T ⊆ S) : Under k g T := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨f,hf.restrict hs (fun _ _ => le_rfl),fun _ hr => hh _ (hs hr)⟩

theorem Under.join (hn : (n : O) < k) (p : Label → Pt (level n)) (hp : MonotoneOn p S)
    (hs : ∀ i, Under k g (part S p i)) : Under k g S := by
  choose v hv hc using hs
  let f : Fee := fun r => v (p r) r
  have hchild (i) : Built (part S p i) f := by
    apply (hv i).restrict (Set.Subset.rfl)
    intro r hr
    exact le_of_eq (by simp [f,hr.2])
  refine ⟨fun r => f r + unitCost n,.node n p f hp hchild (fun _ _ => le_rfl),?_⟩
  exact fun r hr => step_lt (hc (p r) r ⟨hr,rfl⟩) hn

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

variable {S : Set Label} {g : Fee} {k : O} {n : ℕ}
  {I : Type} [LinearOrder I] {p : Label → I} {t : I}

theorem Under.split_last (hk : 0 < k) (hp : MonotoneOn p S)
    (ht : ∀ r ∈ S, p r ≤ t) (hl : Under k g {r ∈ S | p r < t})
    (hr : Under k g (part S p t)) : Under k g S := by
  obtain ⟨x⟩ := pt_nonempty (level_infinite 0)
  have reg : (level 0).IsRegular := by simpa [level] using isRegular_aleph0
  obtain ⟨y,hy⟩ := small_initial_segment reg _ (closed_initial_lt (level_infinite 0) x)
  have hxy : x < y := hy x (Set.mem_Iic.mpr le_rfl)
  let q := fun r => if p r < t then x else y
  have hq : MonotoneOn q S := by
    intro a ha b hb hab
    dsimp only [q]
    split_ifs with h h' h'
    · exact le_rfl
    · exact hxy.le
    · exact (h ((hp ha hb hab).trans_lt h')).elim
    · exact le_rfl
  refine Under.join (n := 0) (by simpa using hk) q hq (fun i => ?_)
  by_cases hix : i = x
  · apply hl.mono
    intro r h
    have he : q r = x := h.2.trans hix
    refine ⟨h.1,by_contra fun he' => ?_⟩
    exact hxy.ne' (by simpa [q,he'] using he)
  apply hr.mono
  intro r h
  refine ⟨h.1,(ht r h.1).eq_or_lt.resolve_right (fun he => hix ?_)⟩
  exact h.2.symm.trans (if_pos he)

theorem Under.below (hn : (n : O) < k) (hp : MonotoneOn p S)
    (ht : ∀ r ∈ S, p r < t) (hc : Order.cof (Set.Iio t) ≤ level n)
    (small : ∀ u, u < t → Under k g {r ∈ S | p r ≤ u}) :
    Under k g S := by
  classical
  obtain ⟨A,ha,hA⟩ := Order.exists_cof_eq (Set.Iio t)
  obtain ⟨e⟩ := (Cardinal.le_def A (Pt (level n))).mp
    (hA.trans_le (hc.trans_eq (mk_ord_toType _).symm))
  let U (r : Label) := {i | ∃ a : A, e a = i ∧ p r ≤ a.val.val}
  have nonempty (r) (hr : r ∈ S) : (U r).Nonempty := by
    obtain ⟨a,hmem,hle⟩ := ha ⟨p r,ht _ hr⟩
    exact ⟨e ⟨a,hmem⟩,⟨a,hmem⟩,rfl,hle⟩
  obtain ⟨v⟩ := pt_nonempty (level_infinite n)
  let q (r : Label) := if h : r ∈ S then wellFounded_lt.min (U r) (nonempty r h) else v
  have info (r) (hr : r ∈ S) : q r ∈ U r := by
    rw [show q r = _ from dif_pos hr]
    exact wellFounded_lt.min_mem _ _
  have mono : MonotoneOn q S := by
    intro a ha b hb hab
    rw [show q a = _ from dif_pos ha]
    obtain ⟨z,hz,h⟩ := info b hb
    exact wellFounded_lt.min_le (show q b ∈ U a from ⟨z,hz,(hp ha hb hab).trans h⟩)
  refine Under.join hn q mono (fun i => ?_)
  by_cases hi : (part S q i).Nonempty
  · obtain ⟨r,hr,hri⟩ := hi
    obtain ⟨a,he,_⟩ := info r hr
    apply (small _ a.val.property).mono
    intro z hz
    obtain ⟨b,hb,hle⟩ := info z hz.1
    have eq : b = a := e.injective ((hb.trans hz.2).trans (he.trans hri).symm)
    exact ⟨hz.1,eq ▸ hle⟩
  exact (Built.leaf (f := g) (show (part S q i).Subsingleton from
    fun a h _ _ => (hi ⟨a,h⟩).elim)).under k

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
  {p : Label → I} {g : Fee} {k : O} {t : I}

def SmallPrefixes (k : O) (t : I) : Prop :=
  ∀ u, u ≤ t → ∃ n : ℕ, (n : O) < k ∧ Order.cof (Set.Iio u) ≤ level n

theorem graft (hk : 0 < k) (hc : SmallPrefixes k t) :
    ∀ S : Set Label, MonotoneOn p S → (∀ r ∈ S, p r ≤ t) →
      (∀ i, Built (part S p i) g) → Under k g S := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro S hp ht child
    refine Under.split_last hk hp ht ?_ ((child t).under k)
    obtain ⟨n,hn,hu⟩ := hc t le_rfl
    let T := {r ∈ S | p r < t}
    have hT : T ⊆ S := fun _ h => h.1
    refine Under.below hn (hp.mono hT) (fun _ h => h.2) hu (fun u hut => ?_)
    have pre : SmallPrefixes k u := fun v hv => hc v (hv.trans hut.le)
    refine ih u hut pre _ (hp.mono (fun _ h => h.1.1)) (fun _ h => h.2) (fun i => ?_)
    exact (child i).restrict (fun _ h => ⟨h.1.1.1,h.2⟩) (fun _ _ => le_rfl)

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

theorem cof_size (I : Type) [LinearOrder I] [WellFoundedLT I] : Order.cof I ≤ #I := by
  rw [← cof_type]
  exact (Ordinal.cof_le_card _).trans_eq (card_type _)

theorem finite_prefix {n : ℕ} (t : Pt (level (n+1))) : SmallPrefixes (↑(n+1 : ℕ)) t := by
  intro u _
  refine ⟨n,Nat.cast_lt.mpr (Nat.lt_succ_self _),(cof_size _).trans ?_⟩
  exact Order.lt_succ_iff.mp ((initial_lt u).trans_eq (level_succ n))

theorem singular_mu : mu.ord.cof < mu := by
  rw [mu,ord_aleph,cof_omega isSuccLimit_omega0,cof_omega0]
  exact (level_infinite 0).trans_lt (level_lt_mu _)

theorem label_prefix (t : Label) : SmallPrefixes ω t := by
  intro u _
  have h : Order.cof (Set.Iio u) ≤ mu :=
    (cof_size _).trans (Order.lt_succ_iff.mp ((initial_lt u).trans_eq theta_eq))
  have hn : Order.cof (Set.Iio u) ≠ mu := by
    intro he
    have key := cof_ord_cof (typeLT (Set.Iio u))
    rw [cof_type,he] at key
    exact singular_mu.ne key
  obtain ⟨n,hn⟩ := exists_level (lt_of_le_of_ne h hn)
  exact ⟨n,natCast_lt_omega0 _,hn⟩

theorem initial_tree (d : Label) :
    ∃ f, Built (Set.Iio d) f ∧ ∀ r ∈ Set.Iio d, f r < ω ^ (ω : O) := by
  have h := graft (p := id) (g := fun _ => 0) omega0_pos (label_prefix d)
    (Set.Iio d) (monotone_id.monotoneOn _) (fun _ hr => (Set.mem_Iio.mp hr).le)
    (fun _ => Built.leaf (fun _ hx _ hy => hx.2.trans hy.2.symm))
  simpa only [Under,zero_add] using h

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218

theorem HighCut.after {j : ℕ} {d s : Label} (hd : HighCut j d) (hs : s < d) :
    ∃ r, s < r ∧ r < d := by
  have h : #({s} : Set Label) ≤ level j := by
    rw [mk_singleton]
    exact one_le_aleph0.trans (level_infinite _)
  obtain ⟨r,h1,h2⟩ := hd _ h (Set.singleton_subset_iff.mpr hs)
  exact ⟨r,h2 (Set.mem_singleton _),h1⟩

theorem high_stationary (j : ℕ) : StationaryCuts {d | HighCut j d} := by
  intro u b
  have bounded (x : Label) : ∃ v : Label, ∀ i : Set.Iic x, u i.val < v :=
    above_image _ (by
      rw [cof_toType,theta_regular.cof_ord]
      exact closed_initial_lt theta_regular.aleph0_le x)
  choose v hv using bounded
  let I := Pt (level (j+1))
  have hi : #I < theta := (mk_ord_toType _).trans_lt ((level_lt_mu _).trans mu_lt_theta)
  obtain ⟨w,d,hw,hd,hc,hu⟩ := close_sequence theta_regular hi (fun x => max b (v x))
  have next (i : I) : max b (v (w i)) < d := by
    obtain ⟨k,hk⟩ := small_initial_segment (reg_level_succ j) _
      (closed_initial_lt (level_infinite _) i)
    exact (hu i k (hk i (Set.mem_Iic.mpr le_rfl))).trans (hd k)
  obtain ⟨i⟩ := pt_nonempty (level_infinite (j+1))
  refine ⟨d,⟨?_,?_⟩,(le_max_left _ _).trans_lt (next i)⟩
  · intro A hA hsub
    have ha : #A < Order.cof I := by
      rw [cof_toType,(reg_level_succ j).cof_ord,level_succ]
      exact hA.trans_lt (Order.lt_succ _)
    obtain ⟨k,hk⟩ := bound_below_cut hw hc ha (fun a => a.val) (fun a => hsub a.property)
    exact ⟨w k,hd k,fun a ha => hk ⟨a,ha⟩⟩
  intro x hx
  obtain ⟨m,hm⟩ := hc x hx
  exact (hv (w m) ⟨x,hm⟩).trans ((le_max_right _ _).trans_lt (next m))

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218

variable {j : ℕ} {s d : Label}

theorem HighCut.bound {I : Type} (hd : HighCut j d) (hi : #I ≤ level j)
    (w : I → Label) (hw : ∀ i, w i < d) : ∃ t, t < d ∧ ∀ i, w i < t := by
  obtain ⟨t,ht,ht'⟩ := hd _ (mk_range_le.trans hi) (Set.range_subset_iff.mpr hw)
  exact ⟨t,ht,fun i => ht' (Set.mem_range_self i)⟩

theorem HighCut.constant {p : Label → Pt (level 0)} (hd : HighCut j d) (hs : s < d)
    (hp : MonotoneOn p (Set.Ioo s d)) :
    ∃ t, s ≤ t ∧ t < d ∧ ∃ i, ∀ r ∈ Set.Ioo t d, p r = i := by
  let A := p '' Set.Ioo s d
  have ha : #A ≤ level j := ((mk_set_le _).trans_eq (mk_ord_toType _)).trans
    (level_mono (Nat.zero_le j))
  have witness (i : A) : ∃ r ∈ Set.Ioo s d, p r = i.val := i.property
  choose w hw he using witness
  obtain ⟨b,hb,hb'⟩ := hd.bound ha w (fun i => (hw i).2)
  let t := max s b
  have ht : t < d := max_lt hs hb
  have mono (x y : Label) (hx : x ∈ Set.Ioo t d) (hy : y ∈ Set.Ioo t d) : p x ≤ p y := by
    let i : A := ⟨p x,x,⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩,rfl⟩
    have hi : p (w i) = p x := he i
    rw [← hi]
    exact hp (hw i) ⟨(le_max_left _ _).trans_lt hy.1,hy.2⟩
      ((hb' i).trans ((le_max_right _ _).trans_lt hy.1)).le
  obtain ⟨a,h₁,h₂⟩ := hd.after ht
  exact ⟨t,le_max_left _ _,ht,p a,fun r hr =>
    le_antisymm (mono r a hr ⟨h₁,h₂⟩) (mono a r ⟨h₁,h₂⟩ hr)⟩

end Erdos1218

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

variable {j : ℕ} {s d e : Label} {f : Fee}

theorem Built.cut (h : Built (Set.Ioo s e) f) (hd : HighCut j d) (hs : s < d) (he : d < e) :
    ∃ t, s ≤ t ∧ t < d ∧ ∃ v, Built (Set.Ioo t d) v ∧
      ∀ r ∈ Set.Ioo t d, v r < f r := by
  have sub : Set.Ioo s d ⊆ Set.Ioo s e := fun _ hr => ⟨hr.1,hr.2.trans he⟩
  cases h with
  | leaf hl =>
    obtain ⟨r,hr,hr'⟩ := hd.after hs
    exact (hr'.ne (hl (sub ⟨hr,hr'⟩) ⟨hs,he⟩)).elim
  | node n p g hp child hb =>
    cases n with
    | zero =>
      obtain ⟨t,hst,ht,i,hi⟩ := hd.constant hs (hp.mono sub)
      have sub' : Set.Ioo t d ⊆ Set.Ioo s e := fun r hr => sub ⟨hst.trans_lt hr.1,hr.2⟩
      refine ⟨t,hst,ht,g,(child i).restrict (fun r hr => ⟨sub' hr,hi r hr⟩)
        (fun _ _ => le_rfl),fun r hr => ?_⟩
      exact (lt_add_of_pos_right _ (unitCost_pos _)).trans_le (hb r (sub' hr))
    | succ m =>
      have hpos : (0 : O) < ↑(m+1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have hbnd (r) (hr : r ∈ Set.Ioo s d) : p r ≤ p d :=
        hp (sub hr) ⟨hs,he⟩ hr.2.le
      have hchild (i) : Built (part (Set.Ioo s d) p i) g :=
        (child i).restrict (fun _ hr => ⟨sub hr.1,hr.2⟩) (fun _ _ => le_rfl)
      obtain ⟨v,hv,hcost⟩ :=
        graft hpos (finite_prefix (p d)) _ (hp.mono sub) hbnd hchild
      exact ⟨s,le_rfl,hs,v,hv,fun r hr => (hcost r hr).trans_le (hb r (sub hr))⟩

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

def Priced (s e : Label) (f : Fee) : Prop :=
  Built (Set.Ioo s e) f ∧ ∀ r ∈ Set.Ioo s e, f r < ω ^ (ω : O)

variable {j : ℕ} {s t d e : Label} {f : Fee}

theorem priced_exists (s e : Label) : ∃ f, Priced s e f := by
  obtain ⟨v,hv,h⟩ := initial_tree e
  exact ⟨v,hv.restrict (fun _ hr => hr.2) (fun _ _ => le_rfl),fun _ hr => h _ hr.2⟩

theorem Priced.shorten (h : Priced s e f) (hst : s ≤ t) : Priced t e f := by
  have hs : Set.Ioo t e ⊆ Set.Ioo s e := fun _ hr => ⟨hst.trans_lt hr.1,hr.2⟩
  exact ⟨h.1.restrict hs (fun _ _ => le_rfl),fun _ hr => h.2 _ (hs hr)⟩

theorem Priced.reduce (h : Priced s e f) (hd : HighCut j d) (hne : e ≠ d) :
    ∃ t v, t < d ∧ Priced t d v ∧
      ∀ r ∈ Set.Ioo t d, r ∈ Set.Ioo s e → v r < f r := by
  rcases lt_or_gt_of_ne hne with he|he
  · obtain ⟨v,hv⟩ := priced_exists e d
    exact ⟨e,v,he,hv,fun _ hr hr' => (lt_asymm hr.1 hr'.2).elim⟩
  rcases lt_or_ge s d with hs|hs
  · obtain ⟨t,ht,htd,v,hv,hc⟩ := h.1.cut hd hs he
    refine ⟨t,v,htd,⟨hv,?_⟩,fun r hr _ => hc r hr⟩
    exact fun r hr => (hc r hr).trans (h.2 r ⟨ht.trans_lt hr.1,hr.2.trans he⟩)
  obtain ⟨t,ht,_⟩ := hd ∅ (by simp) (Set.empty_subset _)
  obtain ⟨v,hv⟩ := priced_exists t d
  exact ⟨t,v,ht,hv,fun _ hr hr' => (hr.2.not_ge (hs.trans hr'.1.le)).elim⟩

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

abbrev Index (j : ℕ) := Pt (level j)

variable {I : Type} {j : ℕ} {d : Label}

theorem together (hd : HighCut j d) (hi : #I ≤ level j)
    (s e : I → Label) (f : I → Fee) (h : ∀ i, Priced (s i) (e i) (f i))
    (hne : ∀ i, e i ≠ d) :
    ∃ t, ∃ v : Index j → Fee, t < d ∧ (∀ k, Priced t d (v k)) ∧
      ∀ r ∈ Set.Ioo t d, ∀ i, r ∈ Set.Ioo (s i) (e i) → ∃ k, v k r < f i r := by
  choose b w hb hw hc using fun i => (h i).reduce hd (hne i)
  obtain ⟨t,ht,hb'⟩ := hd.bound hi b hb
  obtain ⟨u,hu⟩ := priced_exists t d
  obtain ⟨a⟩ := (Cardinal.le_def I (Index j)).mp (hi.trans_eq (mk_ord_toType _).symm)
  let v := Function.extend a w (fun _ => u)
  have va (i : I) : v (a i) = w i := a.injective.extend_apply _ _ _
  refine ⟨t,v,ht,fun k => ?_,fun r hr i hr' => ⟨a i,?_⟩⟩
  · by_cases hk : ∃ i, a i = k
    · obtain ⟨i,rfl⟩ := hk
      rw [va]
      exact (hw i).shorten (hb' i).le
    · rw [show v k = u from Function.extend_apply' w (fun _ => u) k hk]
      exact hu
  rw [va]
  exact hc i r ⟨(hb' i).trans hr.1,hr.2⟩ hr'

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

theorem encoding_exists : Nonempty (Token ↪ ℕ) :=
  (Cardinal.le_def Token ℕ).mp (token_count.trans_le mk_nat.ge)

noncomputable def token {x : O} (h : x < ω ^ (ω : O)) : Token :=
  enum (α := Token) (· < ·) ⟨x,by rw [type_toType]; exact h⟩

theorem token_value {x : O} (h : x < ω ^ (ω : O)) :
    typein (α := Token) (· < ·) (token h) = x := by
  unfold token
  erw [typein_enum]

variable {j : ℕ} {s e : Label}

def Records (c : Token ↪ ℕ) (s e : Label) (v : Index j → Fee) (w : Tag) : Prop :=
  (∀ r ∈ Set.Ioo s e, ∃ (i : Index j) (a : Token), w r = c a + 1 ∧
    typein (α := Token) (· < ·) a = v i r ∧
    ∀ k, v i r ≤ v k r) ∧ (∀ r, r ∉ Set.Ioo s e → w r = 0)

theorem minimum (v : Index j → Fee) (r : Label) : ∃ i, ∀ k, v i r ≤ v k r := by
  let A := Set.range (fun i => v i r)
  have ha : A.Nonempty := Set.range_nonempty_iff_nonempty.mpr (pt_nonempty (level_infinite j))
  obtain ⟨i,hi⟩ := wellFounded_lt.min_mem A ha
  refine ⟨i,fun k => ?_⟩
  change v i r = _ at hi
  rw [hi]
  exact wellFounded_lt.min_le (show v k r ∈ A from ⟨k,rfl⟩)

theorem records_exist (c : Token ↪ ℕ) {v : Index j → Fee}
    (hv : ∀ k, Priced s e (v k)) : ∃ w, Records c s e v w := by
  choose i hi using minimum v
  let w (r : Label) := if hr : r ∈ Set.Ioo s e then
    c (token ((hv (i r)).2 r hr)) + 1 else 0
  refine ⟨w,⟨fun r hr => ?_,fun r hr => dif_neg hr⟩⟩
  exact ⟨i r,token ((hv (i r)).2 r hr),dif_pos hr,token_value _,hi r⟩

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

variable {j : ℕ} {s e t d r : Label} {c : Token ↪ ℕ} {x y : Tag}
  {u v : Index j → Fee}

def family (c : Token ↪ ℕ) (j : ℕ) : Set Tag :=
  {w | ∃ s e, ∃ f : Index j → Fee, s < e ∧ HighCut j e ∧
    (∀ i, Priced s e (f i)) ∧ Records c s e f w}

theorem Records.diff (hx : Records c t d v x) (hy : Records c s e u y)
    (hr : r ∈ Set.Ioo t d) (h : r ∈ Set.Ioo s e → ∀ i, ∃ k, v k r < u i r) :
    x r ≠ y r := by
  obtain ⟨k,a,ha,ha',hm⟩ := hx.1 r hr
  by_cases hs : r ∈ Set.Ioo s e
  · obtain ⟨i,b,hb,hb',_⟩ := hy.1 r hs
    obtain ⟨l,hl⟩ := h hs i
    intro eq
    have hab : a = b := c.injective (Nat.add_right_cancel (ha.symm.trans (eq.trans hb)))
    subst b
    exact ((hm l).trans_lt hl).ne (ha'.symm.trans hb')
  rw [ha,hy.2 r hs]
  exact Nat.succ_ne_zero _

theorem separate_at {Y : Set Tag} (hY : #Y ≤ level j)
    (s e : Y → Label) (f : Y → Index j → Fee)
    (hf : ∀ y i, Priced (s y) (e y) (f y i))
    (hy : ∀ y : Y, Records c (s y) (e y) (f y) y.val)
    (hd : HighCut j d) (hne : ∀ y, e y ≠ d) :
    ∃ t w, t < d ∧ w ∈ family c j ∧ differsOn w Y (Set.Ioo t d) := by
  have hi : #(Y × Index j) ≤ level j := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (mul_le_mul_left hY _).trans_eq (mul_eq_self (level_infinite _))
  obtain ⟨t,v,ht,hv,hc⟩ := together hd hi (fun z => s z.1) (fun z => e z.1)
    (fun z => f z.1 z.2) (fun z => hf z.1 z.2) (fun z => hne z.1)
  obtain ⟨w,hw⟩ := records_exist c hv
  refine ⟨t,w,ht,⟨t,d,v,ht,hd,hv,hw⟩,fun r hr y h => ?_⟩
  exact hw.diff (hy ⟨y,h⟩) hr (fun hmem i => hc r hr (⟨y,h⟩,i) hmem)

end Erdos1218.CostTree

end

section

open Cardinal Ordinal
namespace Erdos1218.CostTree

theorem separates (c : Token ↪ ℕ) (j : ℕ) : Separators j (family c j) := by
  intro u _
  obtain ⟨B,hB,hb⟩ := (high_stationary j u).sample
  obtain ⟨z,hz⟩ := small_initial_segment theta_regular B (hb.trans_lt mu_lt_theta)
  refine ⟨z,fun Y hy hY => ?_⟩
  have reps (y : Y) : ∃ s e, ∃ f : Index j → Fee, s < e ∧ HighCut j e ∧
      (∀ i, Priced s e (f i)) ∧ Records c s e f y.val := hy y.property
  choose s e f _ _ hf hw using reps
  have ex : ∃ d ∈ B, d ∉ Set.range e := by
    by_contra! hm
    exact (level_lt_mu j).not_ge (hb.symm.trans_le
      ((mk_le_mk_of_subset (show B ⊆ Set.range e from fun _ h => hm _ h)).trans
        (mk_range_le.trans hY)))
  obtain ⟨d,hd,hne⟩ := ex
  obtain ⟨hc,hu⟩ := hB hd
  obtain ⟨t,w,ht,hw',hdif⟩ := separate_at hY s e f hf hw hc
    (fun y he => hne ⟨y,he⟩)
  obtain ⟨l,hl,hld⟩ := hc.after ht
  refine ⟨w,hw',l,(hld.trans (hz d hd)).le,fun r hr => ?_⟩
  exact hdif r ⟨hl.trans_le hr.1,hr.2.trans_lt (hu l hld)⟩

end Erdos1218.CostTree

end

namespace Erdos1218

theorem erdos_1218 :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  intro h
  obtain ⟨c⟩ := CostTree.encoding_exists
  exact erdos_1218_of_separators (X := CostTree.family c) h (CostTree.separates c)

end Erdos1218

section Bridge
open Cardinal Ordinal
namespace Erdos1218

theorem index_surj (i : (ω : Ordinal.{0}).ToType) : ∃ n : ℕ, index n = i := by
  have h := typein_lt_type (α := (ω : Ordinal.{0}).ToType) (· < ·) i
  rw [type_toType] at h
  obtain ⟨n, hn⟩ := lt_omega0.mp h
  refine ⟨n, (typein (α := (ω : Ordinal.{0}).ToType) (· < ·)).injective ?_⟩
  rw [index_rank]
  exact hn.symm

theorem finite_colouring {κ κ₀ : Cardinal.{0}}
    (h : ¬ Combinatorics.cardinalPartitionRel κ 3 ω (targets κ₀ 4))
    (V : Type) (hV : #V = κ) :
    ∃ c : Finset V → ℕ,
      (∀ s : Set V, #s = κ₀ → ¬ OMA.S_erdos_1218.Homogeneous c s 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ t : Finset V, t.card = 4 →
        ¬ OMA.S_erdos_1218.Homogeneous c (↑t) k) := by
  classical
  unfold Combinatorics.cardinalPartitionRel at h
  push Not at h
  obtain ⟨A, hA, col, hcol⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp (hV.trans hA.symm)
  choose num hnum using index_surj
  let c : Finset V → ℕ := fun t =>
    if ht : (t.map e.toEmbedding).card = 3 then num (col ⟨t.map e.toEmbedding, ht⟩) else 0
  have key : ∀ (s : Set V) (i : ℕ), #s = targets κ₀ 4 (index i) →
      ¬ OMA.S_erdos_1218.Homogeneous c s i := by
    intro s i hs hh
    obtain ⟨u, hu, hus, hne⟩ := hcol (index i) (e '' s) ((mk_image_eq e.injective).trans hs)
    apply hne
    have hmap : (u.map e.symm.toEmbedding).map e.toEmbedding = u := by
      ext x; simp
    have hsub : (↑(u.map e.symm.toEmbedding) : Set V) ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨z, hz, hzy⟩ := hus hy
      have : e.symm y = z := by rw [← hzy, Equiv.symm_apply_apply]
      simpa [this] using hz
    have hc := hh (u.map e.symm.toEmbedding) hsub (by simpa using hu)
    have hv : c (u.map e.symm.toEmbedding) = num (col ⟨u, hu⟩) := by
      simp only [c, hmap, hu, dif_pos]
    rw [← hnum (col ⟨u, hu⟩), ← hv, hc]
  refine ⟨c, fun s hs => key s 0 ?_, fun k hk t ht => key (↑t) k ?_⟩
  · rw [index_target, if_pos rfl, hs]
  · rw [index_target, if_neg (by omega)]
    simp [ht]

end Erdos1218

theorem bridge : type_of% @OMA.S_erdos_1218.main := by
  intro hG V hV
  have hβ : OMA.S_erdos_1218.β = ω_ (ω + 1) := ord_aleph (ω + 1)
  have hs : aleph (Order.succ OMA.S_erdos_1218.β) = ℵ_ (ω_ (ω + 1) + 1) := by
    rw [hβ, Order.succ_eq_add_one]
  have h := Erdos1218.finite_colouring (Erdos1218.erdos_1218 hG) V (hV.trans hs)
  rw [hβ]
  exact h

end Bridge

end OMA.P_erdos_1218

theorem OMA.solution : type_of% @OMA.S_erdos_1218.main :=
  OMA.P_erdos_1218.bridge
