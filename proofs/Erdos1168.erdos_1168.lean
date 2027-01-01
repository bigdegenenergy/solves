import FormalConjectures.ErdosProblems.«1168»
-- Source: https://github.com/tokengr1nder/Erdos1168/tree/b4d96b6b55bfcd3bbf798eb72dad67c7bd564210
-- Credit: tokengr1nder (tokengr1nder/Erdos1168), licence Apache-2.0
-- The mathematics and the Lean proof are by the author of that repository (Tokengrinder); see its CREDITS.md for the earlier work it uses.
-- Portions: Copyright 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0,
-- https://www.apache.org/licenses/LICENSE-2.0 (on an AS IS basis, without warranties or conditions of any kind).
-- Changes in this file: comments and catalogue tags removed, wrapped in one namespace, the variant and the tests omitted, and the final line added.

namespace OMA.P_Erdos1168_erdos_1168

section
open Cardinal Ordinal
namespace Erdos1168.Base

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

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base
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

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base

noncomputable abbrev theta : Cardinal.{0} := ℵ_ (ω + 1)

theorem theta_regular : theta.IsRegular := by
  rw [theta, ← succ_aleph]
  exact isRegular_succ (aleph0_le_aleph _)

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base
variable {A B I V : Type} {ν : Cardinal.{0}}

theorem bounded_union (hν : ℵ₀ ≤ ν) (hI : #I ≤ ν)
    (S : I → Set V) (hS : ∀ i, #(S i) ≤ ν) : #(⋃ i, S i) ≤ ν := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    exact (mk_iUnion_le S).trans ((mul_le_mul' hI (ciSup_le hS)).trans_eq (mul_eq_self hν))

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

noncomputable abbrev mu : Cardinal.{0} := ℵ_ ω

noncomputable abbrev level (n : ℕ) : Cardinal.{0} := ℵ_ (n : Ordinal)

theorem theta_eq : theta = Order.succ mu := (succ_aleph _).symm

theorem mu_infinite : ℵ₀ ≤ mu := aleph0_le_aleph _

theorem level_infinite (n : ℕ) : ℵ₀ ≤ level n := aleph0_le_aleph _

theorem level_mono : Monotone level := fun _ _ h =>
  aleph_le_aleph.mpr (Nat.cast_le.mpr h)

theorem level_lt_mu (n : ℕ) : level n < mu :=
  aleph_lt_aleph.mpr (natCast_lt_omega0 _)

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

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

abbrev Label := Pt theta

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

theorem mu_lt_theta : mu < theta := (Order.lt_succ _).trans_eq theta_eq.symm

theorem pt_nonempty {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) : Nonempty (Pt κ) := by
  apply mk_ne_zero_iff.mp
  rw [mk_ord_toType]
  exact (aleph0_pos.trans_le h).ne'

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base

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

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base

theorem level_succ (n : ℕ) : level (n + 1) = Order.succ (level n) := by
  rw [level, level, Nat.cast_succ, succ_aleph]

theorem reg_level_succ (n : ℕ) : (level (n + 1)).IsRegular := by
  rw [level_succ]
  exact isRegular_succ (level_infinite n)

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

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

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base.EHR

def ClosedAt {V : Type} [LinearOrder V] (u : V → V) (d : V) : Prop :=
  ∀ x, x < d → u x < d

end Erdos1168.Base.EHR
end

section
open Cardinal Ordinal
namespace Erdos1168.Base.EHR.Club
variable {V I : Type} [LinearOrder V] [WellFoundedLT V]

theorem exists_floor (u : I → V → V) (x : V) :
    ∃ y ≤ x, (∀ i, ClosedAt (u i) y) ∧
      ∀ z ≤ x, (∀ i, ClosedAt (u i) z) → z ≤ y := by
  let B := {b | ∀ z ≤ x, (∀ i, ClosedAt (u i) z) → z ≤ b}
  have hn : B.Nonempty := ⟨x,fun _ h _ => h⟩
  let y := wellFounded_lt.min B hn
  refine ⟨y,le_of_not_gt (wellFounded_lt.not_lt_min B (show x ∈ B from fun _ h _ => h)),
    ?_,wellFounded_lt.min_mem B hn⟩
  intro i a ha
  have nh : a ∉ B := fun h => wellFounded_lt.not_lt_min B h ha
  change ¬ ∀ z ≤ x, (∀ i, ClosedAt (u i) z) → z ≤ a at nh
  push Not at nh
  obtain ⟨z,hz,hu,haz⟩ := nh
  have hy : y ∈ B := wellFounded_lt.min_mem B hn
  exact (hu i a haz).trans_le (hy z hz hu)

variable [LinearOrder I]

noncomputable def project (i : I) (u : Set.Iio i → V → V) (x : V) : V :=
  (exists_floor u x).choose

theorem project_le (i : I) (u : Set.Iio i → V → V) (x : V) :
    project i u x ≤ x := (exists_floor u x).choose_spec.1

theorem project_closed (i : I) (u : Set.Iio i → V → V) (x : V) :
    ∀ j, ClosedAt (u j) (project i u x) := (exists_floor u x).choose_spec.2.1

theorem le_project {x z : V} (i : I) (u : Set.Iio i → V → V)
    (hz : z ≤ x) (hc : ∀ j, ClosedAt (u j) z) :
    z ≤ project i u x := (exists_floor u x).choose_spec.2.2 z hz hc

noncomputable def past (u : I → V → V) (i : I) (x : V) : V :=
  project i (fun j => u j.val) x

theorem past_le (u : I → V → V) (i : I) (x : V) : past u i x ≤ x :=
  project_le _ _ _

theorem past_closed (u : I → V → V) {i j : I} (h : j < i) (x : V) :
    ClosedAt (u j) (past u i x) := project_closed i (fun k => u k.val) x ⟨j,h⟩

theorem past_anti (u : I → V → V) (x : V) : Antitone fun i => past u i x :=
  fun i j hij => le_project i (fun k => u k.val) (past_le u j x)
    (fun k => past_closed u (k.property.trans_le hij) x)

theorem settles [Nonempty I] (u : I → V → V) (x : V) :
    ∃ i, ∀ j, i ≤ j → past u j x = past u i x := by
  let B := Set.range fun i => past u i x
  have hn : B.Nonempty := Set.range_nonempty _
  have hb : wellFounded_lt.min B hn ∈ B := wellFounded_lt.min_mem B hn
  obtain ⟨i,hi⟩ := hb
  exact ⟨i,fun j hij => le_antisymm (past_anti u x hij)
    (hi.trans_le (wellFounded_lt.min_le (show past u j x ∈ B from ⟨j,rfl⟩)))⟩

end Erdos1168.Base.EHR.Club
end

section
open Cardinal Ordinal
namespace Erdos1168
universe u

abbrev Points (κ : Cardinal.{u}) := κ.ord.ToType

variable {V : Type u} [LinearOrder V]

structure Layers (V : Type u) [LinearOrder V] where
  edge : ℕ → V → V → Prop
  lt : ∀ ⦃i x y⦄, edge i x y → x < y
  safe : ∀ ⦃i x y z⦄, edge i x y → edge i y z → edge i x z → False

namespace Layers
variable (P : Layers V)

def Hits : Prop :=
  ∀ A : Set V, #A = #V → ∃ x ∈ A, ∃ y ∈ A, ∃ i, P.edge i x y

def joined (x y : V) (i : ℕ) : Prop := P.edge i x y ∨ P.edge i y x

noncomputable def first (r : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ i, r i then Nat.find h + 1 else 0

noncomputable def colour : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => first (P.joined x y), by
    intro x y
    exact congrArg first (funext fun _ => propext or_comm)⟩

theorem nonzero {i x y} (h : P.edge i x y) : P.colour s(x, y) ≠ 0 := by
  classical
  change first (P.joined x y) ≠ 0
  rw [first, dif_pos (show ∃ j, P.joined x y j from ⟨i, .inl h⟩)]
  exact Nat.succ_ne_zero _

theorem of_colour {i x y} (h : P.colour s(x, y) = i + 1) : P.joined x y i := by
  classical
  change first (P.joined x y) = i + 1 at h
  unfold first at h
  split at h
  · rename_i he
    rw [← Nat.succ.inj h]
    exact Nat.find_spec he
  · exact (Nat.succ_ne_zero _ h.symm).elim

theorem no_triangle {i x y z} (hxy : P.joined x y i)
    (hxz : P.joined x z i) (hyz : P.joined y z i) : False := by
  rcases hxy with a | a <;> rcases hxz with b | b <;> rcases hyz with c | c
  · exact P.safe a c b
  · exact P.safe b c a
  · exact lt_asymm (P.lt a) ((P.lt c).trans (P.lt b))
  · exact P.safe b a c
  · exact P.safe a b c
  · exact lt_asymm (P.lt b) ((P.lt c).trans (P.lt a))
  · exact P.safe c b a
  · exact P.safe c a b

theorem negative {κ : Cardinal.{u}} {Q : Layers (Points κ)} (h : Q.Hits) :
    ¬ CardinalCountableColorRamsey κ := by
  intro hr
  rcases hr Q.colour with ⟨A, hA, hc⟩ | ⟨i, x, y, z, _, _, _, hxy, hxz, hyz⟩
  · obtain ⟨x, hx, y, hy, i, he⟩ := h A (hc.trans (mk_ord_toType κ).symm)
    exact Q.nonzero he (hA x hx y hy (Q.lt he).ne)
  · exact Q.no_triangle (Q.of_colour hxy) (Q.of_colour hxz) (Q.of_colour hyz)

end Layers
end Erdos1168
end

section
open Cardinal Ordinal
namespace Erdos1168
universe u v

theorem ramsey_transfer {κ : Cardinal.{u}} {θ : Cardinal.{v}}
    (h : Cardinal.lift.{v} κ = Cardinal.lift.{u} θ) (hκ : CardinalCountableColorRamsey κ) :
    CardinalCountableColorRamsey θ := by
  obtain ⟨e⟩ := (Cardinal.lift_mk_eq' (α := Points κ) (β := Points θ)).mp (by
    unfold Points
    rwa [mk_ord_toType, mk_ord_toType])
  intro col
  rcases hκ (col ∘ Sym2.map e) with ⟨A, hA, hcard⟩ |
    ⟨i, x, y, z, hxy, hxz, hyz, a, b, c⟩
  · refine .inl ⟨e '' A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hA x hx y hy (fun he => hne (congrArg e he))
    · have he := Cardinal.lift_mk_eq'.mpr ⟨Equiv.Set.image e A e.injective⟩
      rw [hcard, h] at he
      exact Cardinal.lift_inj.mp he.symm
  · exact .inr ⟨i, e x, e y, e z, e.injective.ne hxy, e.injective.ne hxz,
      e.injective.ne hyz, a, b, c⟩

theorem transfer_negative
    (h : ¬ CardinalCountableColorRamsey.{0} (ℵ_ (ω + 1))) :
    ¬ CardinalCountableColorRamsey.{u} (ℵ_ (ω + 1)) := by
  intro hr
  apply h
  refine ramsey_transfer ?_ hr
  simp only [lift_aleph, Ordinal.lift_add, Ordinal.lift_one, Ordinal.lift_omega0]

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

abbrev Digit (i : ℕ) := Pt (level (i + 1))

structure Rows where
  val : Label → ∀ i, Digit i
  tail : ∀ ⦃x z⦄, x < z → ∃ m, ∀ i ≥ m, val x i < val z i

theorem rows_exist : Nonempty Rows := by
  classical
  obtain ⟨L, _⟩ := roster_exists
  let R := ∀ i, Digit i
  have step (z : Label) (p : ∀ x, x < z → R) (i : ℕ) :
      ∃ d : Digit i, ∀ x : L.earlier i z, p x.val (L.below i z x.property) i < d := by
    apply above_image
    change #(L.earlier i z) < Order.cof (level (i + 1)).ord.ToType
    rw [cof_toType, (reg_level_succ i).cof_ord, level_succ]
    exact (L.small i z).trans_lt (Order.lt_succ _)
  choose f hf using step
  let v := wellFounded_lt.fix (C := fun _ : Label => R) f
  refine ⟨v, ?_⟩
  intro x z hx
  obtain ⟨m, hm⟩ := L.ready x z hx
  refine ⟨m, fun i hi => ?_⟩
  have eqn : v z = f z (fun y _ => v y) := WellFounded.fix_eq _ _ _
  rw [eqn]
  exact hf z (fun y _ => v y) i ⟨x, hm i hi⟩

namespace Rows
variable (F : Rows)
end Rows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

theorem above_full {A : Set Label} (h : #A = theta) (z : Label) : ∃ y ∈ A, z < y := by
  by_contra! hno
  exact (closed_initial_lt theta_regular.aleph0_le z).not_ge
    (h.symm.trans_le (mk_le_mk_of_subset (fun x hx => hno x hx)))

namespace Rows
variable (F : Rows)
end Rows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u

def bitLayers {V : Type} [LinearOrder V] (f : V → ℕ → Bool) : Layers V where
  edge i x y := x < y ∧ f x i ≠ f y i
  lt _ _ _ h := h.1
  safe i x y z a b c := by
    have hx := a.2
    have hy := b.2
    have hz := c.2
    cases ex : f x i <;> cases ey : f y i <;> cases ez : f z i <;>
      simp_all

theorem under_continuum (hc : theta ≤ 𝔠) :
    ¬ CardinalCountableColorRamsey.{u} (ℵ_ (ω + 1)) := by
  apply transfer_negative
  have hle : #Label ≤ #(ℕ → Bool) := by
    rw [mk_ord_toType, mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat, mk_bool]
    exact hc
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  apply Layers.negative (Q := bitLayers f)
  intro A hA
  have ha : #A = theta := hA.trans (mk_ord_toType _)
  obtain ⟨x, hx⟩ := mk_ne_zero_iff.mp
    ((aleph0_pos.trans_le theta_regular.aleph0_le).trans_eq ha.symm).ne'
  obtain ⟨y, hy, hxy⟩ := above_full ha x
  have hn : ∃ i, f x i ≠ f y i := by
    by_contra! hn
    exact hxy.ne (f.injective (funext hn))
  obtain ⟨i, hi⟩ := hn
  exact ⟨x, hx, y, hy, i, hxy, hi⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V : Type} [LinearOrder V]

theorem Layers.thin (P : Layers V) (hr : CardinalCountableColorRamsey theta)
    (hV : #V = theta) :
    ∃ C : Set V, #C = theta ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ i, ¬ P.edge i x y := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType theta).trans hV.symm)
  rcases hr (P.colour ∘ Sym2.map e) with ⟨A, ha, hA⟩ |
      ⟨i, x, y, z, _, _, _, hxy, hxz, hyz⟩
  · refine ⟨e '' A, (Cardinal.mk_image_eq e.injective).trans hA, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i he
    exact P.nonzero he (ha x hx y hy (fun h => (P.lt he).ne (congrArg e h)))
  · exact (P.no_triangle (P.of_colour hxy) (P.of_colour hxz) (P.of_colour hyz)).elim

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {I : Type} {P : I → Type} {C : Set Label}

theorem past_small_fibres (hi : #I ≤ mu) (hp : ∀ i, #(P i) ≤ mu)
    (f : Label → ∀ i, P i) (C : Set Label) :
    ∃ t, ∀ z ∈ C, t < z → ∀ i, #{v ∈ C | f v i = f z i} = theta := by
  classical
  let T (i) (a : P i) := {v ∈ C | f v i = a}
  let B (i) (a : P i) := if #(T i a) ≤ mu then T i a else ∅
  have bound (i) (a : P i) : #(B i a) ≤ mu := by
    unfold B
    split
    · assumption
    simp
  let U := ⋃ i, ⋃ a, B i a
  have small : #U ≤ mu := bounded_union mu_infinite hi _
    (fun i => bounded_union mu_infinite (hp i) _ (bound i))
  obtain ⟨t,ht⟩ := small_initial_segment theta_regular U (small.trans_lt mu_lt_theta)
  refine ⟨t,fun z hz htz i => le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _)) ?_⟩
  by_contra! h
  have h' : #(T i (f z i)) ≤ mu := Order.lt_succ_iff.mp
    (h.trans_eq theta_eq)
  have hz' : z ∈ B i (f z i) := by
    rw [show B i (f z i) = _ from if_pos h']
    exact ⟨hz,rfl⟩
  exact htz.asymm (ht _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨_,hz'⟩⟩))

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {ρ : Cardinal.{0}}

theorem bounded_power (n : ℕ) (hρ : ρ < level (n+1)) (h : level n ^ ρ ≤ mu) :
    level (n+1) ^ ρ ≤ mu := by
  let V := Pt (level (n+1))
  let I := Pt ρ
  let U (b : V) := {f : I → V | ∀ i, f i < b}
  have each (b : V) : #(U b) ≤ mu := by
    let g (f : U b) (i : I) : Set.Iio b := ⟨f.val i,f.property i⟩
    have inj : Function.Injective g := by
      intro f f' eq
      exact Subtype.ext (funext fun i =>
        congrArg (fun x : Set.Iio b => x.val) (congrFun eq i))
    refine (mk_le_of_injective inj).trans ?_
    have hb : #(Set.Iio b) ≤ level n :=
      Order.lt_succ_iff.mp ((initial_lt b).trans_eq (level_succ n))
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (power_le_power_right hb).trans h
  have full : (⋃ b, U b) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => Set.mem_iUnion.mpr ?_
    apply above_image f
    rw [cof_toType,(reg_level_succ n).cof_ord,mk_ord_toType]
    exact hρ
  have bound := bounded_union mu_infinite
    ((mk_ord_toType _).trans_le (level_lt_mu (n+1)).le) U each
  rw [full,mk_univ,mk_arrow,Cardinal.lift_id,Cardinal.lift_id,
    mk_ord_toType,mk_ord_toType] at bound
  exact bound

theorem finite_power (hρ : ℵ₀ ≤ ρ) (hw : (2 : Cardinal.{0}) ^ ρ < theta)
    (n : ℕ) : level n ^ ρ ≤ mu := by
  have small {c : Cardinal.{0}} (hc : c ≤ ρ) : c ^ ρ ≤ mu := by
    refine (power_le_power_right (hc.trans (cantor ρ).le)).trans ?_
    rw [← power_mul,mul_eq_self hρ]
    exact Order.lt_succ_iff.mp (hw.trans_eq theta_eq)
  induction n with
  | zero =>
    apply small
    simpa only [level,Nat.cast_zero,aleph_zero] using hρ
  | succ n ih =>
    rcases le_or_gt (level (n+1)) ρ with hn|hn
    · exact small hn
    exact bounded_power n hn ih

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V I : Type} [LinearOrder V] [Countable I] {A : Set V}

theorem pair_transfer (hr : CardinalCountableColorRamsey theta) (ha : #A = theta)
    (P Q R : I → V → V → Prop)
    (join : ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z →
      P i x y → Q i y z → R i x z) :
    ∃ C ⊆ A, #C = theta ∧ ∀ x ∈ C, ∀ z ∈ C, x < z →
      ∀ i, P i x z → Q i x z → R i x z := by
  obtain ⟨code,hcode⟩ := Countable.exists_injective_nat I
  let fail (n : ℕ) (x y : A) :=
    x < y ∧ ∃ i, code i = n ∧ P i x y ∧ Q i x y ∧ ¬ R i x y
  have safe (n) (x y z : A) (h : fail n x y) (k : fail n y z) (l : fail n x z) :
      False := by
    obtain ⟨hxy,i,hi,hp,_⟩ := h
    obtain ⟨hyz,j,hj,_,hq,_⟩ := k
    obtain ⟨_,t,ht,_,_,hn⟩ := l
    obtain rfl := hcode (hj.trans hi.symm)
    obtain rfl := hcode (ht.trans hi.symm)
    exact hn (join _ _ x.property _ y.property _ z.property hxy hyz hp hq)
  let L : Layers A := ⟨fail,fun _ _ _ h => h.1,fun _ _ _ _ => safe _ _ _ _⟩
  obtain ⟨B,hb,h⟩ := L.thin hr ha
  refine ⟨Subtype.val '' B,Set.image_subset_iff.mpr (fun x _ => x.property),
    (mk_image_eq Subtype.val_injective).trans hb,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ hxz i hp hq
  by_contra hn
  exact h x hx z hz (code i) ⟨hxz,i,rfl,hp,hq,hn⟩

variable {T : Type} [Countable T] {U : Type}
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u

structure Graphs (V : Type) where
  edge : ℕ → V → V → Prop
  symm : ∀ ⦃i x y⦄, edge i x y → edge i y x
  safe : ∀ ⦃i x y z⦄, edge i x y → edge i y z → edge i x z → False

variable {V : Type} {X : ℕ → Type}

def Graphs.Free (G : Graphs V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, ¬ G.edge i x y

theorem graph_products (hr : CardinalCountableColorRamsey theta)
    (G : ∀ n, Graphs (X n)) (f : Label → ∀ n, X n)
    {A : Set Label} (ha : #A = theta) :
    ∃ C ⊆ A, #C = theta ∧ ∀ n, (G n).Free ((fun x => f x n) '' C) := by
  let T (p : ℕ × ℕ) (x y : Label) := (G p.1).edge p.2 (f x p.1) (f y p.1)
  obtain ⟨C,hsub,hc,h⟩ := pair_transfer hr ha T T (fun i x y => ¬ T i x y)
    (fun i _ _ _ _ _ _ _ _ h k => (G i.1).safe h k)
  refine ⟨C,hsub,hc,fun n => ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i he
  rcases lt_trichotomy x y with ht | rfl | ht
  · exact h x hx y hy ht (n,i) he he he
  · exact (G n).safe he he he
  have e := (G n).symm he
  exact h y hy x hx ht (n,i) e e e

variable [∀ n, Preorder (X n)]

def TailCofinal (f : Label → ∀ n, X n) : Prop :=
  ∀ b : ∀ n, X n, ∃ t, ∀ x, t < x → ∃ m, ∀ n ≥ m, b n ≤ f x n

theorem TailCofinal.projections {f : Label → ∀ n, X n} (hf : TailCofinal f)
    {A : Set Label} (ha : #A = theta) :
    ∃ m, ∀ n ≥ m, ∀ b : X n, #{x ∈ A | b ≤ f x n} = theta := by
  classical
  by_contra! hn
  have bad (n) : ∃ b : X n,
      ∀ d : X n, #{x ∈ A | d ≤ f x n} ≠ theta → #{x ∈ A | b ≤ f x n} < theta := by
    by_cases h : ∃ d : X n, #{x ∈ A | d ≤ f x n} ≠ theta
    · obtain ⟨b,hb⟩ := h
      exact ⟨b,fun _ _ => lt_of_le_of_ne ((mk_set_le _).trans_eq (mk_ord_toType _)) hb⟩
    obtain ⟨z⟩ := mk_ne_zero_iff.mp ((mk_ord_toType theta).trans_ne theta_regular.pos.ne')
    exact ⟨f z n,fun d e => (h ⟨d,e⟩).elim⟩
  choose b hb using bad
  obtain ⟨t,ht⟩ := hf b
  let I := {n | #{x ∈ A | b n ≤ f x n} < theta}
  have hI : #I ≤ mu := (mk_set_le _).trans (mk_nat.trans_le mu_infinite)
  have hs : #(⋃ n : I, {x ∈ A | b n.val ≤ f x n.val}) ≤ mu := by
    apply bounded_union mu_infinite hI
    intro n
    exact Order.lt_succ_iff.mp (theta_eq ▸ n.property)
  obtain ⟨w,hw⟩ := small_initial_segment theta_regular _ (hs.trans_lt mu_lt_theta)
  obtain ⟨x,hx,hx'⟩ := above_full ha (max t w)
  obtain ⟨htx,hwx⟩ := max_lt_iff.mp hx'
  obtain ⟨m,hm⟩ := ht x htx
  obtain ⟨n,hn,d,hd⟩ := hn m
  have hi : n ∈ I := hb n d hd
  exact hwx.asymm (hw x (Set.mem_iUnion.mpr ⟨⟨n,hi⟩,hx,hm n hn⟩))

def Graphs.CofinalFree [Preorder V] (G : Graphs V) : Prop :=
  ∃ S, G.Free S ∧ ∀ b, ∃ x ∈ S, b ≤ x

theorem eventually_free (hr : CardinalCountableColorRamsey theta)
    (G : ∀ n, Graphs (X n)) {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ n ≥ m, (G n).CofinalFree := by
  obtain ⟨C,_,hc,h⟩ := graph_products hr G f
    (A := Set.univ) (mk_univ.trans (mk_ord_toType theta))
  obtain ⟨m,hm⟩ := hf.projections hc
  refine ⟨m,fun n hn => ⟨_,h n,fun b => ?_⟩⟩
  have hp := theta_regular.pos.trans_eq (hm n hn b).symm
  obtain ⟨x,hx,hb⟩ := mk_ne_zero_iff.mp hp.ne'
  exact ⟨_,⟨x,hx,rfl⟩,hb⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V W : Type} {σ τ : Cardinal.{0}}

def Graphs.pull (G : Graphs V) (f : W → V) : Graphs W where
  edge i a b := G.edge i (f a) (f b)
  symm _ _ _ h := G.symm h
  safe _ _ _ _ a b c := G.safe a b c

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {σ τ : Cardinal.{0}}

abbrev GridOrder (σ τ : Cardinal.{0}) := Pt τ ×ₗ Pt σ

theorem grid_small (ht : τ.IsRegular) (hlt : σ < τ) (v : GridOrder σ τ) :
    #(Set.Iio v) < τ := by
  have le (w : Set.Iio v) : (ofLex w.val).1 ≤ (ofLex v).1 := by
    rcases Prod.Lex.lt_iff.mp w.property with h | h
    · exact h.le
    exact h.1.le
  let f (w : Set.Iio v) : Set.Iic (ofLex v).1 × Pt σ :=
    (⟨(ofLex w.val).1,le w⟩,(ofLex w.val).2)
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply ofLex.injective
    have h := congrArg Prod.snd e
    exact Prod.ext (congrArg (fun w => w.1.val) e) h
  apply lt_of_le_of_lt (mk_le_of_injective inj)
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
  exact mul_lt_of_lt ht.aleph0_le (closed_initial_lt ht.aleph0_le _) hlt

theorem grid_choice (ht : τ.IsRegular) (hlt : σ < τ)
    (S : Pt σ → Set (Pt τ)) (unbounded : ∀ i b, ∃ c ∈ S i, b < c)
    (q : Pt σ → Pt τ → Pt τ) :
    ∃ f : Pt σ → Pt τ → Pt τ, (∀ i a, f i a ∈ S i ∧ a ≤ f i a) ∧
      ∀ i a j b, a < b ∨ (a = b ∧ i < j) → q i (f i a) < f j b := by
  have step (v : GridOrder σ τ) (g : ∀ w, w < v → Pt τ) :
      ∃ c ∈ S (ofLex v).2, (ofLex v).1 ≤ c ∧
        ∀ w (h : w < v), q (ofLex w).2 (g w h) < c := by
    let p (w : Set.Iio v) := q (ofLex w.val).2 (g w.val w.property)
    obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range p)
      (mk_range_le.trans_lt (grid_small ht hlt v))
    obtain ⟨c,hc,h⟩ := unbounded (ofLex v).2 (max (ofLex v).1 b)
    obtain ⟨ha,hb'⟩ := max_lt_iff.mp h
    exact ⟨c,hc,ha.le,fun w hw => (hb _ (Set.mem_range_self (f := p) ⟨w,hw⟩)).trans hb'⟩
  choose F hF using step
  let f := wellFounded_lt.fix (C := fun _ : GridOrder σ τ => Pt τ) F
  have good (v : GridOrder σ τ) : f v ∈ S (ofLex v).2 ∧ (ofLex v).1 ≤ f v ∧
      ∀ w, w < v → q (ofLex w).2 (f w) < f v := by
    rw [show f v = F v (fun b _ => f b) from WellFounded.fix_eq _ _ _]
    exact hF v _
  refine ⟨fun i a => f (toLex (a,i)),fun i a => ?_,fun i a j b h => ?_⟩
  · exact ⟨(good (toLex (a,i))).1,(good (toLex (a,i))).2.1⟩
  exact (good (toLex (b,j))).2.2 (toLex (a,i)) (Prod.Lex.lt_iff.mpr h)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {σ τ : Cardinal.{0}}

theorem above_on_row (hs : ℵ₀ ≤ σ) {S : Set (Pt σ)} (h : #S = σ) (a : Pt σ) :
    ∃ b ∈ S, a < b := by
  by_contra! no
  exact (closed_initial_lt hs a).not_ge
    (h.symm.trans_le (mk_le_mk_of_subset (fun b hb => no b hb)))

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

def CofinalRamsey (V : Type) [Preorder V] : Prop := ∀ G : Graphs V, G.CofinalFree

abbrev TailBox (X : ℕ → Type) (m : ℕ) := ∀ i : Set.Ici m, X i.val

variable {X : ℕ → Type} [∀ n, Preorder (X n)]

theorem eventually_ramsey (hr : CardinalCountableColorRamsey theta)
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ n ≥ m, CofinalRamsey (X n) := by
  classical
  let emptyG (n) : Graphs (X n) :=
    ⟨fun _ _ _ => False,fun _ _ _ e => e,fun _ _ _ _ e => e.elim⟩
  have sel (n) : ∃ G : Graphs (X n), ¬ G.CofinalFree ∨ CofinalRamsey (X n) := by
    by_cases h : CofinalRamsey (X n)
    · exact ⟨emptyG n,.inr h⟩
    unfold CofinalRamsey at h
    push Not at h
    obtain ⟨G,hG⟩ := h
    exact ⟨G,.inl hG⟩
  choose G hG using sel
  obtain ⟨m,hm⟩ := eventually_free hr G hf
  exact ⟨m,fun n hn => (hG n).resolve_left (not_not.mpr (hm n hn))⟩

def onTail (f : Label → ∀ n, X n) (a : Label) (n : ℕ) : TailBox X n :=
  fun i => f a i.val

theorem TailCofinal.boxes [∀ n, IsDirectedOrder (X n)]
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    TailCofinal (onTail f) := by
  intro b
  have bound (k : ℕ) : ∃ x : X k, ∀ n, ∀ h : n ≤ k, b n ⟨k,h⟩ ≤ x := by
    let _ : Nonempty (X k) := ⟨b k ⟨k,Set.mem_Ici.mpr le_rfl⟩⟩
    let s (n : Set.Iic k) : X k := b n.val ⟨k,n.property⟩
    obtain ⟨v,hv⟩ := (Set.finite_range s).bddAbove
    exact ⟨v,fun n h => hv (Set.mem_range_self (f := s) ⟨n,h⟩)⟩
  choose g hg using bound
  obtain ⟨t,ht⟩ := hf g
  refine ⟨t,fun x hx => ?_⟩
  obtain ⟨m,hm⟩ := ht x hx
  exact ⟨m,fun n hn i => (hg _ _ i.property).trans (hm i.val (hn.trans i.property))⟩

theorem eventually_boxes [∀ n, IsDirectedOrder (X n)]
    (hr : CardinalCountableColorRamsey theta)
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ n ≥ m, CofinalRamsey (TailBox X n) :=
  eventually_ramsey hr hf.boxes

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V W : Type} [Preorder V] [Preorder W]
    {X : ℕ → Type} [∀ n, Preorder (X n)]

theorem CofinalRamsey.map (h : CofinalRamsey V) (q : V → W)
    (large : ∀ a, ∃ b, ∀ x, b ≤ x → a ≤ q x) : CofinalRamsey W := by
  intro G
  obtain ⟨S,free,cof⟩ := h (G.pull q)
  refine ⟨q '' S,?_,fun a => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact free x hx y hy
  obtain ⟨b,hb⟩ := large a
  obtain ⟨x,hx,h⟩ := cof b
  exact ⟨q x,Set.mem_image_of_mem _ hx,hb x h⟩

theorem TailCofinal.labelled {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    TailCofinal (X := fun n => X n × Label) (fun a n => (f a n,a)) := by
  intro b
  obtain ⟨t,ht⟩ := hf (fun n => (b n).1)
  obtain ⟨u,hu⟩ := small_initial_segment theta_regular (Set.range fun n => (b n).2)
    (mk_range_le.trans_lt (mk_nat.trans_lt (mu_infinite.trans_lt mu_lt_theta)))
  refine ⟨max t u,fun x hx => ?_⟩
  obtain ⟨htx,hux⟩ := max_lt_iff.mp hx
  obtain ⟨m,hm⟩ := ht x htx
  exact ⟨m,fun n hn => ⟨hm n hn,
    ((hu _ (Set.mem_range_self (f := fun n => (b n).2) n)).trans hux).le⟩⟩

theorem late_pairs [∀ n, IsDirectedOrder (X n)]
    (hr : CardinalCountableColorRamsey theta)
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ i ≥ m, CofinalRamsey (X i × Label) ∧
      ∀ j > i, CofinalRamsey (X i × X j) := by
  obtain ⟨m,hm⟩ := eventually_ramsey hr hf.labelled
  obtain ⟨n,hn⟩ := eventually_boxes hr hf
  refine ⟨max m n,fun i hi => ⟨hm i ((le_max_left _ _).trans hi),fun j hj => ?_⟩⟩
  have hi' : n ≤ i := (le_max_right _ _).trans hi
  let u : Set.Ici n := ⟨i,hi'⟩
  let v : Set.Ici n := ⟨j,hi'.trans hj.le⟩
  have ne : v ≠ u := fun e => hj.ne (congrArg Subtype.val e.symm)
  apply (hn n le_rfl).map (fun b => (b u,b v))
  obtain ⟨a⟩ := mk_ne_zero_iff.mp ((mk_ord_toType theta).trans_ne theta_regular.pos.ne')
  intro b
  let g := Function.update (Function.update (onTail f a n) v b.2) u b.1
  refine ⟨g,fun x hx => ⟨?_,?_⟩⟩
  · simpa [g] using hx u
  simpa [g,ne] using hx v

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}}

abbrev VectorOn (K : ℕ → Cardinal.{0}) := ∀ n, Pt (K n)

variable {f : Label → VectorOn K} {A : Set Label} {m : ℕ}
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

abbrev Stage := Pt (level 1)

abbrev Cap (i : ℕ) := WithTop (Digit i)

abbrev Caps := ∀ i, Cap i

theorem many_equal {Y : Type} (hy : #Y ≤ mu) (g : Label → Y) :
    ∃ x, #{y : Label | g y = g x} = theta := by
  obtain ⟨t,ht⟩ := past_small_fibres (mk_nat.trans_le mu_infinite) (P := fun _ : ℕ => Y)
    (fun _ => hy) (fun x _ => g x) Set.univ
  obtain ⟨x,hx,he⟩ := above_full (A := Set.univ) (mk_univ.trans (mk_ord_toType _)) t
  exact ⟨x,by simpa using ht x hx he 0⟩

theorem least_above {V I : Type} [LinearOrder V] [WellFoundedLT V] (w : I → V)
    (v : V) (h : ∃ j, v < w j) :
    ∃ j, v < w j ∧ ∀ k, v < w k → w j ≤ w k := by
  obtain ⟨j,hj⟩ := h
  let S := {u : V | v < u ∧ u ∈ Set.range w}
  obtain ⟨_,⟨hv,k,rfl⟩,ht⟩ := wellFounded_lt.has_min S ⟨w j,hj,Set.mem_range_self j⟩
  exact ⟨k,hv,fun i hi => le_of_not_gt (ht _ ⟨hi,Set.mem_range_self i⟩)⟩

namespace Rows
variable (F : Rows)

def atCap (x : Label) (i : ℕ) : Cap i := ↑(F.val x i)

def Upper (g : Caps) : Prop :=
  ∀ x, ∃ m, ∀ i ≥ m, F.atCap x i < g i

def Exact (g : Caps) : Prop :=
  F.Upper g ∧ ∀ b : Caps, (∃ m, ∀ i ≥ m, b i < g i) →
    ∃ x, ∃ m, ∀ i ≥ m, b i < F.atCap x i

theorem tail_cap {x z : Label} (hx : x < z) :
    ∃ m, ∀ i ≥ m, F.atCap x i < F.atCap z i := by
  obtain ⟨m,hm⟩ := F.tail hx
  exact ⟨m,fun i hi => WithTop.coe_lt_coe.mpr (hm i hi)⟩

theorem rounding (hc : 𝔠 < theta) (w : Stage → Caps) (hw : ∃ j, ∀ i, w j i = ⊤) :
    ∃ g : Caps, F.Upper g ∧ ∃ x, ∀ i j, F.atCap x i < w j i → g i ≤ w j i := by
  obtain ⟨j,hj⟩ := hw
  have up (x : Label) (i : ℕ) : ∃ k, F.atCap x i < w k i :=
    ⟨j,by rw [hj]; exact WithTop.coe_lt_top _⟩
  choose s above least using fun x i => least_above (fun k => w k i) _ (up x i)
  have sm : #(ℕ → Stage) ≤ mu := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_ord_toType]
    exact finite_power le_rfl (two_power_aleph0.trans_lt hc) 1
  obtain ⟨x,hx⟩ := many_equal sm s
  refine ⟨fun i => w (s x i) i,fun y => ?_,x,least x⟩
  obtain ⟨z,hz,hy⟩ := above_full hx y
  obtain ⟨m,hm⟩ := F.tail_cap hy
  refine ⟨m,fun i hi => (hm i hi).trans ?_⟩
  change s z = s x at hz
  rw [← hz]
  exact above z i

end Rows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Rows
variable (F : Rows)

theorem least_stabilises (b : Stage → Caps) (v : Caps) :
    ∃ j, ∀ i, v i < b j i → ∃ k < j, v i < b k i ∧ b k i ≤ b j i := by
  have ne : Nonempty Stage := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (reg_level_succ 0).pos.ne')
  have least (i) : ∃ k, ∀ l, v i < b l i → v i < b k i ∧ b k i ≤ b l i := by
    by_cases h : ∃ l, v i < b l i
    · obtain ⟨k,hk,hh⟩ := least_above (fun l => b l i) _ h
      exact ⟨k,fun l hl => ⟨hk,hh l hl⟩⟩
    exact ⟨Classical.choice ne,fun l hl => (h ⟨l,hl⟩).elim⟩
  choose k hk using least
  have hi : ℵ₀ < level 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl,level_succ]
    exact (level_infinite 0).trans_lt (Order.lt_succ _)
  obtain ⟨j,hj⟩ := small_initial_segment (reg_level_succ 0) (Set.range k)
    (mk_range_le.trans_lt (mk_nat.trans_lt hi))
  exact ⟨j,fun i he => ⟨k i,hj _ (Set.mem_range_self i),hk i j he⟩⟩

theorem exact_bound (hc : 𝔠 < theta) : ∃ g, F.Exact g := by
  classical
  by_contra h
  have step (j : Stage) (p : ∀ k, k < j → Label × Caps) :
      ∃ d : Label × Caps,
        (∀ x m, ∃ i ≥ m, F.atCap x i ≤ d.2 i) ∧
        ∃ m, ∀ i ≥ m, ∀ k (e : k < j),
          F.atCap d.1 i < (p k e).2 i → d.2 i < (p k e).2 i := by
    let w (k : Stage) : Caps := if e : k < j then (p k e).2 else fun _ => ⊤
    have top : ∃ k, ∀ i, w k i = ⊤ := ⟨j,fun i => by simp [w]⟩
    obtain ⟨g,hg,x,hx⟩ := F.rounding hc w top
    have bad : ¬ F.Exact g := fun e => h ⟨g,e⟩
    unfold Exact at bad
    have no := mt (And.intro hg) bad
    push Not at no
    obtain ⟨b,⟨m,hm⟩,hb⟩ := no
    refine ⟨(x,b),hb,m,fun i hi k e he => (hm i hi).trans_le ?_⟩
    have r := hx i k
    rw [show w k = (p k e).2 from dif_pos e] at r
    exact r he
  choose G hG using step
  let d := wellFounded_lt.fix (C := fun _ : Stage => Label × Caps) G
  have good (j : Stage) : (∀ x m, ∃ i ≥ m, F.atCap x i ≤ (d j).2 i) ∧
      ∃ m, ∀ i ≥ m, ∀ k < j, F.atCap (d j).1 i < (d k).2 i →
        (d j).2 i < (d k).2 i := by
    rw [show d j = G j (fun k _ => d k) from WellFounded.fix_eq _ _ _]
    exact hG j _
  obtain ⟨z,hz⟩ := small_initial_segment theta_regular (Set.range fun j => (d j).1)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt ((level_lt_mu 1).trans mu_lt_theta)))
  obtain ⟨y,_,hy⟩ := above_full (A := Set.univ) (mk_univ.trans (mk_ord_toType _)) z
  obtain ⟨j,hj⟩ := least_stabilises (fun j => (d j).2) (F.atCap z)
  obtain ⟨m,hm⟩ := (good j).2
  obtain ⟨n,hn⟩ := F.tail_cap (hz _ (Set.mem_range_self (f := fun k => (d k).1) j))
  obtain ⟨l,hl⟩ := F.tail_cap hy
  obtain ⟨i,hi,he⟩ := (good j).1 y (max m (max n l))
  obtain ⟨hmi,hni,hli⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hi)
  obtain ⟨k,hk,h1,h2⟩ := hj i ((hl i hli).trans_le he)
  exact (hm i hmi k hk ((hn i hni).trans h1)).not_ge h2

end Erdos1168.Rows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

noncomputable def ranks (g : Caps) (i : ℕ) := Order.cof (Set.Iio (g i))

theorem ranks_le (g : Caps) (i : ℕ) : ranks g i ≤ level (i+1) := by
  apply (Order.cof_le_cardinalMk _).trans
  apply (mk_set_le _).trans
  change #(Option (Digit i)) ≤ _
  rw [mk_option,mk_ord_toType,add_one_eq (level_infinite _)]

def CoversAt {V I : Type} [LinearOrder V] (u : V) (p : I → V) (v : V) (j : I) : Prop :=
  Order.cof (Set.Iio u) ≤ #I → v < u → v ≤ p j ∧ p j < u

theorem short_net {V I : Type} [LinearOrder V] [Nonempty I] (u : V) :
    ∃ p : I → V, ∀ v, ∃ j, CoversAt u p v j := by
  classical
  by_cases sm : Order.cof (Set.Iio u) ≤ #I
  · obtain ⟨S,cof,hS⟩ := Order.exists_cof_eq (Set.Iio u)
    obtain ⟨e⟩ := (Cardinal.le_def S I).mp (hS.trans_le sm)
    let b (x : S) := x.val.val
    let p := Function.extend e b (fun _ => u)
    refine ⟨p,fun v => ?_⟩
    by_cases hv : v < u
    · obtain ⟨y,hy,h⟩ := cof ⟨v,hv⟩
      refine ⟨e ⟨y,hy⟩,fun _ _ => ?_⟩
      dsimp only [p]
      rw [e.injective.extend_apply]
      exact ⟨h,y.property⟩
    exact ⟨Classical.arbitrary _,fun _ h => (hv h).elim⟩
  exact ⟨fun _ => u,fun _ => ⟨Classical.arbitrary _,fun h => (sm h).elim⟩⟩

theorem Rows.Exact.grows {F : Rows} {g : Caps} (h : F.Exact g)
    (hc : 𝔠 < theta) (k : ℕ) : ∃ m, ∀ i ≥ m, level k < ranks g i := by
  classical
  let I := Pt (level k)
  have ne : Nonempty I := mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne
    (aleph0_pos.trans_le (level_infinite k)).ne')
  choose p hp using fun i => short_net (I := I) (g i)
  choose s hs using fun x i => hp i (F.atCap x i)
  have sm : #(ℕ → I) ≤ mu := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_ord_toType]
    exact finite_power le_rfl (two_power_aleph0.trans_lt hc) k
  obtain ⟨x,hx⟩ := many_equal sm s
  let b (i : ℕ) : Cap i :=
    if ranks g i ≤ level k then p i (s x i) else F.atCap x i
  obtain ⟨a,ha⟩ := h.1 x
  have lower : ∃ m, ∀ i ≥ m, b i < g i := by
    refine ⟨a,fun i hi => ?_⟩
    dsimp only [b]
    split
    · rename_i e
      exact (hs x i (e.trans_eq (mk_ord_toType _).symm) (ha i hi)).2
    exact ha i hi
  obtain ⟨y,c,hc'⟩ := h.2 b lower
  obtain ⟨z,hz,hy⟩ := above_full hx y
  obtain ⟨d,hd⟩ := h.1 z
  obtain ⟨l,hl⟩ := F.tail_cap hy
  refine ⟨max (max c d) l,fun i hi => lt_of_not_ge fun e => ?_⟩
  obtain ⟨hcd,hli⟩ := max_le_iff.mp hi
  obtain ⟨hci,hdi⟩ := max_le_iff.mp hcd
  have up := (hc' i hci).trans (hl i hli)
  change s z = s x at hz
  dsimp only [b] at up
  rw [if_pos e,← hz] at up
  exact up.not_ge (hs z i (e.trans_eq (mk_ord_toType _).symm) (hd i hdi)).1

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

theorem cofinal_rank {V : Type} [LinearOrder V] (u : V)
    (h : ℵ₀ ≤ Order.cof (Set.Iio u)) :
    ∃ q : V → Pt (Order.cof (Set.Iio u)),
      ∀ a, ∃ b < u, ∀ v, b < v → v < u → a < q v := by
  classical
  let I := Pt (Order.cof (Set.Iio u))
  have ne : Nonempty I := mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne
    (aleph0_pos.trans_le h).ne')
  obtain ⟨p,hp⟩ := short_net (I := I) u
  choose q hq using hp
  refine ⟨q,fun a => ?_⟩
  let S := {v : Set.Iio u | ∃ i ≤ a, p i = v.val}
  have sm : #S < Order.cof (Set.Iio u) := by
    have inj : Function.Injective (fun v : S => v.val.val) :=
      fun _ _ e => Subtype.ext (Subtype.ext e)
    have sub : Set.range (fun v : S => v.val.val) ⊆ p '' Set.Iic a := by
      rintro _ ⟨v,rfl⟩
      exact v.property
    exact (mk_range_eq _ inj).symm.trans_lt
      (((mk_le_mk_of_subset sub).trans mk_image_le).trans_lt (closed_initial_lt h a))
  obtain ⟨b,hb⟩ := above_small sm
  refine ⟨b.val,b.property,fun v hv hu => lt_of_not_ge fun ha => ?_⟩
  obtain ⟨h1,h2⟩ := hq v (mk_ord_toType _).ge hu
  exact (hb ⟨p (q v),h2⟩ ⟨q v,ha,rfl⟩).not_ge (hv.le.trans h1)

theorem high_regular {c : Cardinal.{0}} (large : ℵ₀ < c)
    (i : ℕ) (hi : c ≤ level (i+1)) : c.IsRegular := by
  induction i with
  | zero =>
    have h0 : level 0 < c := by simpa only [level,Nat.cast_zero,aleph_zero] using large
    have e := hi.antisymm ((level_succ 0).trans_le (Order.succ_le_iff.mpr h0))
    exact e.symm ▸ reg_level_succ 0
  | succ i ih =>
    rcases le_or_gt c (level (i+1)) with h | h
    · exact ih h
    have e := hi.antisymm ((level_succ _).trans_le (Order.succ_le_iff.mpr h))
    exact e.symm ▸ reg_level_succ (i+1)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {F : Rows} {g : Caps}

theorem Rows.Exact.project (h : F.Exact g) {J : ℕ → ℕ} (hj : StrictMono J)
    (large : ∀ n, ℵ₀ < ranks g (J n)) :
    ∃ f : Label → VectorOn (ranks g ∘ J), TailCofinal f := by
  classical
  choose q hq using fun n => cofinal_rank (g (J n)) (large n).le
  refine ⟨fun x n => q n (F.atCap x (J n)),fun d => ?_⟩
  choose b hb hq' using fun n => hq n (d n)
  obtain ⟨w⟩ := mk_ne_zero_iff.mp ((mk_ord_toType theta).trans_ne theta_regular.pos.ne')
  obtain ⟨m,hm⟩ := h.1 w
  have ext (i : ℕ) : ∃ a : Cap i, (i ≥ m → a < g i) ∧
      ∀ n (e : J n = i), (e ▸ b n) = a := by
    by_cases hi : ∃ n, J n = i
    · obtain ⟨n,rfl⟩ := hi
      refine ⟨b n,fun _ => hb n,fun l e => ?_⟩
      cases hj.injective e
      rfl
    exact ⟨F.atCap w i,hm i,fun n e => (hi ⟨n,e⟩).elim⟩
  choose a ha he using ext
  obtain ⟨t,l,hl⟩ := h.2 a ⟨m,ha⟩
  refine ⟨t,fun x hx => ?_⟩
  obtain ⟨p,hp⟩ := F.tail_cap hx
  obtain ⟨r,hr⟩ := h.1 x
  refine ⟨max l (max p r),fun n hn => ?_⟩
  have hi := hn.trans (hj.id_le n)
  obtain ⟨hli,hpr⟩ := max_le_iff.mp hi
  obtain ⟨hpi,hri⟩ := max_le_iff.mp hpr
  refine (hq' n _ ?_ (hr _ hri)).le
  rw [show b n = a (J n) from he _ n rfl]
  exact (hl _ hli).trans (hp _ hpi)

theorem rank_subsequence (R : ℕ → Cardinal.{0}) (hle : ∀ i, R i ≤ level (i+1))
    (hg : ∀ k, ∃ m, ∀ i ≥ m, level k < R i) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ (∀ n, ℵ₀ < R (J n)) ∧ StrictMono (R ∘ J) := by
  choose b hb using hg
  let J : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (b 0) (fun _ j => max (j+1) (b (j+1)))
  have hstep (i : ℕ) : J (i+1) = max (J i+1) (b (J i+1)) := rfl
  have hj : StrictMono J := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [hstep]
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hi : StrictMono (R ∘ J) := by
    apply strictMono_nat_of_lt_succ
    intro i
    simp only [Function.comp_apply,hstep]
    exact (hle (J i)).trans_lt (hb (J i+1) _ (le_max_right _ _))
  have first : ℵ₀ < R (J 0) := (level_infinite 0).trans_lt (hb 0 (b 0) le_rfl)
  exact ⟨J,hj,fun n => first.trans_le (hi.monotone (Nat.zero_le n)),hi⟩

theorem factors_exist (hc : 𝔠 < theta) :
    ∃ K : ℕ → Cardinal.{0}, StrictMono K ∧ (∀ i, ℵ₀ < K i) ∧ (∀ i, K i < mu) ∧
      (∀ i, (K i).IsRegular) ∧ ∃ f : Label → VectorOn K, TailCofinal f := by
  obtain ⟨F⟩ := rows_exist
  obtain ⟨g,h⟩ := F.exact_bound hc
  obtain ⟨J,hj,large,hi⟩ := rank_subsequence (ranks g) (ranks_le g) (h.grows hc)
  exact ⟨_,hi,large,fun i => (ranks_le g (J i)).trans_lt (level_lt_mu _),
    fun i => high_regular (large i) _ (ranks_le g (J i)),h.project hj large⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u

def RegularList (K : ℕ → Cardinal.{0}) : Prop :=
  StrictMono K ∧ (∀ i, ℵ₀ < K i) ∧ (∀ i, K i < mu) ∧ ∀ i, (K i).IsRegular

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {X : ℕ → Type} [∀ n, Preorder (X n)]

def Growing (X : ℕ → Type) [∀ n, Preorder (X n)] : Prop :=
  ∀ n, ∀ S : Set (X n), #S ≤ level n → ∃ b, ∀ x ∈ S, x ≤ b

theorem Growing.raise (hg : Growing X) (v : Label → ∀ n, X n) :
    ∃ w : Label → ∀ n, X n, ∀ x z, x < z → ∃ m, ∀ n ≥ m, v x n ≤ w z n := by
  obtain ⟨L,_⟩ := roster_exists
  choose w hw using fun z n =>
    hg n ((fun x => v x n) '' L.earlier n z) (mk_image_le.trans (L.small n z))
  refine ⟨w,fun x z hx => ?_⟩
  obtain ⟨m,hm⟩ := L.ready x z hx
  exact ⟨m,fun n hn => hw z n _ (Set.mem_image_of_mem _ (hm n hn))⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K : ℕ → Cardinal.{0}}

theorem growing_points (hr : ∀ n, (K n).IsRegular)
    (large : ∀ n, level n < K n) : Growing (fun n => Pt (K n)) := by
  intro n S hS
  obtain ⟨b,hb⟩ := small_initial_segment (hr n) S (hS.trans_lt (large n))
  exact ⟨b,fun x hx => (hb x hx).le⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K L : ℕ → Cardinal.{0}} {σ τ : Cardinal.{0}}
namespace Windows

theorem later_point (h : ℵ₀ ≤ σ) (a : Pt σ) : ∃ b, a < b := by
  obtain ⟨b,_,hb⟩ := above_on_row h (S := Set.univ)
    (mk_univ.trans (mk_ord_toType σ)) a
  exact ⟨b,hb⟩

end Windows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {ρ : Cardinal.{0}} {I : Type} [Countable I]

theorem countable_small (I : Type) [Countable I] (hr : ℵ₀ < ρ) : #I < ρ := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  exact (mk_le_of_injective he).trans_lt (mk_nat.trans_lt hr)

theorem countable_above (hr : ρ.IsRegular) (big : ℵ₀ < ρ) (w : I → Pt ρ) :
    ∃ t, ∀ i, w i < t := by
  apply above_image
  rw [cof_toType,hr.cof_ord]
  exact countable_small I big

theorem countable_bound (hr : ρ.IsRegular) (big : ℵ₀ < ρ) (w : I → Pt ρ → Pt ρ) :
    ∃ H : Pt ρ → Pt ρ, Monotone H ∧ (∀ x, x < H x) ∧ ∀ i x, w i x < H x := by
  let U (x : Pt ρ) := {b | x < b ∧ ∀ y ≤ x, ∀ i, w i y < b}
  have ex (x : Pt ρ) : (U x).Nonempty := by
    choose g hg using fun y => countable_above hr big (fun i => w i y)
    obtain ⟨b,hb⟩ := small_initial_segment hr (g '' Set.Iic x)
      (mk_image_le.trans_lt (closed_initial_lt hr.aleph0_le x))
    obtain ⟨c,hc⟩ := small_initial_segment hr _ (closed_initial_lt hr.aleph0_le x)
    refine ⟨max b c,(hc x (Set.mem_Iic.mpr le_rfl)).trans_le (le_max_right _ _),fun y hy i => ?_⟩
    exact ((hg y i).trans (hb _ (Set.mem_image_of_mem _ hy))).trans_le (le_max_left _ _)
  let H x := wellFounded_lt.min (U x) (ex x)
  have good (x : Pt ρ) : H x ∈ U x := wellFounded_lt.min_mem _ (ex x)
  refine ⟨H,?_,fun x => (good x).1,fun i x => (good x).2 x le_rfl i⟩
  intro x y h
  have mem : H y ∈ U x := ⟨h.trans_lt (good y).1,fun z hz => (good y).2 z (hz.trans h)⟩
  exact le_of_not_gt (wellFounded_lt.not_lt_min (U x) mem)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K}
  {R : VectorOn K → Label} {A : Set Label}

theorem uniform_start {D : Label → ℕ → Prop} {S : Set Label}
    (full : #S = theta) (h : ∀ x ∈ S, ∃ m, ∀ n ≥ m, D x n) :
    ∃ B ⊆ S, #B = theta ∧ ∃ m, ∀ n ≥ m, ∀ x ∈ B, D x n := by
  let B (m : ℕ) := {x ∈ S | ∀ n ≥ m, D x n}
  suffices ∃ i, #(B i) = theta by
    obtain ⟨i,hi⟩ := this
    exact ⟨B i,fun _ hx => hx.1,hi,i,fun n hn _ hx => hx.2 n hn⟩
  by_contra! no
  have sm (i) : #(B i) < theta :=
    lt_of_le_of_ne ((mk_set_le _).trans_eq (mk_ord_toType _)) (no i)
  have sub : S ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  exact full.not_lt ((mk_le_mk_of_subset sub).trans_lt (small_union theta_regular
    (mk_nat.trans_lt (mu_infinite.trans_lt mu_lt_theta)) _ sm))

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K}
  {A : Set Label} {D : Filter ℕ}

def CofinalAlong (D : Filter ℕ) (f : Label → VectorOn K) : Prop :=
  ∀ b : VectorOn K, ∃ t, ∀ x, t < x → ∀ᶠ n in D, b n ≤ f x n

theorem continuum_small (hp : CardinalCountableColorRamsey theta) :
    #(Set ℕ) < mu := by
  rw [mk_set,mk_nat,two_power_aleph0]
  have h : 𝔠 < theta := lt_of_not_ge fun e => under_continuum e hp
  refine lt_of_le_of_ne (Order.lt_succ_iff.mp (h.trans_eq theta_eq)) ?_
  intro eq
  have e : ℵ₀ < ((2 : Cardinal.{0}) ^ ℵ₀).ord.cof :=
    lt_cof_ord_power le_rfl one_lt_two
  rw [two_power_aleph0,eq,mu,ord_aleph,cof_omega isSuccLimit_omega0,cof_omega0] at e
  exact lt_irrefl _ e

theorem TailCofinal.along (hf : TailCofinal f) (fd : D ≤ atTop) :
    CofinalAlong D f := by
  intro b
  obtain ⟨t,ht⟩ := hf b
  exact ⟨t,fun x hx => (eventually_atTop.mpr (ht x hx)).filter_mono fd⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K L : ℕ → Cardinal.{0}} {S : Set ℕ}

def Control (K : ℕ → Cardinal.{0}) (S : Set ℕ) : Prop :=
  ∀ v : Label → VectorOn K, ∃ b : VectorOn K, ∀ x, ∃ m, ∀ n ≥ m,
    n ∈ S → v x n < b n

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

noncomputable def FiniteFactors (n : ℕ) := level (n + 1)

def BoundedOn {K : ℕ → Cardinal.{0}} (v : Label → VectorOn K) (S : Set ℕ) : Prop :=
  ∃ b : VectorOn K, ∀ x, ∃ m, ∀ n ≥ m, n ∈ S → v x n < b n

variable {K : ℕ → Cardinal.{0}}

theorem universal_family (hc : 𝔠 < theta) (hs : ∀ n, ℵ₀ ≤ K n) :
    ∃ v : Label → VectorOn K, ∀ S, BoundedOn v S → Control K S := by
  classical
  let I := {S : Set ℕ | ¬ Control K S}
  have bad (s : I) : ∃ w : Label → VectorOn K, ¬ BoundedOn w s.val :=
    not_forall.mp s.property
  choose w hw using bad
  have size : #I ≤ theta := (mk_set_le _).trans (by
    rw [mk_set,mk_nat,two_power_aleph0]
    exact hc.le)
  obtain ⟨e⟩ := (Cardinal.le_def (I × Label) Label).mp (by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (mul_le_mul_left size theta).trans_eq (mul_eq_self theta_regular.aleph0_le))
  let d : VectorOn K := fun n => Classical.choice (pt_nonempty (hs n))
  let v := Function.extend e (fun p => w p.1 p.2) (fun _ => d)
  refine ⟨v,fun S h => ?_⟩
  by_contra no
  let i : I := ⟨S,no⟩
  apply hw i
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun x => ?_⟩
  have eq : v (e (i,x)) = w i x := e.injective.extend_apply _ _ _
  simpa only [eq] using hb (e (i,x))

theorem rows_above (u : Label → VectorOn FiniteFactors) :
    ∃ F : Rows, ∀ x n, u x n ≤ F.val x n := by
  classical
  obtain ⟨L,_⟩ := roster_exists
  let R := ∀ i, Digit i
  have step (z : Label) (p : ∀ x, x < z → R) (i : ℕ) :
      ∃ d : Digit i, u z i ≤ d ∧ ∀ x : L.earlier i z,
        p x.val (L.below i z x.property) i < d := by
    obtain ⟨a,ha⟩ := above_image (fun x : L.earlier i z => p x.val
      (L.below i z x.property) i) (by
        change #(L.earlier i z) < Order.cof (level (i+1)).ord.ToType
        rw [cof_toType,(reg_level_succ i).cof_ord,level_succ]
        exact (L.small i z).trans_lt (Order.lt_succ _))
    exact ⟨max (u z i) a,le_max_left _ _,fun x => (ha x).trans_le (le_max_right _ _)⟩
  choose f low high using step
  let v := wellFounded_lt.fix (C := fun _ : Label => R) f
  have eq (z) : v z = f z (fun y _ => v y) := WellFounded.fix_eq _ _ _
  refine ⟨⟨v,?_⟩,?_⟩
  · intro x z hx
    obtain ⟨m,hm⟩ := L.ready x z hx
    refine ⟨m,fun i hi => ?_⟩
    rw [eq z]
    exact high z (fun y _ => v y) i ⟨x,hm i hi⟩
  intro x n
  change u x n ≤ v x n
  rw [eq x]
  exact low x (fun y _ => v y) n

theorem universal_rows (hc : 𝔠 < theta) :
    ∃ F : Rows, ∀ S, BoundedOn (K := FiniteFactors) F.val S → Control FiniteFactors S := by
  obtain ⟨u,hu⟩ := universal_family (K := FiniteFactors) hc (fun _ => level_infinite _)
  obtain ⟨F,le⟩ := rows_above u
  refine ⟨F,fun S h => hu S ?_⟩
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun x => ?_⟩
  obtain ⟨m,hm⟩ := hb x
  exact ⟨m,fun n hn e => (le x n).trans_lt (hm n hn e)⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {F : Rows} {g : Caps}

def CoversOn (f : Label → VectorOn K) (S : Set ℕ) : Prop :=
  ∀ v : VectorOn K, ∃ x m, ∀ n ≥ m, n ∈ S → v n < f x n

def IsSupport (K : ℕ → Cardinal.{0}) (B : Set ℕ) : Prop :=
  (∃ f : Label → VectorOn K, CoversOn f B) ∧ Control K Bᶜ

theorem Rows.Exact.covers_top (h : F.Exact g) :
    CoversOn (K := FiniteFactors) F.val {n | g n = ⊤} := by
  classical
  intro v
  obtain ⟨a⟩ := pt_nonempty theta_regular.aleph0_le
  let V : ∀ n, Digit n := v
  let b (n) : Cap n := if g n = ⊤ then ↑(V n) else F.atCap a n
  obtain ⟨m,hm⟩ := h.1 a
  have small (n) (hn : m ≤ n) : b n < g n := by
    by_cases e : g n = ⊤
    · rw [show b n = ↑(V n) from if_pos e,e]
      exact WithTop.coe_lt_top _
    rw [show b n = F.atCap a n from if_neg e]
    exact hm n hn
  obtain ⟨x,l,hl⟩ := h.2 b ⟨m,small⟩
  refine ⟨x,l,fun n hn e => ?_⟩
  have eq : b n = ↑(V n) := if_pos e
  exact WithTop.coe_lt_coe.mp (eq ▸ hl n hn : (↑(V n) : Cap n) < F.atCap x n)

theorem Rows.bounded_below_top (h : F.Upper g) :
    BoundedOn (K := FiniteFactors) F.val {n | g n = ⊤}ᶜ := by
  have ex (n) : ∃ d : Digit n, ∀ x, g n ≠ ⊤ → F.atCap x n < g n → F.val x n < d := by
    cases g n with
    | none =>
      obtain ⟨d⟩ := pt_nonempty (level_infinite (n+1))
      exact ⟨d,fun _ e => (e rfl).elim⟩
    | some d => exact ⟨d,fun _ _ lt => WithTop.coe_lt_coe.mp lt⟩
  choose d hd using ex
  refine ⟨d,fun x => ?_⟩
  obtain ⟨m,hm⟩ := h x
  exact ⟨m,fun n hn e => hd n x e (hm n hn)⟩

theorem level_support (hc : 𝔠 < theta) :
    ∃ (B : Set ℕ) (F : Rows), CoversOn (K := FiniteFactors) F.val B ∧
      Control FiniteFactors Bᶜ := by
  obtain ⟨F,hF⟩ := universal_rows hc
  obtain ⟨g,hg⟩ := F.exact_bound hc
  exact ⟨_,F,hg.covers_top,hF _ (Rows.bounded_below_top hg.1)⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K} {S B T : Set ℕ}

theorem IsSupport.filter_mem (h : IsSupport K B) {D : Filter ℕ}
    (fd : D ≤ Filter.atTop) :
    (∃ f : Label → VectorOn K, CofinalAlong D f) → B ∈ D := by
  rintro ⟨g,hg⟩
  obtain ⟨b,hb⟩ := h.2 g
  obtain ⟨t,ht⟩ := hg b
  obtain ⟨x,lt⟩ := Windows.later_point theta_regular.aleph0_le t
  obtain ⟨m,hm⟩ := hb x
  exact ((ht x lt).and ((Filter.eventually_ge_atTop m).filter_mono fd)).mono
    fun n hn => Classical.byContradiction fun e => (hm n hn.2 e).not_ge hn.1

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K}
  {B : Set ℕ} {D : Filter ℕ} {J : ℕ → ℕ}

theorem lift_vector (hs : ∀ n, ℵ₀ ≤ K n) (hj : StrictMono J)
    (b : VectorOn (K ∘ J)) : ∃ v : VectorOn K, ∀ i, b i = v (J i) := by
  have ext (k : ℕ) : ∃ v : Pt (K k), ∀ i (e : J i = k), (e ▸ (b i : Pt (K (J i)))) = v := by
    by_cases h : ∃ i, J i = k
    · obtain ⟨i,rfl⟩ := h
      refine ⟨b i,fun j e => ?_⟩
      cases hj.injective e
      rfl
    obtain ⟨a⟩ := pt_nonempty (hs k)
    exact ⟨a,fun i e => (h ⟨i,e⟩).elim⟩
  choose v hv using ext
  exact ⟨v,fun i => hv _ i rfl⟩

theorem CoversOn.precomp (h : CoversOn f B) (hs : ∀ n, ℵ₀ ≤ K n)
    (hj : StrictMono J) :
    CoversOn (K := K ∘ J) (fun x i => f x (J i)) (J ⁻¹' B) := by
  intro v
  obtain ⟨w,hw⟩ := lift_vector hs hj v
  obtain ⟨x,m,hm⟩ := h w
  exact ⟨x,m,fun n hn e => (hw n).trans_lt (hm _ (hn.trans (hj.id_le n)) e)⟩

theorem Control.precomp (h : Control K B) (hs : ∀ n, ℵ₀ ≤ K n)
    (hj : StrictMono J) : Control (K ∘ J) (J ⁻¹' B) := by
  intro v
  choose w hw using fun x => lift_vector hs hj (v x)
  obtain ⟨b,hb⟩ := h w
  refine ⟨fun i => b (J i),fun x => ?_⟩
  obtain ⟨m,hm⟩ := hb x
  exact ⟨m,fun n hn e => (hw x n).trans_lt (hm _ (hn.trans (hj.id_le n)) e)⟩

theorem IsSupport.precomp (h : IsSupport K B) (hs : ∀ n, ℵ₀ ≤ K n)
    (hj : StrictMono J) : IsSupport (K ∘ J) (J ⁻¹' B) := by
  obtain ⟨⟨f,hf⟩,ctl⟩ := h
  exact ⟨⟨_,hf.precomp hs hj⟩,ctl.precomp hs hj⟩

theorem IsSupport.filter_iff (h : IsSupport K B) (hg : Growing (fun n => Pt (K n)))
    (fd : D ≤ atTop) : (∃ f : Label → VectorOn K, CofinalAlong D f) ↔ B ∈ D := by
  refine ⟨h.filter_mem fd,fun e => ?_⟩
  obtain ⟨f,hf⟩ := h.1
  obtain ⟨g,hg'⟩ := hg.raise f
  refine ⟨g,fun b => ?_⟩
  obtain ⟨x,m,hm⟩ := hf b
  refine ⟨x,fun z xz => ?_⟩
  obtain ⟨l,hl⟩ := hg' x z xz
  filter_upwards [e,(eventually_ge_atTop (max m l)).filter_mono fd] with n en hn
  obtain ⟨mn,ln⟩ := max_le_iff.mp hn
  exact (hm n mn en).le.trans (hl n ln)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168
variable {B : Set ℕ} {K : ℕ → Cardinal.{0}} {J : ℕ → ℕ}

theorem finite_index {c : Cardinal.{0}} (large : ℵ₀ < c) (small : c < mu) :
    ∃ i, c = FiniteFactors i := by
  obtain ⟨m,hm⟩ := exists_level small
  have h0 : level 0 < c := by simpa only [level,Nat.cast_zero,aleph_zero] using large
  clear small
  induction m with
  | zero => exact (h0.not_ge hm).elim
  | succ i ih =>
    rcases le_or_gt c (level i) with h | h
    · exact ih h
    exact ⟨i,hm.antisymm ((level_succ _).trans_le (Order.succ_le_iff.mpr h))⟩

theorem RegularList.indices (reg : RegularList K) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ K = FiniteFactors ∘ J := by
  choose J hJ using fun n => finite_index (reg.2.1 n) (reg.2.2.1 n)
  refine ⟨J,fun i j ij => lt_of_not_ge fun e => (reg.1 ij).not_ge ?_,funext hJ⟩
  rw [hJ,hJ]
  exact level_mono (Nat.add_le_add_right e 1)

theorem IsSupport.subsequence (h : IsSupport FiniteFactors B) (hj : StrictMono J) :
    (∃ f : Label → VectorOn (FiniteFactors ∘ J), TailCofinal f) ↔
      ∃ m, ∀ n ≥ m, J n ∈ B := by
  have sub := h.precomp (fun _ => level_infinite _) hj
  have hg : Growing (fun n => Pt ((FiniteFactors ∘ J) n)) :=
    growing_points (fun n => reg_level_succ _)
      (fun n => (level_mono (hj.id_le n)).trans_lt
        ((Order.lt_succ _).trans_eq (level_succ _).symm))
  constructor
  · rintro ⟨f,hf⟩
    have mem := sub.filter_mem (D := atTop) le_rfl ⟨f,hf.along le_rfl⟩
    exact eventually_atTop.mp (show ∀ᶠ n in atTop, J n ∈ B from mem)
  intro he
  have mem : J ⁻¹' B ∈ (atTop : Filter ℕ) := eventually_atTop.mpr he
  obtain ⟨f,hf⟩ := (sub.filter_iff hg le_rfl).mpr mem
  refine ⟨f,fun b => ?_⟩
  obtain ⟨t,ht⟩ := hf b
  exact ⟨t,fun x tx => eventually_atTop.mp (ht x tx)⟩

theorem IsSupport.unbounded (h : IsSupport FiniteFactors B) (hc : 𝔠 < theta) :
    ∀ t, ∃ n ∈ B, t ≤ n := by
  obtain ⟨K,inc,large,small,reg,hf⟩ := factors_exist hc
  have hr : RegularList K := ⟨inc,large,small,reg⟩
  obtain ⟨J,hj,rfl⟩ := hr.indices
  obtain ⟨m,hm⟩ := (h.subsequence hj).mp hf
  exact fun t => ⟨_,hm (max m t) (le_max_left _ _),
    (le_max_right _ _).trans (hj.id_le _)⟩

theorem all_factors (hc : 𝔠 < theta) :
    ∃ B, IsSupport FiniteFactors B ∧ (∀ t, ∃ n ∈ B, t ≤ n) ∧
      ∀ J : ℕ → ℕ, StrictMono J →
        ((∃ f : Label → VectorOn (FiniteFactors ∘ J), TailCofinal f) ↔
          ∃ m, ∀ n ≥ m, J n ∈ B) := by
  obtain ⟨B,F,cof,ctl⟩ := level_support hc
  have h : IsSupport FiniteFactors B := ⟨⟨_,cof⟩,ctl⟩
  exact ⟨B,h,h.unbounded hc,fun _ => h.subsequence⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

abbrev Letter (n : ℕ) := Pt (level n)

abbrev WordsAtLevels := ∀ n, Set (Letter n)

namespace Down

structure Codes where
  put : Label → ∀ n, Letter (n+1) → Letter n
  get : Label → ∀ n, Letter n → Letter (n+1)

theorem one (n : ℕ) (d : Digit n) :
    ∃ (p : Digit n → Letter n) (q : Letter n → Digit n), ∀ a < d, q (p a) = a := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def (Set.Iio d) (Letter n)).mp
    ((Order.lt_succ_iff.mp ((initial_lt d).trans_eq (level_succ n))).trans_eq
      (mk_ord_toType _).symm)
  obtain ⟨a⟩ := pt_nonempty (level_infinite n)
  let p (t : Digit n) := if h : t < d then e ⟨t,h⟩ else a
  refine ⟨p,Function.extend e Subtype.val (fun _ => d),fun t ht => ?_⟩
  rw [show p t = e ⟨t,ht⟩ from dif_pos ht,e.injective.extend_apply]

end Down
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Down

theorem frequent (L : Roster) (x : Letter 1 → Label) :
    ∃ l z, ∀ i, ∃ j > i, x j ∈ L.earlier l z := by
  obtain ⟨z,hz⟩ := small_initial_segment theta_regular (Set.range x)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt ((level_lt_mu 1).trans mu_lt_theta)))
  by_contra! bad
  choose t ht using fun l => bad l z
  obtain ⟨j,hj⟩ : ∃ j, ∀ l, t l < j := by
    apply above_image t
    rw [cof_toType,(reg_level_succ 0).cof_ord,mk_nat,level_succ]
    exact (level_infinite 0).trans_lt (Order.lt_succ _)
  obtain ⟨m,hm⟩ := L.ready _ _ (hz _ (Set.mem_range_self j))
  exact ht m j (hj m) (hm m le_rfl)

end Erdos1168.Down
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Down
variable {C : Codes} {m l k : ℕ} {S : Set Label}

def box (C : Codes) (m : ℕ) (S : Set Label) : WordsAtLevels
  | 0 => Set.univ
  | n+1 => if m ≤ n then ⋃ x : S, C.get x.val n '' box C m S n else Set.univ

theorem box_small (hS : #S ≤ level l) (n) :
    #(box C m S n) ≤ level (max m l) := by
  have full (i) (hi : i ≤ m) : #(Set.univ : Set (Letter i)) ≤ level (max m l) := by
    rw [mk_univ,mk_ord_toType]
    exact level_mono (hi.trans (le_max_left _ _))
  induction n with
  | zero => exact full 0 (Nat.zero_le _)
  | succ n ih =>
    rw [box]
    split
    · exact bounded_union (level_infinite _) (hS.trans (level_mono (le_max_right _ _)))
        _ (fun _ => mk_image_le.trans ih)
    next hn => exact full _ (Nat.lt_of_not_ge hn)

end Erdos1168.Down
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ClubTests
variable {V : Type} [LinearOrder V] [WellFoundedLT V]

def ClosedAt (u : V → V) (d : V) : Prop := ∀ t < d, u t < d

theorem least_bound (S : Set V) (b : V) (h : ∀ a ∈ S, a ≤ b) :
    ∃ d ≤ b, (∀ a ∈ S, a ≤ d) ∧ ∀ t < d, ∃ a ∈ S, t < a := by
  let U := {d : V | ∀ a ∈ S, a ≤ d}
  obtain ⟨d,hd,hm⟩ := wellFounded_lt.has_min U ⟨b,h⟩
  refine ⟨d,le_of_not_gt (hm b h),hd,fun t ht => ?_⟩
  by_contra! bad
  exact hm t bad ht

variable {ρ : Cardinal.{0}}
end Erdos1168.ClubTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

abbrev Table := ℕ → WordsAtLevels

abbrev Row := VectorOn FiniteFactors

def Small (X : Table) : Prop := ∀ k j, #(X k j) ≤ level k

def Through (B : Set ℕ) (k j : ℕ) : Prop :=
  ∀ n, k ≤ n → n < j → n ∈ B

def Contains (B : Set ℕ) (Y X : Table) : Prop :=
  ∃ m, ∀ k ≥ m, ∀ j, Through B k j → X k j ⊆ Y k j

def Above (B : Set ℕ) (X : Table) (d : Row) : Prop :=
  ∃ m, ∀ n ≥ m, n ∈ B → ∀ k ≤ n, ∀ a ∈ X k (n+1), a < d n

variable {B : Set ℕ} {X : Table} {I : Type}

theorem bound (hx : Small X) :
    ∃ b : Row, ∀ n, ∀ k ≤ n, ∀ a ∈ X k (n+1), a < b n := by
  have ex (n : ℕ) : ∃ t : Digit n, ∀ k ≤ n, ∀ a ∈ X k (n+1), a < t := by
    let S (i : Set.Iic n) := X i.val (n+1)
    have sm : #(⋃ i, S i) ≤ level n :=
      bounded_union (level_infinite n) ((mk_set_le _).trans (mk_nat.trans_le
        (level_infinite n))) _ (fun i => (hx _ _).trans (level_mono i.property))
    obtain ⟨t,ht⟩ := small_initial_segment (reg_level_succ n) _ (sm.trans_lt
      ((Order.lt_succ _).trans_eq (level_succ n).symm))
    exact ⟨t,fun k kn a ha => ht a (Set.mem_iUnion.mpr ⟨⟨k,kn⟩,ha⟩)⟩
  choose b hb using ex
  exact ⟨b,hb⟩

def Available (B : Set ℕ) (I : Type) (D : Set Row) : Prop :=
  ∀ X : I → Table, (∀ i, Small (X i)) → ∃ d ∈ D, ∀ i, Above B (X i) d

theorem of_cover {f : Label → Row} (hf : CoversOn (K := FiniteFactors) f B) :
    Available B Unit (Set.range f) := by
  intro X hx
  obtain ⟨b,hb⟩ := bound (hx ())
  obtain ⟨x,m,hm⟩ := hf b
  refine ⟨_,Set.mem_range_self x,?_⟩
  rintro ⟨⟩
  exact ⟨m,fun n hn h k kn a ha => (hb n k kn a ha).trans (hm n hn h)⟩

structure Codec where
  put : ∀ n, Digit n → Letter (n+1) → Letter n
  get : ∀ n, Digit n → Letter n → Letter (n+1)
  good : ∀ n d, ∀ a < d, get n d (put n d a) = a

theorem codec : Nonempty Codec := by
  choose p q h using Down.one
  exact ⟨p,q,h⟩

def Codec.codes (C : Codec) (f : Label → Row) : Down.Codes :=
  ⟨fun x n => C.put n (f x n),fun x n => C.get n (f x n)⟩

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

structure Step (I : Type) where
  Y : I → Table
  d : Row

variable {B : Set ℕ} {I : Type} {D : Set Row} {X : I → Table}
  {C : Codec} {v : Letter 1 → Step I}

structure Chain (C : Codec) (B : Set ℕ) (X : I → Table) (v : Letter 1 → Step I) : Prop where
  covers : ∀ i u k n, X u k n ⊆ (v i).Y u k n
  above : ∀ i u, Above B ((v i).Y u) (v i).d
  passes : ∀ i j, i < j → ∀ u k n,
    C.put n ((v i).d n) '' (v i).Y u k (n+1) ⊆ (v j).Y u k n

theorem chain (h : Available B I D) (C : Codec) (hx : ∀ u, Small (X u)) :
    ∃ v : Letter 1 → Step I, (∀ i, (v i).d ∈ D) ∧ Chain C B X v := by
  classical
  let N := {s : Step I // s.d ∈ D ∧ (∀ u, Small (s.Y u)) ∧
    (∀ u, Above B (s.Y u) s.d) ∧ ∀ u k n, X u k n ⊆ s.Y u k n}
  have step (j : Letter 1) (p : ∀ i, i < j → N) :
      ∃ b : N, ∀ i (e : i < j) u k n,
        C.put n ((p i e).val.d n) '' (p i e).val.Y u k (n+1) ⊆ b.val.Y u k n := by
    let S (u : I) (k n : ℕ) (i : Set.Iio j) :=
      let r := (p i.val i.property).val
      C.put n (r.d n) '' r.Y u k (n+1)
    let Y (u : I) (k n : ℕ) := X u k n ∪ ⋃ i, S u k n i
    have size (u) : Small (Y u) := by
      intro k n
      have hi : #(Set.Iio j) ≤ level k :=
        (Order.lt_succ_iff.mp ((initial_lt j).trans_eq (level_succ 0))).trans
          (level_mono (Nat.zero_le _))
      have le := bounded_union (level_infinite k) hi (S u k n)
        (fun i => mk_image_le.trans ((p i.val i.property).property.2.1 u k (n+1)))
      exact (mk_union_le _ _).trans ((add_le_add (hx u k n) le).trans_eq
        (add_eq_self (level_infinite k)))
    obtain ⟨d,hd,ok⟩ := h Y size
    exact ⟨⟨⟨Y,d⟩,hd,size,ok,fun _ _ _ _ ha => .inl ha⟩,
      fun i e _ _ _ _ ha => .inr (Set.mem_iUnion.mpr ⟨⟨i,e⟩,ha⟩)⟩
  choose f hf using step
  let p := wellFounded_lt.fix (C := fun _ : Letter 1 => N) f
  have eq (j) : p j = f j (fun i _ => p i) := WellFounded.fix_eq _ _ _
  let v (j) := (p j).val
  refine ⟨v,fun i => (p i).property.1,fun i => (p i).property.2.2.2,
    fun i => (p i).property.2.2.1,fun i j ij => ?_⟩
  unfold v
  rw [eq j]
  exact hf j (fun k _ => p k) i ij

theorem common_delay {Q : Letter 1 → Prop} (hq : ∀ i, ∃ j > i, Q j)
    (h : Chain C B X v) (u : I) :
    ∃ m, ∀ i, ∃ j > i, Q j ∧ ∀ n ≥ m, n ∈ B → ∀ k ≤ n,
      ∀ a ∈ (v j).Y u k (n+1), a < (v j).d n := by
  by_contra! bad
  choose i hi using bad
  obtain ⟨r,hr⟩ : ∃ r, ∀ m, i m < r := by
    apply above_image i
    rw [cof_toType,(reg_level_succ 0).cof_ord,mk_nat,level_succ]
    exact (level_infinite 0).trans_lt (Order.lt_succ _)
  obtain ⟨j,hj,ok⟩ := hq r
  obtain ⟨m,hm⟩ := h.above j u
  obtain ⟨n,hn,mem,k,kn,a,ha,no⟩ := hi m j ((hr m).trans hj) ok
  exact no (hm n hn mem k kn a ha)

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths
variable {B : Set ℕ} {I : Type} {X : I → Table}
  {C : Codec} {v : Letter 1 → Step I} {f : Label → Row}

def names (L : Roster) (z : Label) (k : ℕ) :=
  ⋃ i : Set.Iic k, L.earlier i.val z

theorem names_size (L : Roster) (z : Label) (k : ℕ) :
    #(names L z k) ≤ level k :=
  bounded_union (level_infinite k) ((mk_set_le _).trans
    (mk_nat.trans_le (level_infinite k))) _
    (fun i => (L.small _ _).trans (level_mono i.property))

def read (C : Codec) (f : Label → Row) (L : Roster) (z : Label) : Table :=
  fun k => Down.box (C.codes f) k (names L z k)

theorem read_small (C : Codec) (f : Label → Row) (L : Roster) (z : Label) :
    Small (read C f L z) := by
  intro k j
  simpa only [read,max_self] using
    Down.box_small (C := C.codes f) (m := k) (names_size L z k) j

theorem Chain.read_all (h : Chain C B X v) (L : Roster)
    (lab : ∀ i, (v i).d ∈ Set.range f) :
    ∃ z, ∀ u, Contains B (read C f L z) (X u) := by
  choose x hx using lab
  obtain ⟨l,z,freq⟩ := Down.frequent L x
  refine ⟨z,fun u => ?_⟩
  obtain ⟨m,hm⟩ := common_delay freq h u
  refine ⟨max l m,fun k hk j good => ?_⟩
  obtain ⟨lk,mk⟩ := max_le_iff.mp hk
  let Good (i : Letter 1) := x i ∈ L.earlier l z ∧ ∀ n ≥ m, n ∈ B →
    ∀ s ≤ n, ∀ a ∈ (v i).Y u s (n+1), a < (v i).d n
  have step (n) (ok : Through B k n) (i) (hi : Good i) :
      (v i).Y u k n ⊆ Down.box (C.codes f) k (names L z k) n := by
    induction n generalizing i with
    | zero => exact Set.subset_univ _
    | succ n ih =>
      rw [Down.box]
      split
      next ge =>
        intro a ha
        obtain ⟨r,ir,hr⟩ := hm i
        have sub : Through B k n := fun t kt tn => ok t kt (Nat.lt_succ_of_lt tn)
        have mem := h.passes i r ir u k n
          (Set.mem_image_of_mem (C.put n ((v i).d n)) ha)
        have back := C.good n ((v i).d n) a
          (hi.2 n (mk.trans ge) (ok n ge (Nat.lt_succ_self _)) k ge a ha)
        have label : x i ∈ names L z k :=
          Set.mem_iUnion.mpr ⟨⟨l,lk⟩,hi.1⟩
        refine Set.mem_iUnion.mpr ⟨⟨x i,label⟩,_,ih sub r hr mem,?_⟩
        change C.get n (f (x i) n) _ = a
        rwa [hx]
      next => exact Set.subset_univ _
  obtain ⟨i⟩ := pt_nonempty (level_infinite 1)
  obtain ⟨r,_,hr⟩ := hm i
  exact (h.covers r u k j).trans (step j good r hr)

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

def Covers (B : Set ℕ) : Prop :=
  ∃ Y : Label → Table, (∀ z, Small (Y z)) ∧
    ∀ X : Table, Small X → ∃ z, Contains B (Y z) X

variable {B : Set ℕ} {f : Label → Row}

theorem covers (h : CoversOn (K := FiniteFactors) f B) : Covers B := by
  obtain ⟨C⟩ := codec
  obtain ⟨L,_⟩ := roster_exists
  refine ⟨read C f L,read_small C f L,fun X small => ?_⟩
  obtain ⟨v,lab,hv⟩ := chain (X := fun _ => X) (of_cover h) C (fun _ => small)
  obtain ⟨z,hz⟩ := hv.read_all L lab
  exact ⟨z,hz ()⟩

theorem one_step (X : Table) (small : Small X) :
    ∃ b : Row, ∀ n, ∀ a ∈ X n (n+1), a < b n := by
  obtain ⟨b,hb⟩ := bound small
  exact ⟨b,fun n => hb n n le_rfl⟩

def singles (v : Row) : Table
  | _,0 => ∅
  | _,n+1 => {v n}

theorem singles_small (v : Row) : Small (singles v) := by
  rintro k (_|n)
  · simp [singles]
  exact (mk_singleton (v n)).trans_le (one_le_aleph0.trans (level_infinite k))

theorem through_one {n : ℕ} (h : n ∈ B) : Through B n (n+1) := by
  intro i hi lt
  exact (le_antisymm hi (Nat.le_of_lt_succ lt)) ▸ h

theorem covers_iff : Covers B ↔ ∃ f : Label → Row, CoversOn (K := FiniteFactors) f B := by
  refine ⟨?_,fun ⟨_,hf⟩ => covers hf⟩
  rintro ⟨Y,hy,hit⟩
  choose b hb using fun z => one_step _ (hy z)
  refine ⟨b,fun v => ?_⟩
  obtain ⟨z,m,hm⟩ := hit _ (singles_small v)
  exact ⟨z,m,fun n hn h => hb z n _ (hm n hn _ (through_one h) (Set.mem_singleton _))⟩

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168.Widths
variable {I : Type} {k t : I → ℕ} {B : Set ℕ} {D : Filter I}

abbrev Entry (k t : ℕ) := {s : Set (Letter t) // #s ≤ level k}

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

abbrev Part (B : Set ℕ) (k : ℕ) :=
  ∀ j : {t | Through B k t}, Entry k j.val

variable {B : Set ℕ}

def project {Y : Table} (sm : Small Y) (B : Set ℕ) (k : ℕ) : Part B k :=
  fun j => ⟨Y k j.val,sm k _⟩

theorem directed (B : Set ℕ) : Growing (Part B) := by
  intro k S h
  let U (j : {t | Through B k t}) := ⋃ y : S, (y.val j).val
  have sm (j) : #(U j) ≤ level k :=
    bounded_union (level_infinite k) h _ (fun y => (y.val j).property)
  exact ⟨fun j => ⟨_,sm j⟩,fun y hy j _ ha => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,ha⟩⟩

theorem parts_cofinal (h : Covers B) :
    ∃ w : Label → ∀ k, Part B k, TailCofinal w := by
  classical
  obtain ⟨Y,small,hit⟩ := h
  obtain ⟨w,hw⟩ := (directed B).raise (fun x => project (small x) B)
  refine ⟨w,fun X => ?_⟩
  let U (k j : ℕ) : Set (Letter j) := if e : Through B k j then (X k ⟨j,e⟩).val else ∅
  have size : Small U := by
    intro k j
    unfold U
    split
    · exact (X k _).property
    simp
  obtain ⟨x,m,hm⟩ := hit _ size
  refine ⟨x,fun z xz => ?_⟩
  obtain ⟨l,hl⟩ := hw x z xz
  refine ⟨max m l,fun k hk j => ?_⟩
  obtain ⟨mk,lk⟩ := max_le_iff.mp hk
  have sub := hm k mk j.val j.property
  unfold U at sub
  rw [dif_pos (show Through B k j.val from j.property)] at sub
  exact le_trans (show X k j ≤ project (small x) B k j from sub) (hl k lk j)

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.RowTests
variable {σ τ : Cardinal.{0}}

abbrev Rule (σ : Cardinal.{0}) := Pt σ → Pt σ

end Erdos1168.RowTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.RowTests
open ClubTests
variable {σ : Cardinal.{0}}

def stationary (S : Set (Pt σ)) : Prop :=
  ∀ f : Rule σ, ∀ b, ∃ s ∈ S, b < s ∧ ClosedAt f s

end Erdos1168.RowTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Holes

theorem full_fibre {I : Type} {A : Set Label} (big : #A = theta)
    (r : Label → I) (sm : #I < theta) : ∃ i, #{y ∈ A | r y = i} = theta := by
  let F (i) := {y ∈ A | r y = i}
  by_contra! no
  have bad := small_union theta_regular sm F (fun i =>
    lt_of_le_of_ne ((mk_set_le _).trans_eq (mk_ord_toType _)) (no i))
  exact big.not_lt ((mk_le_mk_of_subset
    (show A ⊆ ⋃ i, F i from fun y hy => Set.mem_iUnion.mpr ⟨r y,hy,rfl⟩)).trans_lt bad)

end Erdos1168.Holes
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Assignments

theorem skipping (t : Label → Label) :
    ∃ p : Label → Label, StrictMono p ∧ ∀ x y, x < y → t (p x) < p y := by
  have step (y : Label) (f : ∀ x, x < y → Label) :
      ∃ z, ∀ x (e : x < y), max (f x e) (t (f x e)) < z := by
    let g (x : Set.Iio y) := max (f x.val x.property) (t (f x.val x.property))
    obtain ⟨z,hz⟩ := small_initial_segment theta_regular
      (Set.range g) (mk_range_le.trans_lt (initial_lt y))
    exact ⟨z,fun x e => hz _ (Set.mem_range_self (f := g) ⟨x,e⟩)⟩
  choose g hg using step
  let p := wellFounded_lt.fix (C := fun _ : Label => Label) g
  have eq (y) : p y = g y (fun k _ => p k) := WellFounded.fix_eq _ _ _
  have both (x y : Label) (xy : x < y) : p x < p y ∧ t (p x) < p y := by
    rw [eq y]
    exact max_lt_iff.mp (hg y (fun k _ => p k) x xy)
  exact ⟨p,fun _ _ lt => (both _ _ lt).1,fun _ _ lt => (both _ _ lt).2⟩

end Erdos1168.Assignments
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Ladders
variable {ρ τ : Cardinal.{0}} {V : Type} [LinearOrder V]

structure Reaches (b : Pt ρ → V) (d : V) : Prop where
  inc : StrictMono b
  low : ∀ i, b i < d
  rise : ∀ a < d, ∃ i, a < b i

theorem next_index (hr : ρ.IsRegular) (i : Pt ρ) : ∃ j, i < j := by
  obtain ⟨j,hj⟩ := small_initial_segment hr _ (closed_initial_lt hr.aleph0_le i)
  exact ⟨j,hj i (Set.mem_Iic.mpr le_rfl)⟩

theorem endpoint (hr : ρ.IsRegular) (ht : τ.IsRegular) (lt : ρ < τ)
    {b : Pt ρ → Pt τ} (inc : StrictMono b) :
    ∃ d, Reaches b d := by
  obtain ⟨w,hw⟩ := small_initial_segment ht (Set.range b)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt))
  obtain ⟨d,_,up,top⟩ := ClubTests.least_bound (Set.range b) w (fun a ha => (hw a ha).le)
  refine ⟨d,inc,fun i => ?_,fun a ha => ?_⟩
  · obtain ⟨j,ij⟩ := next_index hr i
    exact (inc ij).trans_le (up _ (Set.mem_range_self _))
  obtain ⟨_,⟨i,rfl⟩,lt⟩ := top _ ha
  exact ⟨i,lt⟩

variable {b : Pt ρ → V} {d : V}

theorem Reaches.cof (h : Reaches b d) (hr : ρ.IsRegular) :
    Order.cof (Set.Iio d) = ρ := by
  apply le_antisymm
  · let g (i) : Set.Iio d := ⟨b i,h.low i⟩
    have co : IsCofinal (Set.range g) := by
      intro a
      obtain ⟨i,hi⟩ := h.rise a.val a.property
      exact ⟨_,Set.mem_range_self i,hi.le⟩
    exact (Order.cof_le co).trans (mk_range_le.trans_eq (mk_ord_toType _))
  obtain ⟨S,hS,sz⟩ := Order.exists_cof_eq (Set.Iio d)
  by_contra! lt
  choose g hg using fun x : S => h.rise x.val.val x.val.property
  obtain ⟨i,hi⟩ := small_initial_segment hr (Set.range g)
    (mk_range_le.trans_lt (sz.trans_lt lt))
  obtain ⟨a,ha,le⟩ := hS ⟨b i,h.low i⟩
  exact ((hg ⟨a,ha⟩).trans (h.inc (hi _ (Set.mem_range_self _)))).not_ge le

theorem Reaches.closed (h : Reaches b d) (hr : ρ.IsRegular)
    {u : V → V} (test : ∀ i j, i < j → ∀ x ≤ b i, u x < b j) :
    ClubTests.ClosedAt u d := by
  intro x hx
  obtain ⟨i,hi⟩ := h.rise x hx
  obtain ⟨j,ij⟩ := next_index hr i
  exact (test i j ij x hi.le).trans (h.low j)

end Erdos1168.Ladders
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Ladders
variable {ρ χ : Cardinal.{0}} {I : Type}

theorem inside (hr : ρ.IsRegular) (hc : χ.IsRegular) (lt : ρ < χ)
    (u : Pt χ → Pt χ) :
    ∃ d, Order.cof (Set.Iio d) = ρ ∧ ClubTests.ClosedAt u d := by
  obtain ⟨H,mono,inc,up⟩ := countable_bound hc (hr.aleph0_le.trans_lt lt)
    (fun _ : Unit => u)
  have step (i : Pt ρ) (p : Set.Iio i → Pt χ) : ∃ b, ∀ j, H (p j) < b := by
    apply above_image
    rw [cof_toType,hc.cof_ord]
    exact (initial_lt i).trans lt
  choose F hF using step
  let b := wellFounded_lt.fix (C := fun _ : Pt ρ => Pt χ)
    (fun i r => F i (fun j => r j.val j.property))
  have next (i j) (ij : i < j) : H (b i) < b j := by
    have eq : b j = F j (fun k => b k.val) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact hF j (fun a => b a.val) ⟨i,ij⟩
  have strict : StrictMono b := fun i j ij => (inc _).trans (next i j ij)
  obtain ⟨d,hd⟩ := endpoint hr hc lt strict
  exact ⟨d,hd.cof hr,hd.closed hr (fun i j ij x hx =>
    (up () x).trans_le ((mono hx).trans (next i j ij).le))⟩

end Erdos1168.Ladders
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.RowTests
open ClubTests
variable {ρ τ : Cardinal.{0}} {b : Pt τ}

def Depth (b : Pt τ) (ρ : Cardinal.{0}) : Prop :=
  ∃ p : Pt ρ → Pt τ, StrictMono p ∧ (∀ i, p i < b) ∧ ∀ d < b, ∃ i, d < p i

theorem Depth.bounds (hr : ρ.IsRegular) (h : Depth b ρ)
    {L : Type} (sm : #L < ρ) (v : L → Pt τ) (below : ∀ x, v x < b) :
    ∃ d < b, ∀ x, v x < d := by
  obtain ⟨p,inc,lo,co⟩ := h
  choose i hi using fun x => co _ (below x)
  obtain ⟨j,hj⟩ := small_initial_segment hr (Set.range i) (mk_range_le.trans_lt sm)
  exact ⟨_,lo j,fun x => (hi x).trans (inc (hj _ (Set.mem_range_self x)))⟩

theorem depth_stationary (ht : τ.IsRegular) (hr : ρ.IsRegular) (lt : ρ < τ) :
    stationary {b : Pt τ | Depth b ρ} := by
  intro u a
  obtain ⟨H,mono,inc,big⟩ := countable_bound ht (hr.aleph0_le.trans_lt lt)
    (fun _ : Unit => u)
  obtain ⟨f,_,sep⟩ := grid_choice ht lt (fun _ => Set.univ)
    (fun _ => above_on_row ht.aleph0_le (mk_univ.trans (mk_ord_toType _)))
    (fun _ x => max a (H x))
  let p (i : Pt ρ) := f i a
  have step (i j) (h : i < j) : max a (H (p i)) < p j :=
    sep i a j a (.inr ⟨rfl,h⟩)
  have grows : StrictMono p :=
    fun _ _ h => (inc _).trans ((le_max_right _ _).trans_lt (step _ _ h))
  obtain ⟨t,ht'⟩ := small_initial_segment ht (Set.range p)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt))
  obtain ⟨b,_,ub,top⟩ := least_bound (Set.range p) t (fun _ h => (ht' _ h).le)
  have below (i) : max a (H (p i)) < b := by
    obtain ⟨j,_,ij⟩ := above_on_row hr.aleph0_le
      (S := Set.univ) (mk_univ.trans (mk_ord_toType _)) i
    exact (step i j ij).trans_le (ub _ (Set.mem_range_self j))
  obtain ⟨i⟩ := pt_nonempty hr.aleph0_le
  refine ⟨b,⟨p,grows,fun j => (inc _).trans ((le_max_right _ _).trans_lt (below j)),?_⟩,
    (le_max_left _ _).trans_lt (below i),?_⟩
  · intro d hd
    obtain ⟨_,⟨j,rfl⟩,lt'⟩ := top _ hd
    exact ⟨j,lt'⟩
  intro d hd
  obtain ⟨_,⟨j,rfl⟩,lt'⟩ := top _ hd
  exact (big () d).trans_le ((mono lt'.le).trans
    ((le_max_right _ _).trans (below j).le))

end Erdos1168.RowTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}

abbrev ListAt (σ τ : Cardinal.{0}) := {s : Set (Pt τ) // #s ≤ σ}

def Base (σ τ : Cardinal.{0}) : Prop :=
  ∃ Y : Pt τ → ListAt σ τ, ∀ x, ∃ b, x ≤ Y b

end Erdos1168.ListColumns
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}

theorem same_base (hs : ℵ₀ ≤ σ) : Base σ σ := by
  obtain ⟨z⟩ := pt_nonempty hs
  exact ⟨fun _ => ⟨Set.univ,mk_univ.trans_le (mk_ord_toType _).le⟩,fun x =>
    ⟨z,show x.val ⊆ Set.univ from Set.subset_univ _⟩⟩

theorem base_next {n : ℕ} (le : σ ≤ level n) (base : Base σ (level n)) :
    Base σ (level (n+1)) := by
  have lt : level n < level (n+1) := (Order.lt_succ _).trans_eq (level_succ n).symm
  obtain ⟨Y,hY⟩ := base
  choose p q back using Down.one n
  obtain ⟨e⟩ := (Cardinal.le_def (Letter (n+1) × Letter n) (Letter (n+1))).mp (by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType,mk_ord_toType]
    exact (mul_le_mul_right lt.le _).trans_eq (mul_eq_self (level_infinite _)))
  let W (v : Letter (n+1) × Letter n) : ListAt σ (level (n+1)) :=
    ⟨q v.1 '' (Y v.2).val,mk_image_le.trans (Y v.2).property⟩
  let F := Function.extend e W (fun _ => ⟨∅,by simp⟩)
  refine ⟨F,fun x => ?_⟩
  obtain ⟨d,hd⟩ := small_initial_segment (reg_level_succ n) x.val
    (x.property.trans_lt (le.trans_lt lt))
  let z : ListAt σ (level n) := ⟨p d '' x.val,mk_image_le.trans x.property⟩
  obtain ⟨a,ha⟩ := hY z
  refine ⟨e (d,a),?_⟩
  rw [show F (e (d,a)) = W (d,a) from e.injective.extend_apply _ _ _]
  intro b hb
  exact ⟨p d b,ha (Set.mem_image_of_mem _ hb),back d b (hd _ hb)⟩

theorem finite_base {k t : ℕ} (kt : k ≤ t) : Base (level k) (level t) := by
  induction t, kt using Nat.le_induction with
  | base => exact same_base (level_infinite _)
  | succ n kn ih => exact base_next (level_mono kn) ih

end Erdos1168.ListColumns
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}
variable {η : Cardinal.{0}}

abbrev Area (η ρ τ : Cardinal.{0}) := Pt η × ListAt ρ τ

end Erdos1168.ListColumns
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}
variable {η : Cardinal.{0}}
open Widths

theorem separated_products {B : Set ℕ} (h : IsSupport FiniteFactors B)
    (hp : CardinalCountableColorRamsey theta) :
    ∃ m, ∀ j ≥ m, j ∈ B → ∀ i > j, ∀ t, Through B i t →
      CofinalRamsey (Area (FiniteFactors j) (level i) (level t)) := by
  classical
  have inst (k) : IsDirectedOrder (Part B k) := by
    constructor
    intro a b
    have sm : #({a,b} : Set (Part B k)) ≤ level k :=
      ((Set.finite_singleton b).insert a).countable.le_aleph0.trans (level_infinite _)
    obtain ⟨c,hc⟩ := directed B k _ sm
    exact ⟨c,hc _ (Set.mem_insert _ _),hc _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let _ : ∀ k, IsDirectedOrder (Part B k) := inst
  obtain ⟨w,hw⟩ := parts_cofinal (covers_iff.mpr h.1)
  obtain ⟨m,hm⟩ := late_pairs hp hw
  refine ⟨m,fun j mj hj i ji t ht => ?_⟩
  let q : {u | Through B j u} := ⟨j+1,through_one hj⟩
  let r : {u | Through B i u} := ⟨t,ht⟩
  have small (v : Part B j) : #(v q).val < level (j+1) :=
    (v q).property.trans_lt ((Order.lt_succ _).trans_eq (level_succ _).symm)
  choose a above using fun v : Part B j =>
    small_initial_segment (reg_level_succ j) (v q).val (small v)
  apply ((hm j mj).2 i ji).map (fun v => (a v.1,v.2 r))
  intro x
  let u : Entry j (j+1) := ⟨{x.1},(mk_singleton _).trans_le
    (one_le_aleph0.trans (level_infinite _))⟩
  obtain ⟨z⟩ := pt_nonempty theta_regular.aleph0_le
  let y : Part B j := Function.update (w z j) q u
  let l : Part B i := Function.update (w z i) r x.2
  have eq : y q = u := Function.update_self _ _ _
  have e : l r = x.2 := Function.update_self _ _ _
  refine ⟨(y,l),fun v hv => ⟨?_,e.symm.trans_le (hv.2 r)⟩⟩
  have sub : u.val ⊆ (v.1 q).val := eq.symm.trans_le (hv.1 q)
  exact (above v.1 x.1 (sub (Set.mem_singleton _))).le

end Erdos1168.ListColumns
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

structure Ladder (δ τ : Cardinal.{0}) where
  top : Pt τ
  points : Set (Pt τ)
  below : ∀ x ∈ points, x < top
  high : ∀ S : Set (Pt τ), #S < δ → S ⊆ Set.Iio top →
    ∃ t ∈ points, ∀ x ∈ S, x < t

theorem extract (hd : δ.IsRegular) (ht : τ.IsRegular) (lt : δ < τ)
    (X : Set (Pt τ)) (big : δ ≤ #X) :
    ∃ L : Ladder δ τ, L.points ⊆ X := by
  have le : typeLT (Pt δ) ≤ typeLT X := by
    rw [type_toType]
    exact (ord_le_ord.mpr big).trans (ord_le_type _)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp le
  let f (i : Pt δ) := (e i).val
  have mono : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  let T := {d | ∀ i, f i < d}
  obtain ⟨t,h⟩ := small_initial_segment ht (Set.range f)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt))
  have hn : T.Nonempty := ⟨t,fun i => h _ ⟨i,rfl⟩⟩
  let d := wellFounded_lt.min T hn
  have below : ∀ i, f i < d := wellFounded_lt.min_mem T hn
  have co (a) (ha : a < d) : ∃ i, a ≤ f i := by
    by_contra! no
    exact wellFounded_lt.not_lt_min T (show a ∈ T from no) ha
  refine ⟨⟨d,Set.range f,?_,?_⟩,Set.range_subset_iff.mpr (fun i => (e i).property)⟩
  · rintro _ ⟨i,rfl⟩
    exact below i
  intro S small sub
  choose g hg using fun x : S => co x.val (sub x.property)
  obtain ⟨i,hi⟩ := small_initial_segment hd (Set.range g) (mk_range_le.trans_lt small)
  exact ⟨f i,Set.mem_range_self i,fun x hx =>
    (hg ⟨x,hx⟩).trans_lt (mono (hi _ (Set.mem_range_self _)))⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

theorem union_le {α : Type} {X Y : Set α} (inf : ℵ₀ ≤ ρ)
    (hx : #X ≤ ρ) (hy : #Y ≤ ρ) : #(X ∪ Y : Set α) ≤ ρ :=
  (mk_union_le _ _).trans ((add_le_add hx hy).trans_eq (add_eq_self inf))

variable (L : Pt τ → Ladder δ τ)

def data (B : ListAt ρ τ) : Set (Pt τ) :=
  B.val ∪ (fun q => (L q).top) '' B.val

theorem data_size (inf : ℵ₀ ≤ ρ) (B : ListAt ρ τ) : #(data L B) ≤ ρ :=
  union_le inf B.property (mk_image_le.trans B.property)

structure Heights (L : Pt τ → Ladder δ τ) (ρ : Cardinal.{0}) where
  ht : ListAt ρ τ → Pt τ
  above : ∀ B, ∀ x ∈ data L B, x < ht B

theorem heights (inf : ℵ₀ ≤ ρ) (ht : τ.IsRegular) (lt : ρ < τ) :
    Nonempty (Heights L ρ) := by
  choose h hh using fun B => small_initial_segment ht (data L B)
    ((data_size L inf B).trans_lt lt)
  exact ⟨⟨h,hh⟩⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

def Cofinal (X : Set (ListAt ρ τ)) : Prop := ∀ R, ∃ A ∈ X, R ≤ A

variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    {X : Set (ListAt ρ τ)}

def Witness (R : ListAt ρ τ) (t : Pt τ) (A : ListAt ρ τ) : Prop :=
  R ≤ A ∧ t < H.ht A ∧ t ∉ A.val

def bad (X : Set (ListAt ρ τ)) (R : ListAt ρ τ) : Set (Pt τ) :=
  {t | ¬ ∃ A ∈ X, Witness H R t A}

theorem few (inf : ℵ₀ ≤ ρ) (ht : τ.IsRegular) (room : Order.succ ρ < τ)
    (cof : Cofinal X) (R : ListAt ρ τ) : #(bad H X R) ≤ ρ := by
  by_contra! big
  have le : #(Pt (Order.succ ρ)) ≤ #(bad H X R) :=
    (mk_ord_toType _).trans_le (Order.succ_le_iff.mpr big)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
  let f (i : Pt (Order.succ ρ)) := (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have size : #(Set.range f) = Order.succ ρ :=
    (mk_range_eq _ inj).trans (mk_ord_toType _)
  obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range f) (size.trans_lt room)
  let D : ListAt ρ τ := ⟨R.val ∪ {b},union_le inf R.property
    ((mk_singleton _).trans_le (one_le_aleph0.trans inf))⟩
  obtain ⟨A,hA,sub⟩ := cof D
  have high := H.above A b (.inl (sub (.inr rfl)))
  have incl : Set.range f ⊆ A.val := by
    rintro _ ⟨i,rfl⟩
    by_contra miss
    exact (e i).property ⟨A,hA,fun _ hx => sub (.inl hx),
      (hb _ (Set.mem_range_self i)).trans high,miss⟩
  exact (Order.lt_succ ρ).not_ge
    (size.symm.trans_le ((mk_le_mk_of_subset incl).trans A.property))

theorem avoid (inf : ℵ₀ ≤ ρ) (ht : τ.IsRegular) (room : Order.succ ρ < τ)
    (cof : Cofinal X) (Z : Set (ListAt ρ τ)) (small : #Z < τ) :
    ∃ b, ∀ t, b < t → ∀ R ∈ Z, ∃ A ∈ X, Witness H R t A := by
  let U := ⋃ r : Z, bad H X r.val
  have sm : #U < τ := small_union ht small _ (fun r =>
    (few H inf ht room cof r.val).trans_lt ((Order.lt_succ _).trans room))
  obtain ⟨b,hb⟩ := small_initial_segment ht U sm
  refine ⟨b,fun t h R hr => ?_⟩
  by_contra no
  exact h.asymm (hb t (Set.mem_iUnion.mpr ⟨⟨R,hr⟩,no⟩))

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

def LocalBase (ρ τ : Cardinal.{0}) : Prop :=
  ∀ b : Pt τ, ∃ Z : Set (ListAt ρ τ), #Z < τ ∧
    ∀ R : ListAt ρ τ, R.val ⊆ Set.Iio b → ∃ D ∈ Z, R ≤ D

variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    {X : Set (ListAt ρ τ)}

theorem limit (ht : τ.IsRegular) (t : Pt τ) (Z : Set (ListAt ρ τ)) (small : #Z < τ) :
    ∃ b, ∀ R ∈ Z, (∃ A ∈ X, Witness H R t A) →
      ∃ A ∈ X, Witness H R t A ∧ H.ht A < b := by
  let Y := Z ∩ {R | ∃ A ∈ X, Witness H R t A}
  choose A hA ok using fun r : Y => r.property.2
  obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range (H.ht ∘ A))
    (mk_range_le.trans_lt ((mk_le_mk_of_subset Set.inter_subset_left).trans_lt small))
  refine ⟨b,fun R hr h => ?_⟩
  let r : Y := ⟨R,hr,h⟩
  exact ⟨A r,hA r,ok r,hb _ (Set.mem_range_self r)⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

def row (S : Set (Area η ρ τ)) (i : Pt η) : Set (ListAt ρ τ) := {A | (i,A) ∈ S}

theorem later (he : η.IsRegular) (le : η ≤ ρ)
    {S : Set (Area η ρ τ)} (cof : ∀ p, ∃ x ∈ S, p ≤ x) (j : Pt η) :
    ∃ i, j < i ∧ Cofinal (row S i) := by
  by_contra hn
  have missed (i : Set.Ioi j) : ∃ R, ∀ A ∈ row S i.val, ¬ R ≤ A := by
    by_contra! h
    exact hn ⟨i.val,i.property,h⟩
  choose R miss using missed
  let U := ⋃ i, (R i).val
  have small : #U ≤ ρ := bounded_union (he.aleph0_le.trans le)
    ((mk_set_le _).trans ((mk_ord_toType _).trans_le le)) _ (fun i => (R i).property)
  obtain ⟨v,hv⟩ := small_initial_segment he _ (closed_initial_lt he.aleph0_le j)
  obtain ⟨⟨i,A⟩,hA,vi,ha⟩ := cof (v,⟨U,small⟩)
  let r : Set.Ioi j := ⟨i,(hv j (Set.mem_Iic.mpr le_rfl)).trans_le vi⟩
  exact miss r A hA (fun _ h => ha (Set.mem_iUnion.mpr ⟨r,h⟩))

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}
open Windows Widths
universe u

theorem finite_local {k n : ℕ} (kn : k ≤ n) :
    LocalBase (level k) (level (n+1)) := by
  intro b
  obtain ⟨Y,hY⟩ := finite_base kn
  obtain ⟨p,q,back⟩ := Down.one n b
  let W (v : Letter n) : ListAt (level k) (level (n+1)) :=
    ⟨q '' (Y v).val,mk_image_le.trans (Y v).property⟩
  have lt : level n < level (n+1) := (Order.lt_succ _).trans_eq (level_succ n).symm
  refine ⟨Set.range W,mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt),?_⟩
  intro R sub
  let z : ListAt (level k) (level n) := ⟨p '' R.val,mk_image_le.trans R.property⟩
  obtain ⟨a,ha⟩ := hY z
  refine ⟨W a,Set.mem_range_self a,?_⟩
  intro x hx
  exact ⟨p x,ha (Set.mem_image_of_mem _ hx),back x (sub hx)⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}

theorem stationary_part {I : Type} (ht : τ.IsRegular) (small : #I < τ)
    {S : Set (Pt τ)} (stat : stationary S)
    (F : I → Set (Pt τ)) (a : Pt τ) (cover : ∀ b ∈ S, a < b → ∃ i, b ∈ F i) :
    ∃ i, stationary (F i) := by
  by_contra! no
  unfold stationary at no
  push Not at no
  choose u b avoid using no
  obtain ⟨z,hz⟩ := small_initial_segment ht (Set.range b) (mk_range_le.trans_lt small)
  choose v hv using fun t => small_initial_segment ht (Set.range fun i => u i t)
    (mk_range_le.trans_lt small)
  obtain ⟨d,hd,lt,cl⟩ := stat v (max a z)
  obtain ⟨i,hi⟩ := cover d hd (max_lt_iff.mp lt).1
  exact avoid i d hi ((hz _ (Set.mem_range_self i)).trans (max_lt_iff.mp lt).2)
    (fun t h => (hv t _ (Set.mem_range_self i)).trans (cl t h))

theorem large_part {I : Type} (ht : τ.IsRegular) (small : #I < τ) (f : Pt τ → I) :
    ∃ i, τ ≤ #{a | f a = i} := by
  by_contra! no
  let S (i) := {a | f a = i}
  have eq : (⋃ i, S i) = Set.univ := Set.eq_univ_iff_forall.mpr
    (fun a => Set.mem_iUnion.mpr ⟨f a,rfl⟩)
  have sm := small_union ht small S no
  rw [eq,mk_univ,mk_ord_toType] at sm
  exact lt_irrefl _ sm

structure Assignment (η δ τ : Cardinal.{0}) where
  tag : Pt τ → Pt η → Pt η → Prop
  unique : ∀ ⦃c i j k l⦄, tag c i j → tag c k l → i = k ∧ j = l
  many : ∀ i j, stationary {c | Depth c δ ∧ tag c i j}

theorem split {n : ℕ} (he : ℵ₀ ≤ η) (le : η ≤ level n) (hd : δ.IsRegular)
    (lt : δ < level (n+1)) : Nonempty (Assignment η δ (level (n+1))) := by
  let ht := reg_level_succ n
  have sm : #(Letter n) < level (n+1) := (mk_ord_toType _).trans_lt
    ((Order.lt_succ _).trans_eq (level_succ n).symm)
  choose p q back using Down.one n
  have cells (a : Letter (n+1)) :
      ∃ t, stationary {c | Depth c δ ∧ q c t = a} := by
    apply stationary_part ht sm (depth_stationary ht hd lt) _ a
    exact fun b hb ab => ⟨p b a,hb,back b a ab⟩
  choose f hf using cells
  obtain ⟨t,big⟩ := large_part ht sm f
  obtain ⟨e⟩ := (Cardinal.le_def (Pt η × Pt η) {a | f a = t}).mp (by
    simp only [mk_prod,mk_ord_toType,Cardinal.lift_id,mul_eq_self he]
    exact le.trans (((mk_ord_toType _).symm.trans_lt sm).le.trans big))
  refine ⟨⟨fun c i j => q c t = (e (i,j)).val,?_,?_⟩⟩
  · intro c i j k l h h'
    exact Prod.mk.inj (e.injective (Subtype.ext (h.symm.trans h')))
  intro i j
  have h := hf (e (i,j)).val
  rw [show f (e (i,j)).val = t from (e (i,j)).property] at h
  exact h

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}

structure Lines (δ τ : Cardinal.{0}) where
  line : Pt τ → Set (Pt τ)
  short : ∀ ⦃c p⦄, c < p → #(line p ∩ Set.Iio c : Set (Pt τ)) < δ
  high : ∀ ⦃p⦄, Depth p δ → ∀ a < p, ∃ t ∈ line p, a < t ∧ t < p

theorem lines (hd : δ.IsRegular) (τ : Cardinal.{0}) : Nonempty (Lines δ τ) := by
  have pick (p : Pt τ) :
      ∃ S : Set (Pt τ), (∀ c < p, #(S ∩ Set.Iio c : Set (Pt τ)) < δ) ∧
        (Depth p δ → ∀ a < p, ∃ t ∈ S, a < t ∧ t < p) := by
    by_cases h : Depth p δ
    · obtain ⟨f,inc,below,co⟩ := h
      refine ⟨Set.range f,?_,?_⟩
      · intro c cp
        obtain ⟨i,hi⟩ := co c cp
        have sub : Set.range f ∩ Set.Iio c ⊆ f '' Set.Iio i := by
          rintro _ ⟨⟨j,rfl⟩,hj⟩
          exact ⟨j,inc.lt_iff_lt.mp ((show f j < c from hj).trans hi),rfl⟩
        exact (mk_le_mk_of_subset sub).trans_lt (mk_image_le.trans_lt (initial_lt i))
      intro _ a ap
      obtain ⟨i,hi⟩ := co a ap
      exact ⟨_,Set.mem_range_self i,hi,below i⟩
    exact ⟨∅,fun _ _ => by simp [hd.pos],fun h' => (h h').elim⟩
  choose F sm high using pick
  exact ⟨⟨F,fun _ p h => sm p _ h,fun p => high p⟩⟩

variable (F : Lines δ τ)

def needs (B : ListAt ρ τ) (c : Pt τ) : Set (Pt τ) :=
  (B.val ∩ Set.Iio c) ∪
    ⋃ p : (B.val ∩ Set.Ioi c : Set (Pt τ)), F.line p.val ∩ Set.Iio c

theorem needs_low (B : ListAt ρ τ) (c : Pt τ) : needs F B c ⊆ Set.Iio c := by
  rintro x (h | h)
  · exact h.2
  obtain ⟨_,hx⟩ := Set.mem_iUnion.mp h
  exact hx.2

theorem needs_small (inf : ℵ₀ ≤ ρ) (eq : δ = Order.succ ρ)
    (B : ListAt ρ τ) (c : Pt τ) : #(needs F B c) ≤ ρ := by
  apply Omission.union_le inf ((mk_le_mk_of_subset Set.inter_subset_left).trans B.property)
  apply bounded_union inf ((mk_le_mk_of_subset Set.inter_subset_left).trans B.property)
  exact fun p => Order.lt_succ_iff.mp ((F.short (show c < p.val from p.property.2)).trans_eq eq)

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Omission
variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    (D : Assignment η δ τ) (F : Lines δ τ)

def arrow (x y : Area η ρ τ) : Prop :=
  y.1 < x.1 ∧ ∃ c ∈ y.2.val, D.tag c x.1 y.1 ∧ H.ht x.2 < c ∧
    needs F y.2 c ⊆ x.2.val ∧ ∃ t ∈ F.line c, t < H.ht x.2 ∧ t ∉ x.2.val

theorem triangle {x y z : Area η ρ τ}
    (a : arrow H D F x y) (b : arrow H D F y z) (d : arrow H D F x z) : False := by
  obtain ⟨ji,r,hr,ar,xr,carry,_⟩ := a
  obtain ⟨kj,q,hq,aq,yq,into,_⟩ := b
  obtain ⟨_,p,hp,ap,xp,under,t,ht,tx,miss⟩ := d
  have inc := xr.trans (H.above y.2 r (.inl hr))
  have pq : p < q := by
    rcases lt_trichotomy p q with h|rfl|h
    · exact h
    · exact (ji.ne (D.unique aq ap).1).elim
    exact (yq.asymm ((H.above x.2 q (.inl (under (.inl ⟨hq,h⟩)))).trans inc)).elim
  have py : p ∈ y.2.val := into (.inl ⟨hp,pq⟩)
  rcases lt_trichotomy p r with h|rfl|h
  · exact xp.asymm (H.above x.2 p (.inl (carry (.inl ⟨py,h⟩))))
  · exact kj.ne (D.unique ap ar).2
  exact miss (carry (.inr (Set.mem_iUnion.mpr ⟨⟨p,py,h⟩,ht,tx.trans xr⟩)))

def graph : Graphs (Area η ρ τ) where
  edge _ a b := arrow H D F a b ∨ arrow H D F b a
  symm _ _ _ h := Or.symm h
  safe _ _ _ _ h k l := by
    rcases h with h|h <;> rcases k with k|k <;> rcases l with l|l
    · exact triangle H D F h k l
    · exact (k.1.trans h.1).asymm l.1
    · exact triangle H D F l k h
    · exact triangle H D F l h k
    · exact triangle H D F h l k
    · exact triangle H D F k l h
    · exact (h.1.trans k.1).asymm l.1
    · exact triangle H D F k h l

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Omission
variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    (F : Lines δ τ) {X : Set (ListAt ρ τ)}

def Ready (X : Set (ListAt ρ τ)) (u : Pt τ → Pt τ) : Prop :=
  ∀ c, Depth c δ → ClubTests.ClosedAt u c →
    ∀ R : ListAt ρ τ, R.val ⊆ Set.Iio c →
      ∃ t ∈ F.line c, ∃ A ∈ X, Witness H R t A ∧ H.ht A < c

theorem ready (inf : ℵ₀ ≤ ρ) (lt : ρ < δ) (hd : δ.IsRegular) (ht : τ.IsRegular)
    (dt : δ < τ) (base : LocalBase ρ τ) (cof : Cofinal X) : ∃ u, Ready H F X u := by
  choose Z sm cover using base
  have room := (Order.succ_le_iff.mpr lt).trans_lt dt
  choose f avoid' using fun b => avoid H inf ht room cof (Z b) (sm b)
  let Y (t : Pt τ) := ⋃ b : Set.Iio t, Z b.val
  choose g low using fun t => Omission.limit H (X := X) ht t (Y t)
    (small_union ht (initial_lt t) _ (fun b => sm b.val))
  refine ⟨fun b => max (f b) (g b),?_⟩
  intro c deep cl R sub
  obtain ⟨b,bc,hb⟩ := deep.bounds hd (R.property.trans_lt lt)
    Subtype.val (fun x => sub x.property)
  obtain ⟨D,hD,le⟩ := cover b R (fun x hx => hb ⟨x,hx⟩)
  obtain ⟨t,ht',high,tc⟩ := F.high deep (max b (f b))
    (max_lt bc (max_lt_iff.mp (cl b bc)).1)
  obtain ⟨bt,ft⟩ := max_lt_iff.mp high
  obtain ⟨A,hA,⟨incl,high,miss⟩,bound⟩ :=
    low t D (Set.mem_iUnion.mpr ⟨⟨b,bt⟩,hD⟩) (avoid' b t ft D hD)
  exact ⟨t,ht',A,hA,⟨le.trans incl,high,miss⟩,
    bound.trans (max_lt_iff.mp (cl t tc)).2⟩

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Omission

theorem hits (he : η.IsRegular) (le : η ≤ ρ) (eq : δ = Order.succ ρ)
    (hd : δ.IsRegular) (ht : τ.IsRegular) (dt : δ < τ) (base : LocalBase ρ τ)
    {L : Pt τ → Ladder δ τ} (H : Heights L ρ) (D : Assignment η δ τ) (F : Lines δ τ) :
    ¬ (graph H D F).CofinalFree := by
  rintro ⟨S,free,cof⟩
  have inf := he.aleph0_le.trans le
  have lt := (Order.lt_succ _).trans_eq eq.symm
  obtain ⟨a⟩ := pt_nonempty he.aleph0_le
  obtain ⟨j,_,hj⟩ := Omission.later he le cof a
  obtain ⟨i,ji,hi⟩ := Omission.later he le cof j
  obtain ⟨u,hu⟩ := ready H F inf lt hd ht dt base hi
  obtain ⟨b⟩ := pt_nonempty ht.aleph0_le
  obtain ⟨c,⟨deep,tag⟩,_,cl⟩ := D.many i j u b
  let Q : ListAt ρ τ := ⟨{c},(mk_singleton _).trans_le (one_le_aleph0.trans inf)⟩
  obtain ⟨B,hB,incl⟩ := hj Q
  let R : ListAt ρ τ := ⟨needs F B c,needs_small F inf eq B c⟩
  obtain ⟨t,ht',A,hA,⟨carry,lower,miss⟩,upper⟩ := hu c deep cl R (needs_low F B c)
  exact free (i,A) hA (j,B) hB 0 (.inl ⟨ji,c,incl rfl,tag,upper,carry,t,ht',lower,miss⟩)

theorem negative (he : η.IsRegular) (le : η ≤ ρ) (eq : δ = Order.succ ρ)
    (hd : δ.IsRegular) (ht : τ.IsRegular) (dt : δ < τ) (base : LocalBase ρ τ)
    (D : Assignment η δ τ) : ¬ CofinalRamsey (Area η ρ τ) := by
  have lt := (Order.lt_succ _).trans_eq eq.symm
  obtain ⟨P,_⟩ := Omission.extract hd ht dt Set.univ
    (by rw [mk_univ,mk_ord_toType]; exact dt.le)
  obtain ⟨H⟩ := heights (fun _ => P) (he.aleph0_le.trans le) ht (lt.trans dt)
  obtain ⟨F⟩ := lines hd τ
  exact fun yes => hits he le eq hd ht dt base H D F (yes _)

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Windows Widths Combinatorics Erdos1168.Base.EHR
universe u

theorem finite_negative {j i : ℕ} (ji : j < i) :
    ¬ CofinalRamsey (Area (FiniteFactors j) (level i) (level (i+2))) := by
  have dt : level (i+1) < level (i+2) :=
    (Order.lt_succ _).trans_eq (level_succ (i+1)).symm
  have le : level (j+1) ≤ level i := level_mono ji
  obtain ⟨D⟩ := split (level_infinite _) (le.trans (level_mono (Nat.le_succ i)))
    (reg_level_succ i) dt
  exact negative (reg_level_succ j) le (level_succ i) (reg_level_succ i)
    (reg_level_succ (i+1)) dt (Omission.finite_local (Nat.le_succ i)) D

theorem isolated {B : Set ℕ} (h : IsSupport FiniteFactors B)
    (hp : CardinalCountableColorRamsey theta) :
    ∃ m, ∀ i ≥ m, i ∈ B → i+1 ∉ B := by
  obtain ⟨m,hm⟩ := separated_products h hp
  obtain ⟨j,hj,mj⟩ := h.unbounded (lt_of_not_ge fun e => under_continuum e hp) m
  refine ⟨j+1,?_⟩
  intro i ji bi bn
  have all : Through B i (i+2) := by
    intro k ik ki
    rcases show k = i ∨ k = i+1 by omega with rfl|rfl
    · exact bi
    exact bn
  exact finite_negative ji (hm j mj hj i ji _ all)

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}

def Tall (γ : Cardinal.{0}) (p : Pt τ) : Prop := γ ≤ Order.cof (Set.Iio p)

structure Nets (ρ γ τ : Cardinal.{0}) where
  step : Pt τ → Set (Pt τ)
  small : ∀ q, #(step q) ≤ ρ
  lower : ∀ ⦃q p⦄, ¬ Tall γ q → p < q → ∃ b ∈ step q, p ≤ b ∧ b < q

theorem nets (eq : γ = Order.succ ρ) (τ : Cardinal.{0}) :
    Nonempty (Nets ρ γ τ) := by
  have pick (q : Pt τ) : ∃ C : Set (Pt τ), #C ≤ ρ ∧
      ∀ p, ¬ Tall γ q → p < q → ∃ b ∈ C, p ≤ b ∧ b < q := by
    by_cases h : Tall γ q
    · exact ⟨∅,by simp,fun _ bad => (bad h).elim⟩
    obtain ⟨S,co,sz⟩ := Order.exists_cof_eq (Set.Iio q)
    refine ⟨Subtype.val '' S,mk_image_le.trans (sz.trans_le
      (Order.lt_succ_iff.mp ((lt_of_not_ge h).trans_eq eq))),?_⟩
    intro p _ pq
    obtain ⟨a,ha,le⟩ := co ⟨p,pq⟩
    exact ⟨_,Set.mem_image_of_mem _ ha,le,a.property⟩
  choose F small lower using pick
  exact ⟨⟨F,small,fun _ p => lower _ p⟩⟩

variable (N : Nets ρ γ τ) (d : Pt τ → Pt τ)

def Nets.layer (N : Nets ρ γ τ) (d : Pt τ → Pt τ) (b : Pt τ) : ℕ → Set (Pt τ)
  | 0 => {b}
  | n+1 => ⋃ a : N.layer d b n, N.step (d a.val)

def Nets.stops (b : Pt τ) : Set (Pt τ) :=
  {q ∈ d '' (⋃ n, N.layer d b n) | Tall γ q}

theorem Nets.size (inf : ℵ₀ ≤ ρ) (b : Pt τ) : #(N.stops d b) ≤ ρ := by
  have sm (n) : #(N.layer d b n) ≤ ρ := by
    induction n with
    | zero => exact (mk_singleton _).trans_le (one_le_aleph0.trans inf)
    | succ n ih =>
      rw [Nets.layer]
      exact bounded_union inf ih _ (fun a => N.small _)
  exact (mk_le_mk_of_subset (Set.sep_subset _ _)).trans
    (mk_image_le.trans (bounded_union inf (mk_nat.trans_le inf) _ sm))

theorem Nets.first {b : Pt τ} (h : Tall γ (d b)) : d b ∈ N.stops d b :=
  ⟨⟨b,Set.mem_iUnion.mpr ⟨0,Set.mem_singleton b⟩,rfl⟩,h⟩

theorem Nets.next {b a q : Pt τ} (ha : a ∈ N.step (d b))
    (hit : q ∈ N.stops d a) : q ∈ N.stops d b := by
  have sub (n) : N.layer d a n ⊆ N.layer d b (n+1) := by
    induction n with
    | zero =>
      rw [Nets.layer,Nets.layer]
      exact Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨⟨b,Set.mem_singleton b⟩,ha⟩)
    | succ n ih =>
      rw [Nets.layer,Nets.layer]
      intro x hx
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨v.val,ih v.property⟩,hv⟩
  obtain ⟨⟨u,hu,eq⟩,high⟩ := hit
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
  exact ⟨⟨u,Set.mem_iUnion.mpr ⟨n+1,sub n hn⟩,eq⟩,high⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open Erdos1168.Base.EHR.Club
variable {I : Type} [LinearOrder I] [Nonempty I] [NoMaxOrder I]

theorem descend (N : Nets ρ γ τ) (U : I → Pt τ → Pt τ)
    {p : Pt τ} (high : Tall γ p) (cl : ∀ i, ClubTests.ClosedAt (U i) p) (b : Pt τ)
    (le : p ≤ b) :
    ∃ i, ∀ j ≥ i, ∃ q ∈ N.stops (past U j) b, p ≤ q ∧ ClubTests.ClosedAt (U j) q := by
  induction b using (wellFounded_lt (α := Pt τ)).induction with
  | h b ih =>
    obtain ⟨i,hi⟩ := settles U b
    let q := past U i b
    have pq : p ≤ q := le_project i (fun t => U t.val) le (fun t => cl t.val)
    by_cases hq : Tall γ q
    · refine ⟨i,fun j ij => ⟨q,?_,pq,?_⟩⟩
      · have h : Tall γ (past U j b) := (hi j ij).symm ▸ hq
        simpa only [hi j ij] using N.first (past U j) h
      obtain ⟨k,jk⟩ := exists_gt j
      rw [show q = past U k b from (hi k (ij.trans jk.le)).symm]
      exact past_closed U jk _
    obtain ⟨a,ha,pa,lt⟩ := N.lower hq (lt_of_le_of_ne pq (fun e => hq (e ▸ high)))
    obtain ⟨k,hk⟩ := ih a (lt.trans_le (past_le U i b)) pa
    refine ⟨max i k,fun j hj => ?_⟩
    obtain ⟨ij,kj⟩ := max_le_iff.mp hj
    obtain ⟨v,hv,low,good⟩ := hk j kj
    exact ⟨v,N.next (past U j) (by rw [hi j ij]; exact ha) hv,low,good⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
open Erdos1168.Base.EHR.Club

abbrev Rules (T : ℕ → Cardinal.{0}) := ∀ n, Pt (T n) → Pt (T n)

abbrev Stage := Pt (Order.succ ℵ₀)

theorem common (hg : γ.IsRegular) (ht : τ.IsRegular) (big : Order.succ ℵ₀ ≤ γ) (gt : γ < τ)
    (U : Stage → Pt τ → Pt τ) :
    ∃ p, Tall γ p ∧ ∀ i, ClubTests.ClosedAt (U i) p := by
  have small : #Stage < τ := (mk_ord_toType _).trans_lt
    (big.trans_lt gt)
  choose v hv using fun t => small_initial_segment ht (Set.range fun i => U i t)
    (mk_range_le.trans_lt small)
  obtain ⟨p,co,cl⟩ := Ladders.inside hg ht gt v
  exact ⟨p,co.ge,fun i a ha => (hv _ _ (Set.mem_range_self i)).trans (cl a ha)⟩

theorem schedule (ht : ∀ n, (T n).IsRegular) (hg : ∀ n, (G n).IsRegular)
    (big : ∀ n, Order.succ ℵ₀ ≤ G n) (gt : ∀ n, G n < T n)
    (N : ∀ n, Nets (R n) (G n) (T n))
    {f : Label → VectorOn T} (hf : TailCofinal f) (U : Stage → Rules T) :
    ∃ i x m, ∀ n ≥ m,
      ∃ q ∈ (N n).stops (past (fun j => U j n) i) (f x n), ClubTests.ClosedAt (U i n) q := by
  let _ : Nonempty Stage := pt_nonempty (Order.lt_succ ℵ₀).le
  let _ : NoMaxOrder Stage := ⟨fun i => by
    obtain ⟨v,hv⟩ := small_initial_segment (isRegular_succ (le_refl ℵ₀)) _
      (closed_initial_lt (Order.lt_succ ℵ₀).le i)
    exact ⟨v,hv i (Set.mem_Iic.mpr le_rfl)⟩⟩
  choose p high inside using fun n => common (hg n) (ht n) (big n) (gt n) (fun i => U i n)
  obtain ⟨y,hy⟩ := hf p
  obtain ⟨x,_,yx⟩ := above_on_row theta_regular.aleph0_le
    (S := Set.univ) (mk_univ.trans (mk_ord_toType _)) y
  obtain ⟨m,hm⟩ := hy x yx
  choose k hk using fun n : Set.Ici m => descend (N n.val) (fun i => U i n.val)
    (high n.val) (inside n.val) (f x n.val) (hm n.val n.property)
  obtain ⟨i,hi⟩ := small_initial_segment (isRegular_succ (le_refl ℵ₀)) (Set.range k)
    (mk_range_le.trans_lt ((mk_set_le _).trans_lt (mk_nat.trans_lt (Order.lt_succ _))))
  refine ⟨i,x,m,fun n hn => ?_⟩
  let t : Set.Ici m := ⟨n,hn⟩
  obtain ⟨q,hq,_,ok⟩ := hk t i (hi _ (Set.mem_range_self t)).le
  exact ⟨q,hq,ok⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
open Erdos1168.Base.EHR.Club

structure Lists (R G T : ℕ → Cardinal.{0}) where
  atLevel : Label → ∀ n, Set (Pt (T n))
  small : ∀ x n, #(atLevel x n) ≤ R n
  tall : ∀ x n, ∀ p ∈ atLevel x n, Tall (G n) p

def Meets (W : Lists R G T) (u : Rules T) : Prop :=
  ∃ x m, ∀ n ≥ m, ∃ p ∈ W.atLevel x n, ClubTests.ClosedAt (u n) p

def Guesses (W : Lists R G T) : Prop := ∀ u : Rules T, Meets W u

theorem guesses (ht : ∀ n, (T n).IsRegular) (inf : ∀ n, ℵ₀ ≤ R n)
    (eq : ∀ n, G n = Order.succ (R n)) (gt : ∀ n, G n < T n)
    {f : Label → VectorOn T} (hf : TailCofinal f) :
    ∃ W : Lists R G T, Guesses W := by
  classical
  let N (n) := Classical.choice (nets (eq n) (T n))
  let W (i : Stage) (r : Set.Iio i → Rules T) : Lists R G T :=
    ⟨fun x n => (N n).stops (project i (fun t => r t n)) (f x n),
     fun x n => (N n).size _ (inf n) _,fun _ _ _ h => h.2⟩
  by_contra hn
  have step (i : Stage) (r : Set.Iio i → Rules T) :
      ∃ u, ¬ Meets (W i r) u := by
    by_contra! h
    exact hn ⟨_,h⟩
  choose F hF using step
  let U := wellFounded_lt.fix (C := fun _ : Stage => Rules T)
    (fun i g => F i (fun j => g j.val j.property))
  have hg (n) : (G n).IsRegular := eq n ▸ isRegular_succ (inf n)
  have big (n) : Order.succ ℵ₀ ≤ G n := by
    rw [eq n]
    exact Order.succ_le_succ (inf n)
  obtain ⟨i,x,m,hm⟩ := schedule ht hg big gt N hf U
  have fixed : U i = F i (fun j => U j.val) := WellFounded.fix_eq _ _ _
  apply hF i (fun j => U j.val)
  rw [← fixed]
  exact ⟨x,m,hm⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns

def cut (P : ListAt ρ τ) (b : Pt τ) : ListAt ρ τ :=
  ⟨P.val ∩ Set.Iio b, (mk_le_mk_of_subset Set.inter_subset_left).trans P.property⟩

theorem cuts (inf : ℵ₀ ≤ ρ) (P : ListAt ρ τ) : #(Set.range (cut P)) ≤ ρ := by
  let Z := Set.range fun a : P.val => cut P a.val
  have sub : Set.range (cut P) ⊆ {P} ∪ Z := by
    rintro _ ⟨b,rfl⟩
    by_cases h : P.val ⊆ Set.Iio b
    · exact .inl (Subtype.ext (Set.inter_eq_left.mpr h))
    right
    let S := P.val ∩ Set.Ici b
    have ne : S.Nonempty := by
      by_contra bad
      exact h (fun x hx => show x < b from lt_of_not_ge fun bx => bad ⟨x,hx,bx⟩)
    let a := wellFounded_lt.min S ne
    have ha : a ∈ S := wellFounded_lt.min_mem _ _
    refine ⟨⟨a,ha.1⟩,Subtype.ext (Set.ext fun x => ?_)⟩
    change (x ∈ P.val ∧ x < a) ↔ x ∈ P.val ∧ x < b
    exact ⟨fun e => ⟨e.1,lt_of_not_ge fun bx =>
      e.2.not_ge (wellFounded_lt.min_le (show x ∈ S from ⟨e.1,bx⟩))⟩,
      fun e => ⟨e.1,e.2.trans_le ha.2⟩⟩
  exact (mk_le_mk_of_subset sub).trans (Omission.union_le inf
    ((mk_singleton _).trans_le (one_le_aleph0.trans inf)) (mk_range_le.trans P.property))

structure Stamps (ρ τ : Cardinal.{0}) where
  menu : Pt τ → Set (ListAt ρ τ)
  short : ∀ b, #(menu b) < τ
  stamp : ListAt ρ τ → ListAt ρ τ
  covers : ∀ P, P ≤ stamp P
  listed : ∀ P b, stamp (cut P b) ∈ menu b

theorem stamps (ht : τ.IsRegular) (lt : ρ < τ) (base : Omission.LocalBase ρ τ) :
    Nonempty (Stamps ρ τ) := by
  choose Z sm cover using base
  let S (P : ListAt ρ τ) := {a | P.val ⊆ Set.Iio a}
  have ne (P) : (S P).Nonempty := small_initial_segment ht _ (P.property.trans_lt lt)
  let d (P) := wellFounded_lt.min (S P) (ne P)
  choose F mem incl using fun P => cover (d P) P (wellFounded_lt.min_mem (S P) (ne P))
  let M (b : Pt τ) := ⋃ a : Set.Iic b, Z a.val
  refine ⟨⟨M,fun b => small_union ht (closed_initial_lt ht.aleph0_le b) _
    (fun a => sm a.val),F,incl,?_⟩⟩
  intro P b
  have db : d (cut P b) ≤ b := wellFounded_lt.min_le
    (show b ∈ S (cut P b) from Set.inter_subset_right)
  exact Set.mem_iUnion.mpr ⟨⟨_,db⟩,mem _⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns

def Stamps.expand (D : Stamps ρ τ) (P : ListAt ρ τ) : Set (Pt τ) :=
  P.val ∪ ⋃ a : Set.range (cut P), (D.stamp a.val).val

theorem Stamps.size (D : Stamps ρ τ) (inf : ℵ₀ ≤ ρ) (P : ListAt ρ τ) :
    #(D.expand P) ≤ ρ :=
  Omission.union_le inf P.property (bounded_union inf (cuts inf P) _
    (fun a => (D.stamp a.val).property))

theorem Stamps.sub (D : Stamps ρ τ) (P : ListAt ρ τ) (b : Pt τ) :
    (D.stamp (cut P b)).val ⊆ D.expand P :=
  fun _ hx => .inr (Set.mem_iUnion.mpr ⟨⟨_,Set.mem_range_self b⟩,hx⟩)

theorem Tall.above {p : Pt τ} (h : Tall γ p) {A : Set (Pt τ)} (sm : #A < γ) :
    ∃ d < p, ∀ x ∈ A, x < p → x < d := by
  let f (x : (A ∩ Set.Iio p : Set (Pt τ))) : Set.Iio p := ⟨x.val,x.property.2⟩
  obtain ⟨d,hd⟩ := above_image f (((mk_le_mk_of_subset Set.inter_subset_left).trans_lt
    sm).trans_le h)
  exact ⟨d.val,d.property,fun x hx xp => hd ⟨x,hx,xp⟩⟩

structure Ticks (γ τ : Cardinal.{0}) where
  code : Pt τ → Pt τ → Pt γ
  bound : Pt τ → Pt γ → Pt τ
  below : ∀ p i, Tall γ p → bound p i < p
  above : ∀ p i, Tall γ p → ∀ x < p, code p x < i → x < bound p i

theorem ticks (j : ℕ) : Nonempty (Ticks (level j) (level (j+1))) := by
  choose u v back using Down.one j
  have pick (p : Pt (level (j+1))) (i : Pt (level j)) :
      ∃ d, ¬ Tall (level j) p ∨ d < p ∧ ∀ x < p, u p x < i → x < d := by
    by_cases h : Tall (level j) p
    · obtain ⟨d,dp,ok⟩ := h.above (A := v p '' Set.Iio i) (mk_image_le.trans_lt (initial_lt i))
      exact ⟨d,.inr ⟨dp,fun x xp l => ok x ⟨_,l,back p x xp⟩ xp⟩⟩
    exact ⟨p,.inl h⟩
  choose d hd using pick
  exact ⟨⟨u,d,fun p i h => ((hd p i).resolve_left (not_not.mpr h)).1,
    fun p i h => ((hd p i).resolve_left (not_not.mpr h)).2⟩⟩

def Clears (P : Set (Pt τ)) (d : Pt τ → Pt τ) (A : Set (Pt τ)) : Prop :=
  ∀ p ∈ P, ∀ x ∈ A, x < p → x < d p

theorem Ticks.enough (D : Ticks γ τ) (inf : ℵ₀ ≤ ρ)
    (hg : γ.IsRegular) (lt : ρ < γ) (P : ListAt ρ τ) (high : ∀ p ∈ P.val, Tall γ p)
    (A : Set (Pt τ)) (small : #A ≤ ρ) :
    ∃ a, ∀ i > a, Clears P.val (fun p => D.bound p i) A := by
  have sm : #(⋃ p : P.val, D.code p.val '' A) ≤ ρ :=
    bounded_union inf P.property _ (fun _ => mk_image_le.trans small)
  obtain ⟨a,ha⟩ := small_initial_segment hg _ (sm.trans_lt lt)
  exact ⟨a,fun i ai p hp x hx xp => D.above p i (high p hp) x xp
    ((ha _ (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,Set.mem_image_of_mem _ hx⟩)).trans ai)⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns (ListAt)
variable {R G T : ℕ → Cardinal.{0}}

structure Setting (R G T : ℕ → Cardinal.{0}) where
  width : ∀ n, level n ≤ R n
  hg : ∀ n, (G n).IsRegular
  ht : ∀ n, (T n).IsRegular
  rg : ∀ n, R n < G n
  gt : ∀ n, G n < T n
  ctl : Control G Set.univ
  D : ∀ n, Stamps (R n) (T n)
  U : ∀ n, Ticks (G n) (T n)
  f : Label → VectorOn T
  hf : TailCofinal f

theorem Setting.inf (E : Setting R G T) (n) : ℵ₀ ≤ R n :=
  (level_infinite n).trans (E.width n)

theorem activate (E : Setting R G T) (W : Lists R G T) :
    ∃ P : Label → ∀ n, ListAt (R n) (T n),
      (∀ x n, ∀ p ∈ (P x n).val, Tall (G n) p) ∧
      ∀ z y, z < y → ∃ m, ∀ n ≥ m, W.atLevel z n ⊆ (P y n).val := by
  obtain ⟨L,_⟩ := roster_exists
  let P (x : Label) (n : ℕ) : ListAt (R n) (T n) :=
    ⟨⋃ i : L.earlier n x, W.atLevel i.val n,
     bounded_union (E.inf n) ((L.small n x).trans (E.width n)) _ (fun i => W.small _ _)⟩
  refine ⟨P,fun x n p hp => ?_,fun z y zy => ?_⟩
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact W.tall i.val n p hi
  obtain ⟨m,hm⟩ := L.ready z y zy
  exact ⟨m,fun n hn _ hp => Set.mem_iUnion.mpr ⟨⟨_,hm n hn⟩,hp⟩⟩

theorem Setting.bounds (E : Setting R G T) (P : Label → ∀ n, ListAt (R n) (T n))
    (high : ∀ x n, ∀ p ∈ (P x n).val, Tall (G n) p) :
    ∃ d : Label → ∀ n, Pt (T n) → Pt (T n),
      (∀ y n, ∀ p ∈ (P y n).val, d y n p < p) ∧
      ∀ y x, ∃ m, ∀ n ≥ m, Clears (P y n).val (d y n) ((E.D n).expand (P x n)) := by
  choose a ok using fun y x n => (E.U n).enough (E.inf n) (E.hg n) (E.rg n) (P y n)
    (high y n) _ ((E.D n).size (E.inf n) (P x n))
  choose b hb using fun y => E.ctl (a y)
  refine ⟨fun y n p => (E.U n).bound p (b y n),
    fun y n p hp => (E.U n).below p _ (high y n p hp),fun y x => ?_⟩
  obtain ⟨m,hm⟩ := hb y x
  exact ⟨m,fun n hn => ok y x n _ (hm n hn (Set.mem_univ n))⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns (ListAt)
variable {R G T : ℕ → Cardinal.{0}}

structure Sheet (ρ γ τ : Cardinal.{0}) where
  D : Stamps ρ τ
  P : Label → ListAt ρ τ
  high : ∀ y, ∀ p ∈ (P y).val, Tall γ p
  h : Label → Pt τ
  above : ∀ y, ∀ p ∈ (P y).val, p < h y
  d : Label → Pt τ → Pt τ
  below : ∀ y, ∀ p ∈ (P y).val, d y p < p

def Sheet.fits (S : Sheet ρ γ τ) (x y : Label) : Prop :=
  Clears (S.P y).val (S.d y) (S.D.expand (S.P x))

structure Prepared (W : Lists R G T) where
  S : ∀ n, Sheet (R n) (G n) (T n)
  cofinal : TailCofinal (fun x n => (S n).h x)
  ready : ∀ z y, z < y → ∃ m, ∀ n ≥ m, W.atLevel z n ⊆ ((S n).P y).val
  checks : ∀ x y, ∃ m, ∀ n ≥ m, (S n).fits x y ∧ (S n).fits y x

theorem prepare (E : Setting R G T) (W : Lists R G T) : Nonempty (Prepared W) := by
  obtain ⟨P,high,ready⟩ := activate E W
  obtain ⟨d,low,ok⟩ := E.bounds P high
  choose H hH using fun y n => small_initial_segment (E.ht n) (P y n).val
    ((P y n).property.trans_lt ((E.rg n).trans (E.gt n)))
  let S (n) : Sheet (R n) (G n) (T n) :=
    ⟨E.D n,fun y => P y n,fun y => high y n,fun x => max (H x n) (E.f x n),
     fun y p hp => (hH y n p hp).trans_le (le_max_left _ _),
     fun y => d y n,fun y => low y n⟩
  refine ⟨⟨S,?_,ready,?_⟩⟩
  · intro v
    obtain ⟨t,ht⟩ := E.hf v
    refine ⟨t,fun x tx => ?_⟩
    obtain ⟨m,hm⟩ := ht x tx
    exact ⟨m,fun n hn => (hm n hn).trans (le_max_right _ _)⟩
  intro x y
  obtain ⟨m,hm⟩ := ok y x
  obtain ⟨l,hl⟩ := ok x y
  exact ⟨max m l,fun n hn => ⟨hm n (max_le_iff.mp hn).1,hl n (max_le_iff.mp hn).2⟩⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {η : Cardinal.{0}}
variable (S : Sheet ρ γ τ)

def Sheet.test (x y : Label) (c : Pt τ) : Prop :=
  S.d y c < S.h x ∧ S.h x < c ∧
    ∀ p ∈ (S.P y).val, p < c → p < S.h x ∧
      (∀ r ∈ (S.P x).val, r < p → r < S.d y p) ∧
      (∀ r ∈ (S.P x).val, p < r → p < S.d x r)

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns (ListAt)

theorem collect {I : Type} (ht : τ.IsRegular) (sm : #I < τ)
    (h : Label → Pt τ) (T : I → Label → Prop) :
    ∃ a, ∀ i, (∃ x, T i x) → ∃ x, T i x ∧ h x < a := by
  let Y := {i | ∃ x, T i x}
  choose w hw using fun i : Y => i.property
  obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range (h ∘ w))
    (mk_range_le.trans_lt ((mk_set_le _).trans_lt sm))
  exact ⟨b,fun i e => ⟨w ⟨i,e⟩,hw ⟨i,e⟩,hb _ (Set.mem_range_self (⟨i,e⟩ : Y))⟩⟩

variable (S : Sheet ρ γ τ) (X : Set Label)

def Request (b : Pt τ) (C D : ListAt ρ τ) (x : Label) : Prop :=
  x ∈ X ∧ b < S.h x ∧ cut (S.P x) b ≤ C ∧ Clears (S.P x).val (S.d x) D.val

def Closed (u : Pt τ → Pt τ) : Prop :=
  ∀ b, ∀ C ∈ S.D.menu b, ∀ D ∈ S.D.menu b, (∃ x, Request S X b C D x) →
    ∃ x, Request S X b C D x ∧ S.h x < u b

theorem close (ht : τ.IsRegular) : ∃ u, Closed S X u := by
  choose v hv using fun b (C : S.D.menu b) =>
    collect ht (S.D.short b) S.h (fun D => Request S X b C.val D.val)
  choose u hu using fun b => small_initial_segment ht (Set.range (v b))
    (mk_range_le.trans_lt (S.D.short b))
  refine ⟨u,fun b C hc D hd ok => ?_⟩
  obtain ⟨x,hx,lt⟩ := hv b ⟨C,hc⟩ ⟨D,hd⟩ ok
  exact ⟨x,hx,lt.trans (hu b _ (Set.mem_range_self _))⟩

def Plenty (y : Label) : Prop :=
  ∀ b, ∃ x ∈ X, b < S.h x ∧ S.fits x y ∧ S.fits y x

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {η : Cardinal.{0}}
variable {W : Lists R G T}

abbrev Region (T : ℕ → Cardinal.{0}) := ∀ n, Set (Pt (T n))

theorem plenty (ht : ∀ n, (T n).IsRegular) (B : Prepared W)
    {X : Set Label} (full : #X = theta) (y : Label) :
    ∃ m, ∀ n ≥ m, Plenty (B.S n) X y := by
  obtain ⟨A,sub,big,m,ok⟩ := uniform_start
    (D := fun x n => (B.S n).fits x y ∧ (B.S n).fits y x)
    full (fun x _ => B.checks x y)
  obtain ⟨k,hk⟩ := B.cofinal.projections big
  refine ⟨max m k,fun n hn b => ?_⟩
  obtain ⟨mn,kn⟩ := max_le_iff.mp hn
  obtain ⟨t,bt⟩ := Windows.later_point (ht n).aleph0_le b
  obtain ⟨x,hx,le⟩ := mk_ne_zero_iff.mp (theta_regular.pos.trans_eq (hk n kn t).symm).ne'
  exact ⟨x,sub hx,bt.trans_le le,ok n mn _ hx⟩

def sectionAt (X : Set Label) (v : Label → Pt η) (i : Pt η) := {x ∈ X | v x = i}

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {η : Cardinal.{0}}
variable {W : Lists R G T}

theorem higher (small : η < theta) {X : Set Label} {v : Label → Pt η}
    (many : ∀ b, #{x ∈ X | b ≤ v x} = theta) (b : Pt η) :
    ∃ i ≥ b, #(sectionAt X v i) = theta := by
  by_contra! none
  let U (i : Set.Ici b) := sectionAt X v i.val
  have sm (i) : #(U i) < theta := lt_of_le_of_ne
    ((mk_set_le _).trans_eq (mk_ord_toType _)) (none _ i.property)
  have sub : {x ∈ X | b ≤ v x} ⊆ ⋃ i, U i :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨v x,hx.2⟩,hx.1,rfl⟩
  exact (many b).not_lt ((mk_le_mk_of_subset sub).trans_lt
    (small_union theta_regular ((mk_set_le _).trans_lt ((mk_ord_toType _).trans_lt small)) _ sm))

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {B : Set ℕ} {J : ℕ → ℕ}

noncomputable abbrev Lower (J : ℕ → ℕ) (n : ℕ) := level (J n)

noncomputable abbrev Middle (J : ℕ → ℕ) (n : ℕ) := level (J n + 1)

noncomputable abbrev Upper (J : ℕ → ℕ) (n : ℕ) := level (J n + 2)

theorem sequence (h : IsSupport FiniteFactors B) (hp : CardinalCountableColorRamsey theta) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ (∀ n, J n ∉ B) ∧ ∀ n, J n + 1 ∈ B := by
  obtain ⟨m,hm⟩ := InitialParts.isolated h hp
  let p (i) := m ≤ i ∧ i + 1 ∈ B
  have inf : (Set.ofPred p).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨a,ha⟩
    obtain ⟨i,hi,large⟩ := h.unbounded (lt_of_not_ge fun e => under_continuum e hp) (m+a+2)
    have mem : i-1 ∈ Set.ofPred p := by
      change m ≤ i-1 ∧ i-1+1 ∈ B
      exact ⟨by omega,by rwa [show i-1+1=i by omega]⟩
    have := ha mem
    omega
  have hj (n) : p (Nat.nth p n) := Nat.nth_mem_of_infinite inf n
  exact ⟨Nat.nth p,Nat.nth_strictMono inf,fun n e =>
    hm _ (hj n).1 e (hj n).2,fun n => (hj n).2⟩

theorem setting (h : IsSupport FiniteFactors B) (hj : StrictMono J)
    (off : ∀ n, J n ∉ B) (onB : ∀ n, J n + 1 ∈ B) :
    Nonempty (Setting (Lower J) (Middle J) (Upper J)) := by
  have inc : StrictMono (fun n => J n + 1) := fun _ _ lt => Nat.succ_lt_succ (hj lt)
  obtain ⟨f,hf⟩ := (h.subsequence inc).mpr ⟨0,fun n _ => onB n⟩
  have rg (n) : Lower J n < Middle J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n)).symm
  have gt (n) : Middle J n < Upper J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n + 1)).symm
  have ht (n) : (Upper J n).IsRegular := reg_level_succ _
  have base (n) : Nonempty (Stamps (Lower J n) (Upper J n)) :=
    stamps (ht n) ((rg n).trans (gt n)) (Omission.finite_local (Nat.le_succ _))
  refine ⟨⟨fun n => level_mono (hj.id_le n),fun n => reg_level_succ _,ht,rg,gt,
    ?_,fun n => Classical.choice (base n),fun n => Classical.choice (ticks (J n + 1)),f,hf⟩⟩
  intro v
  obtain ⟨d,hd⟩ := h.2.precomp (fun _ => level_infinite _) hj v
  refine ⟨d,fun x => ?_⟩
  obtain ⟨k,hk⟩ := hd x
  exact ⟨k,fun n hn _ => hk n hn (off n)⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {η : Cardinal.{0}}
variable {W : Lists R G T}

theorem combine {I : Type} (ht : ∀ n, (T n).IsRegular)
    {k : ℕ} (sm : ∀ n ≥ k, #I < T n) (u : I → Rules T) :
    ∃ v : Rules T, ∀ n ≥ k, ∀ c, ClubTests.ClosedAt (v n) c →
      ∀ i, ClubTests.ClosedAt (u i n) c := by
  have step (n) (c : Pt (T n)) : ∃ b, ∀ i, k ≤ n → u i n c < b := by
    by_cases h : k ≤ n
    · obtain ⟨b,hb⟩ := small_initial_segment (ht n) (Set.range fun i => u i n c)
        (mk_range_le.trans_lt (sm n h))
      exact ⟨b,fun i _ => hb _ (Set.mem_range_self i)⟩
    exact ⟨c,fun _ e => (h e).elim⟩
  choose v hv using step
  exact ⟨v,fun n hn _ cl i a ha => (hv n a i hn).trans (cl a ha)⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}

abbrev Shade (η τ : Cardinal.{0}) := Pt τ → Pt τ → Pt η × Pt η

variable (S : Sheet ρ γ τ) (F : Shade η τ) (v : Label → Pt η)
end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}

structure Lines (ρ τ : Cardinal.{0}) where
  C : Pt τ → Set (Pt τ)
  enough : ∀ p, ∀ a < p, ∃ r ∈ C p, a ≤ r ∧ r < p
  short : ∀ p, ∀ a < p, #(C p ∩ Set.Iic a : Set (Pt τ)) ≤ ρ

theorem lines (hg : γ.IsRegular) (eq : γ = Order.succ ρ) (U : Ticks γ τ) :
    Nonempty (Lines ρ τ) := by
  obtain ⟨N⟩ := nets eq τ
  have ex (p : Pt τ) : ∃ C : Set (Pt τ),
      (∀ a < p, ∃ r ∈ C, a ≤ r ∧ r < p) ∧
      ∀ a < p, #(C ∩ Set.Iic a : Set (Pt τ)) ≤ ρ := by
    by_cases h : Tall γ p
    · refine ⟨Set.range (U.bound p),?_,?_⟩
      · intro a ap
        obtain ⟨i,hi⟩ := Windows.later_point hg.aleph0_le (U.code p a)
        exact ⟨_,Set.mem_range_self i,(U.above p i h a ap hi).le,U.below p i h⟩
      intro a ap
      have sub : Set.range (U.bound p) ∩ Set.Iic a ⊆
          U.bound p '' Set.Iic (U.code p a) := by
        rintro _ ⟨⟨i,rfl⟩,hi⟩
        exact ⟨i,show i ≤ U.code p a from le_of_not_gt fun lt =>
          (U.above p i h a ap lt).not_ge hi,rfl⟩
      exact (mk_le_mk_of_subset sub).trans (mk_image_le.trans
        (Order.lt_succ_iff.mp ((closed_initial_lt hg.aleph0_le _).trans_eq eq)))
    exact ⟨N.step p,fun _ ap => N.lower h ap,fun _ _ =>
      (mk_le_mk_of_subset Set.inter_subset_left).trans (N.small _)⟩
  choose C enough sm using ex
  exact ⟨⟨C,enough,sm⟩⟩

structure Route (ρ τ : Cardinal.{0}) extends Lines ρ τ where
  go : Pt τ → Pt τ → Pt τ
  mem : ∀ p, ∀ a ≤ p, go p a ∈ C p ∨ go p a = p
  up : ∀ p, ∀ a ≤ p, a ≤ go p a
  down : ∀ p, ∀ a < p, go p a < p
  first : ∀ p a x, a ≤ x → (x ∈ C p ∨ x = p) → go p a ≤ x

theorem route (L : Lines ρ τ) : Nonempty (Route ρ τ) := by
  have pick (p a : Pt τ) : ∃ v,
      (a ≤ p → (v ∈ L.C p ∨ v = p) ∧ a ≤ v) ∧
      (a < p → v < p) ∧ ∀ x, a ≤ x → (x ∈ L.C p ∨ x = p) → v ≤ x := by
    let S := {x | a ≤ x ∧ (x ∈ L.C p ∨ x = p)}
    by_cases h : S.Nonempty
    · let b := wellFounded_lt.min S h
      have hb : b ∈ S := wellFounded_lt.min_mem _ _
      refine ⟨b,fun _ => ⟨hb.2,hb.1⟩,?_,fun x ax hx =>
        wellFounded_lt.min_le (show x ∈ S from ⟨ax,hx⟩)⟩
      intro ap
      obtain ⟨r,hr,ar,rp⟩ := L.enough p a ap
      exact (wellFounded_lt.min_le (show r ∈ S from ⟨ar,.inl hr⟩)).trans_lt rp
    exact ⟨a,fun ap => (h ⟨p,ap,.inr rfl⟩).elim,fun ap => ap,fun _ ax _ => ax⟩
  choose f hf using pick
  exact ⟨⟨L,f,fun p a h => ((hf p a).1 h).1,fun p a h => ((hf p a).1 h).2,
    fun p a => (hf p a).2.1,fun p a => (hf p a).2.2⟩⟩

end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}
open RowTests
variable (L : Route ρ τ)

theorem Route.same (reg : γ.IsRegular) (lt : ρ < γ) {δ p : Pt τ} (deep : Depth δ γ)
    (dp : δ < p) :
    ∃ a < δ, ∀ t, a < t → t < δ → L.go p t = L.go p δ := by
  have sm : #(L.C p ∩ Set.Iio δ : Set (Pt τ)) < γ := by
    have sub : L.C p ∩ Set.Iio δ ⊆ L.C p ∩ Set.Iic δ :=
      fun _ h => ⟨h.1,(Set.mem_Iio.mp h.2).le⟩
    exact (mk_le_mk_of_subset sub).trans_lt ((L.short p δ dp).trans_lt lt)
  obtain ⟨a,ad,ha⟩ := deep.bounds reg sm Subtype.val (fun x => x.property.2)
  refine ⟨a,ad,fun t at' td => ?_⟩
  have tp := td.trans dp
  have hr := L.mem p t tp.le
  have le : δ ≤ L.go p t := by
    by_contra! bad
    have h : L.go p t ∈ L.C p := hr.resolve_right (L.down p t tp).ne
    exact at'.asymm ((L.up p t tp.le).trans_lt
      (ha ⟨L.go p t,h,bad⟩))
  exact le_antisymm (L.first p t _ (td.le.trans (L.up p δ dp.le)) (L.mem p δ dp.le))
    (L.first p δ _ le hr)

variable (A : Pt τ → Pt η × Pt η)

def read (L : Route ρ τ) (A : Pt τ → Pt η × Pt η) : ℕ → Shade η τ
  | 0 => fun p _ => A p
  | k+1 => fun p t => read L A k (L.go p t) t

theorem visits (reg : γ.IsRegular) (lt : ρ < γ) {δ : Pt τ} (deep : Depth δ γ)
    (p : Pt τ) (dp : δ ≤ p) :
    ∃ k b, b < δ ∧ ∀ t, b < t → t < δ → read L A k p t = A δ := by
  induction p using (wellFounded_lt (α := Pt τ)).induction with
  | h p ih =>
    rcases dp.eq_or_lt with rfl|less
    · obtain ⟨f,_,lo,_⟩ := deep
      obtain ⟨i⟩ := pt_nonempty reg.aleph0_le
      exact ⟨0,_,lo i,fun _ _ _ => rfl⟩
    obtain ⟨a,ad,ha⟩ := L.same reg lt deep less
    obtain ⟨k,b,bd,hb⟩ := ih _ (L.down p δ less) (L.up p δ less.le)
    refine ⟨k+1,max a b,max_lt ad bd,fun t ht td => ?_⟩
    change read L A k (L.go p t) t = A δ
    rw [ha t (max_lt_iff.mp ht).1 td]
    exact hb t (max_lt_iff.mp ht).2 td

theorem labelling (he : ℵ₀ ≤ η) (D : InitialParts.Assignment η γ τ) :
    ∃ a : Pt τ → Pt η × Pt η, ∀ i j, stationary {d | Depth d γ ∧ a d = (i,j)} := by
  classical
  obtain ⟨i₀⟩ := pt_nonempty he
  have ex (d) : ∃ p : Pt η × Pt η, ∀ i j, D.tag d i j → p = (i,j) := by
    by_cases h : ∃ i j, D.tag d i j
    · obtain ⟨i,j,h⟩ := h
      exact ⟨(i,j),fun k l hk => Prod.ext (D.unique h hk).1 (D.unique h hk).2⟩
    exact ⟨(i₀,i₀),fun i j e => (h ⟨i,j,e⟩).elim⟩
  choose f hf using ex
  refine ⟨f,fun i j u a => ?_⟩
  obtain ⟨d,⟨hd,tag⟩,up,closed⟩ := D.many i j u a
  exact ⟨d,⟨hd,hf _ _ _ tag⟩,up,closed⟩

end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T}

theorem common {I : Type} [Countable I] [Nonempty I]
    (hp : CardinalCountableColorRamsey theta) (F : I → Graphs Label) :
    ∃ X : Set Label, #X = theta ∧ ∀ i, (F i).Free X := by
  classical
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat I
  let G (n) := F (Function.invFun e n)
  obtain ⟨X,_,big,free⟩ := graph_products (X := fun _ => Label) hp G (fun x _ => x)
    (A := Set.univ) (mk_univ.trans (mk_ord_toType _))
  refine ⟨X,big,fun i => ?_⟩
  have eq : F i = G (e i) := congrArg F (Function.leftInverse_invFun inj i).symm
  rw [eq]
  exact fun x hx y hy => free _ x ⟨x,hx,rfl⟩ y ⟨y,hy,rfl⟩

end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LocalRows
open High RowTests
variable {η ρ γ τ : Cardinal.{0}}

abbrev Reading (η τ : Cardinal.{0}) := ℕ → Pt τ → Pt τ → Pt η

def Lands (F : Reading η τ) : Prop :=
  ∀ (u : Pt τ → Pt τ) j a, ∃ δ, a < δ ∧ ClubTests.ClosedAt u δ ∧
    ∀ p > δ, ∃ k b, b < δ ∧ ∀ t, b < t → t < δ → F k p t = j

theorem land (he : ℵ₀ ≤ η) (hg : γ.IsRegular) (lt : ρ < γ)
    (D : InitialParts.Assignment η γ τ) (L : Paint.Route ρ τ) :
    ∃ F : Reading η τ, Lands F := by
  obtain ⟨A,hA⟩ := Paint.labelling he D
  refine ⟨fun k p t => (Paint.read L A k p t).2,fun u j a => ?_⟩
  obtain ⟨d,⟨deep,eq⟩,ad,cl⟩ := hA j j u a
  refine ⟨d,ad,cl,fun p dp => ?_⟩
  obtain ⟨k,b,bd,ok⟩ := Paint.visits L A hg lt deep p dp.le
  exact ⟨k,b,bd,fun t bt td => congrArg Prod.snd ((ok t bt td).trans eq)⟩

theorem at_level {J : ℕ → ℕ} (hj : StrictMono J) {m n : ℕ} (mn : m < n) :
    ∃ F : Reading (Upper J m) (Upper J n), Lands F := by
  have le : Upper J m ≤ Middle J n := level_mono (Nat.succ_le_succ (hj mn))
  have lt : Lower J n < Middle J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n)).symm
  have gt : Middle J n < Upper J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n+1)).symm
  obtain ⟨D⟩ := InitialParts.split (level_infinite _) le (reg_level_succ (J n)) gt
  obtain ⟨U⟩ := ticks (J n+1)
  obtain ⟨C⟩ := Paint.lines (reg_level_succ _) (level_succ _) U
  obtain ⟨L⟩ := Paint.route C
  exact land (level_infinite _) (reg_level_succ _) lt D L

end Erdos1168.LocalRows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LocalRows
open High RowTests
variable {η ρ γ τ : Cardinal.{0}}
variable (S : Sheet ρ γ τ) (X : Set Label) (F : Reading η τ)

def Ready (j : Pt η) (v : Pt τ → Pt τ) : Prop :=
  ∀ y, Plenty S X y → ∀ c ∈ (S.P y).val, ClubTests.ClosedAt v c →
    ∃ x ∈ X, ∃ k, F k c (S.h x) = j ∧ S.test x y c

theorem ready (ht : τ.IsRegular) (rg : ρ < γ) (L : Lands F) (j : Pt η) :
    ∃ v, Ready S X F j v := by
  obtain ⟨u,hu⟩ := High.close S X ht
  choose v farther closed visit using L u j
  refine ⟨v,fun y ok c hc good => ?_⟩
  obtain ⟨a,ac,above⟩ := (S.high y c hc).above ((S.P y).property.trans_lt rg)
  let t := max a (S.d y c)
  have tc : t < c := max_lt ac (S.below y c hc)
  have dp := good t tc
  obtain ⟨k,s,sd,okF⟩ := visit t c dp
  let b := max t s
  have bd : b < v t := max_lt (farther t) sd
  have cd := closed t
  obtain ⟨x,hx,bx,hxy,hyx⟩ := ok b
  let C := S.D.stamp (cut (S.P x) b)
  let D := S.D.stamp (cut (S.P y) b)
  have req : Request S X b C D x := ⟨hx,bx,S.D.covers _,
    fun r hr p hp => hyx r hr p (S.D.sub _ _ hp)⟩
  obtain ⟨w,⟨hw,bw,inc,clear⟩,low⟩ :=
    hu b C (S.D.listed _ _) D (S.D.listed _ _) ⟨x,req⟩
  have wd := low.trans (cd b bd)
  have wc := wd.trans dp
  refine ⟨w,hw,k,okF _ ((le_max_right _ _).trans_lt bw) wd,
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt bw),wc,?_⟩
  intro p hp pc
  have pb : p < b := (above p hp pc).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨pb.trans bw,fun r hr rp => hxy p hp r (S.D.sub _ _
      (inc (show r ∈ (cut (S.P w) b).val from ⟨hr,rp.trans pb⟩))) rp,
    fun r hr pr => clear r hr p (S.D.covers (cut (S.P y) b) ⟨hp,pb⟩) pr⟩

end Erdos1168.LocalRows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LocalRows
open High RowTests
variable {η ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T}
variable (B : Prepared W)
variable (m : ℕ) (F : ∀ n, m < n → Reading η (T n))

theorem rules (E : Setting R G T) (L : ∀ n h, Lands (F n h))
    (X : Set Label) (j : Pt η) :
    ∃ u : Rules T, ∀ n, ∀ h : m < n, Ready (B.S n) X (F n h) j (u n) := by
  have step (n) : ∃ v, ∀ h : m < n, Ready (B.S n) X (F n h) j v := by
    by_cases h : m < n
    · obtain ⟨v,hv⟩ := ready (B.S n) X (F n h) (E.ht n) (E.rg n) (L n h) j
      exact ⟨v,fun _ => hv⟩
    exact ⟨id,fun e => (h e).elim⟩
  exact Classical.skolem.mp step

end Erdos1168.LocalRows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Pt χ → VectorOn T} {d : VectorOn T}

def Below (x y : VectorOn T) : Prop := ∃ m, ∀ n ≥ m, x n < y n

theorem Below.trans {x y z : VectorOn T} (h : Below x y) (k : Below y z) :
    Below x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨max i j,fun n hn => (hi n (le_of_max_le_left hn)).trans
    (hj n (le_of_max_le_right hn))⟩

def Rising (f : Pt χ → VectorOn T) : Prop :=
  ∀ ⦃x y⦄, x < y → Below (f x) (f y)

def Roof (f : Pt χ → VectorOn T) (d : VectorOn T) : Prop :=
  ∀ x, Below (f x) d

def Exact (f : Pt χ → VectorOn T) (d : VectorOn T) : Prop :=
  Roof f d ∧ ∀ b, Below b d → ∃ x, Below b (f x)

theorem repeated {I : Type} (reg : χ.IsRegular) (sm : #I < χ) (s : Pt χ → I) :
    ∃ x, ∀ y, ∃ z, y < z ∧ s z = s x := by
  obtain ⟨i,hi⟩ := InitialParts.large_part reg sm s
  have eq := hi.antisymm ((mk_set_le _).trans_eq (mk_ord_toType _))
  obtain ⟨w⟩ := pt_nonempty reg.aleph0_le
  obtain ⟨x,hx,_⟩ := above_on_row reg.aleph0_le eq.symm w
  refine ⟨x,fun y => ?_⟩
  obtain ⟨z,hz,yz⟩ := above_on_row reg.aleph0_le eq.symm y
  exact ⟨z,yz,(show s z = i from hz).trans (show s x = i from hx).symm⟩

theorem round (reg : χ.IsRegular) (sm : #(ℕ → Stage) < χ) (inc : Rising f)
    (w : Stage → VectorOn T) (hw : ∃ j, Roof f (w j)) :
    ∃ g, Roof f g ∧ ∃ x, ∀ n j, f x n < w j n → g n ≤ w j n := by
  obtain ⟨j,hj⟩ := hw
  have pick (x) (n) : ∃ k, ∀ l, f x n < w l n →
      f x n < w k n ∧ w k n ≤ w l n := by
    by_cases h : ∃ l, f x n < w l n
    · obtain ⟨k,hk,least⟩ := least_above (fun l => w l n) _ h
      exact ⟨k,fun l hl => ⟨hk,least l hl⟩⟩
    exact ⟨j,fun l hl => (h ⟨l,hl⟩).elim⟩
  choose s hs using pick
  obtain ⟨x,hx⟩ := repeated reg sm s
  refine ⟨fun n => w (s x n) n,fun y => ?_,x,fun n l h => (hs x n l h).2⟩
  obtain ⟨z,yz,hz⟩ := hx y
  obtain ⟨m,hm⟩ := inc yz
  obtain ⟨k,hk⟩ := hj z
  refine ⟨max m k,fun n hn => (hm n (le_of_max_le_left hn)).trans ?_⟩
  rw [← hz]
  exact (hs z n j (hk n (le_of_max_le_right hn))).1

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Pt χ → VectorOn T} {a : VectorOn T}

theorem least_stabilises (b : Stage → VectorOn T) (v : VectorOn T) :
    ∃ j, ∀ i, v i < b j i → ∃ k < j, v i < b k i ∧ b k i ≤ b j i := by
  have ne : Nonempty Stage := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (reg_level_succ 0).pos.ne')
  have least (i) : ∃ k, ∀ l, v i < b l i → v i < b k i ∧ b k i ≤ b l i := by
    by_cases h : ∃ l, v i < b l i
    · obtain ⟨k,hk,hh⟩ := least_above (fun l => b l i) _ h
      exact ⟨k,fun l hl => ⟨hk,hh l hl⟩⟩
    exact ⟨Classical.choice ne,fun l hl => (h ⟨l,hl⟩).elim⟩
  choose k hk using least
  have hi : ℵ₀ < level 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl,level_succ]
    exact (level_infinite 0).trans_lt (Order.lt_succ _)
  obtain ⟨j,hj⟩ := small_initial_segment (reg_level_succ 0) (Set.range k)
    (mk_range_le.trans_lt (mk_nat.trans_lt hi))
  exact ⟨j,fun i he => ⟨k i,hj _ (Set.mem_range_self i),hk i j he⟩⟩

theorem exact_bound (reg : χ.IsRegular) (size : #Stage < χ)
    (sm : #(ℕ → Stage) < χ) (inc : Rising f) (roof : Roof f a) : ∃ g, Exact f g := by
  classical
  by_contra h
  have step (j : Stage) (p : ∀ k, k < j → Pt χ × VectorOn T) :
      ∃ d : Pt χ × VectorOn T,
        (∀ x m, ∃ i ≥ m, f x i ≤ d.2 i) ∧
        ∃ m, ∀ i ≥ m, ∀ k (e : k < j),
          f d.1 i < (p k e).2 i → d.2 i < (p k e).2 i := by
    let w (k : Stage) : VectorOn T := if e : k < j then (p k e).2 else a
    have top : ∃ k, Roof f (w k) := ⟨j,by simpa [w] using roof⟩
    obtain ⟨g,hg,x,hx⟩ := round reg sm inc w top
    have bad : ¬ Exact f g := fun e => h ⟨g,e⟩
    unfold Exact at bad
    have no := mt (And.intro hg) bad
    unfold Below at no
    push Not at no
    obtain ⟨b,⟨m,hm⟩,hb⟩ := no
    refine ⟨(x,b),hb,m,fun i hi k e he => (hm i hi).trans_le ?_⟩
    have r := hx i k
    rw [show w k = (p k e).2 from dif_pos e] at r
    exact r he
  choose G hG using step
  let d := wellFounded_lt.fix (C := fun _ : Stage => Pt χ × VectorOn T) G
  have good (j : Stage) : (∀ x m, ∃ i ≥ m, f x i ≤ (d j).2 i) ∧
      ∃ m, ∀ i ≥ m, ∀ k < j, f (d j).1 i < (d k).2 i →
        (d j).2 i < (d k).2 i := by
    rw [show d j = G j (fun k _ => d k) from WellFounded.fix_eq _ _ _]
    exact hG j _
  obtain ⟨z,hz⟩ := small_initial_segment reg (Set.range fun j => (d j).1)
    (mk_range_le.trans_lt size)
  obtain ⟨y,_,hy⟩ := above_on_row reg.aleph0_le (S := Set.univ) (mk_univ.trans (mk_ord_toType _)) z
  obtain ⟨j,hj⟩ := least_stabilises (fun j => (d j).2) (f z)
  obtain ⟨m,hm⟩ := (good j).2
  obtain ⟨n,hn⟩ := inc (hz _ (Set.mem_range_self (f := fun k => (d k).1) j))
  obtain ⟨l,hl⟩ := inc hy
  obtain ⟨i,hi,he⟩ := (good j).1 y (max m (max n l))
  obtain ⟨hmi,hni,hli⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hi)
  obtain ⟨k,hk,h1,h2⟩ := hj i ((hl i hli).trans_le he)
  exact (hm i hmi k hk ((hn i hni).trans h1)).not_ge h2

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

theorem bound_power (n : ℕ) (le : level (n+1) ≤ σ) (hρ : ρ < level (n+1)) (h : level n ^ ρ ≤ σ) :
    level (n+1) ^ ρ ≤ σ := by
  let V := Pt (level (n+1))
  let I := Pt ρ
  let U (b : V) := {f : I → V | ∀ i, f i < b}
  have each (b : V) : #(U b) ≤ σ := by
    let g (f : U b) (i : I) : Set.Iio b := ⟨f.val i,f.property i⟩
    have inj : Function.Injective g := by
      intro f f' eq
      exact Subtype.ext (funext fun i =>
        congrArg (fun x : Set.Iio b => x.val) (congrFun eq i))
    refine (mk_le_of_injective inj).trans ?_
    have hb : #(Set.Iio b) ≤ level n :=
      Order.lt_succ_iff.mp ((initial_lt b).trans_eq (level_succ n))
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (power_le_power_right hb).trans h
  have full : (⋃ b, U b) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => Set.mem_iUnion.mpr ?_
    apply above_image f
    rw [cof_toType,(reg_level_succ n).cof_ord,mk_ord_toType]
    exact hρ
  have bound := bounded_union ((level_infinite _).trans le)
    ((mk_ord_toType _).trans_le le) U each
  rw [full,mk_univ,mk_arrow,Cardinal.lift_id,Cardinal.lift_id,
    mk_ord_toType,mk_ord_toType] at bound
  exact bound

theorem strings (hc : 𝔠 ≤ σ) {n : ℕ} (le : level n ≤ σ) :
    level n ^ ℵ₀ ≤ σ := by
  induction n with
  | zero =>
    have h : level 0 ≤ 2 ^ ℵ₀ := by
      simpa only [level,Nat.cast_zero,aleph_zero] using (cantor ℵ₀).le
    refine (power_le_power_right h).trans ?_
    rw [← power_mul,mul_eq_self le_rfl,two_power_aleph0]
    exact hc
  | succ n ih =>
    have lt : level n < level (n+1) :=
      (Order.lt_succ _).trans_eq (level_succ n).symm
    exact bound_power n le ((level_infinite _).trans_lt lt) (ih (lt.le.trans le))

theorem count {n k : ℕ} (hc : 𝔠 ≤ level n) (le : k ≤ n) :
    #(ℕ → Pt (level k)) < level (n+1) := by
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_ord_toType,level_succ n]
  exact Order.lt_succ_iff.mpr (strings hc (level_mono le))

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Pt χ → VectorOn T} {d : VectorOn T}

theorem lower (reg : χ.IsRegular) (inf : ℵ₀ ≤ σ)
    (sm : #(ℕ → Pt σ) < χ) (inc : Rising f) (h : Exact f d) :
    ∃ k, ∀ n ≥ k, σ < Order.cof (Set.Iio (d n)) := by
  classical
  let _ := pt_nonempty inf
  choose p hp using fun n => short_net (I := Pt σ) (d n)
  choose s hs using fun x n => hp n (f x n)
  obtain ⟨x,hx⟩ := repeated reg sm s
  let b (n) := if Order.cof (Set.Iio (d n)) ≤ σ then p n (s x n) else f x n
  obtain ⟨a,ha⟩ := h.1 x
  have lo : Below b d := by
    refine ⟨a,fun n hn => ?_⟩
    dsimp only [b]
    split
    · rename_i e
      exact (hs x n (e.trans_eq (mk_ord_toType _).symm) (ha n hn)).2
    exact ha n hn
  obtain ⟨y,hy⟩ := h.2 b lo
  obtain ⟨z,yz,eq⟩ := hx y
  obtain ⟨k,hk⟩ := hy.trans (inc yz)
  obtain ⟨l,hl⟩ := h.1 z
  refine ⟨max k l,fun n hn => lt_of_not_ge fun e => ?_⟩
  have up := hk n (le_of_max_le_left hn)
  dsimp only [b] at up
  rw [if_pos e,← eq] at up
  exact up.not_ge (hs z n (e.trans_eq (mk_ord_toType _).symm)
    (hl n (le_of_max_le_right hn))).1

theorem upper (reg : χ.IsRegular) (h : Exact f d) :
    ∃ k, ∀ n ≥ k, Order.cof (Set.Iio (d n)) ≤ χ := by
  classical
  obtain ⟨x⟩ := pt_nonempty reg.aleph0_le
  obtain ⟨k,hk⟩ := h.1 x
  have pick (n) : ∃ b : Pt (T n), (k ≤ n → b < d n) ∧
      (χ < Order.cof (Set.Iio (d n)) → ∀ i, f i n < d n → f i n < b) := by
    by_cases e : χ < Order.cof (Set.Iio (d n))
    · have tall : High.Tall (Order.succ χ) (d n) := Order.succ_le_of_lt e
      obtain ⟨b,bd,hb⟩ := tall.above (A := Set.range fun i => f i n)
        (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt (Order.lt_succ _)))
      exact ⟨b,fun _ => bd,fun _ i => hb _ (Set.mem_range_self i)⟩
    exact ⟨_,hk n,fun h => (e h).elim⟩
  choose b lo up using pick
  obtain ⟨i,l,hl⟩ := h.2 b ⟨k,lo⟩
  obtain ⟨m,hm⟩ := h.1 i
  exact ⟨max l m,fun n hn => le_of_not_gt fun e =>
    (hl n (le_of_max_le_left hn)).asymm (up n e i (hm n (le_of_max_le_right hn)))⟩

theorem ranks {k : ℕ} {f : Pt (level (k+1)) → VectorOn T} (hc : 𝔠 ≤ level k)
    (inc : Rising f) (h : Exact f d) :
    ∃ l, ∀ n ≥ l, Order.cof (Set.Iio (d n)) = level (k+1) := by
  obtain ⟨l,hl⟩ := lower (reg_level_succ _) (level_infinite _) (count hc le_rfl) inc h
  obtain ⟨m,hm⟩ := upper (reg_level_succ _) h
  refine ⟨max l m,fun n hn => le_antisymm (hm n (le_of_max_le_right hn)) ?_⟩
  exact (level_succ k).trans_le (Order.succ_le_of_lt (hl n (le_of_max_le_left hn)))

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

theorem depth {p : Pt τ} (reg : χ.IsRegular)
    (eq : Order.cof (Set.Iio p) = χ) : Depth p χ := by
  obtain ⟨S,co,sz⟩ := Order.exists_cof_eq (Set.Iio p)
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType χ).trans (sz.trans eq).symm)
  have step (i : Pt χ) (v : ∀ j, j < i → Set.Iio p) :
      ∃ d : Set.Iio p, (e i).val < d ∧ ∀ j (h : j < i), v j h < d := by
    let A := Set.range (fun j : Set.Iio i => v j.val j.property)
    have sm : #({(e i).val} ∪ A : Set (Set.Iio p)) < χ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le
        ((mk_singleton _).trans_lt (one_lt_aleph0.trans_le reg.aleph0_le))
        (mk_range_le.trans_lt (initial_lt i)))
    obtain ⟨d,hd⟩ := above_image (fun j : ({(e i).val} ∪ A : Set (Set.Iio p)) => j.val)
      (sm.trans_eq eq.symm)
    exact ⟨d,hd ⟨_,.inl rfl⟩,fun j h => hd ⟨_,.inr (Set.mem_range_self ⟨j,h⟩)⟩⟩
  choose G hG using step
  let v := wellFounded_lt.fix (C := fun _ : Pt χ => Set.Iio p) G
  have hv (i) : (e i).val < v i ∧ ∀ j < i, v j < v i := by
    rw [show v i = G i (fun j _ => v j) from WellFounded.fix_eq _ _ _]
    exact hG i _
  refine ⟨fun i => (v i).val,fun i j h => (hv j).2 i h,fun i => (v i).property,?_⟩
  intro a ha
  obtain ⟨x,hx,le⟩ := co ⟨a,ha⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  have lt := (hv i).1
  rw [hi] at lt
  exact ⟨i,le.trans_lt lt⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Label → VectorOn T}

theorem strict (ht : ∀ n, (T n).IsRegular) (cof : TailCofinal f) :
    ∃ g : Label → VectorOn T, Rising g ∧ TailCofinal g := by
  choose hi up using fun x n => Windows.later_point (ht n).aleph0_le (f x n)
  choose t ht using fun x => cof (hi x)
  obtain ⟨p,mono,skip⟩ := Assignments.skipping t
  refine ⟨f ∘ p,fun x y xy => ?_,fun d => ?_⟩
  · obtain ⟨m,hm⟩ := ht (p x) (p y) (skip x y xy)
    exact ⟨m,fun n hn => (up _ n).trans_le (hm n hn)⟩
  obtain ⟨z,hz⟩ := cof d
  exact ⟨z,fun x hx => hz (p x) (hx.trans_le (mono.id_le x))⟩

structure Limit (f : Label → VectorOn T) (δ : Label) (χ : Cardinal.{0})
    (d : VectorOn T) : Prop where
  up : ∀ x < δ, Below (f x) d
  reaches : ∀ b, Below b d → ∃ x < δ, Below b (f x)
  deep : ∃ l, ∀ n ≥ l, Depth (d n) χ

theorem limits {k : ℕ} (hc : 𝔠 ≤ level k) (one : 1 ≤ k)
    (inc : Rising f) {δ : Label} (eq : Order.cof (Set.Iio δ) = level (k+1)) :
    ∃ d, Limit f δ (level (k+1)) d := by
  obtain ⟨a,mono,lo,co⟩ := depth (reg_level_succ _) eq
  let g := f ∘ a
  have rise : Rising g := fun _ _ xy => inc (mono xy)
  have roof : Roof g (f δ) := fun x => inc (lo x)
  have sm : #Stage < level (k+1) := (mk_ord_toType _).trans_lt
    ((level_mono one).trans_lt ((Order.lt_succ _).trans_eq (level_succ _).symm))
  obtain ⟨d,h⟩ := exact_bound (reg_level_succ k) sm (count hc one) rise roof
  obtain ⟨l,hl⟩ := ranks hc rise h
  refine ⟨d,fun x hx => ?_,fun b hb => ?_,l,fun n hn => depth (reg_level_succ _) (hl n hn)⟩
  · obtain ⟨i,hi⟩ := co x hx
    exact (inc hi).trans (h.1 i)
  obtain ⟨i,hi⟩ := h.2 b hb
  exact ⟨a i,lo i,hi⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High
variable {R G : ℕ → Cardinal.{0}} {W : High.Lists R G T}
variable {f : Label → VectorOn T} {δ : Label} {d : VectorOn T}

def Rich (W : High.Lists R G T) (u : Rules T) (δ : Label) (d : VectorOn T) : Prop :=
  ∀ g, Below g d → ∃ t < δ, ∃ l, ∀ n ≥ l, ∃ p ∈ W.atLevel t n,
    ClubTests.ClosedAt (u n) p ∧ g n < p ∧ p < d n

theorem between (E : Setting R G T) (cof : TailCofinal f) (hw : Guesses W)
    (u : Rules T) (x : Label) :
    ∃ t y l, ∀ n ≥ l, ∃ p ∈ W.atLevel t n,
      ClubTests.ClosedAt (u n) p ∧ f x n < p ∧ p < f y n := by
  obtain ⟨t,k,hk⟩ := hw (fun n p => max (u n p) (f x n))
  choose b hb using fun n => small_initial_segment (E.ht n) _ ((W.small t n).trans_lt
    ((E.rg n).trans (E.gt n)))
  obtain ⟨a,ha⟩ := cof b
  obtain ⟨y,ay⟩ := Windows.later_point theta_regular.aleph0_le a
  obtain ⟨j,hj⟩ := ha y ay
  refine ⟨t,y,max k j,fun n hn => ?_⟩
  obtain ⟨p,hp,h⟩ := hk n (le_of_max_le_left hn)
  obtain ⟨c,cp,_⟩ := (W.tall t n p hp).above (A := ∅) (by simp [(E.hg n).pos])
  exact ⟨p,hp,fun a ap => (max_lt_iff.mp (h a ap)).1,(max_lt_iff.mp (h c cp)).2,
    (hb n p hp).trans_le (hj n (le_of_max_le_right hn))⟩

theorem rich (E : Setting R G T) (cof : TailCofinal f) (hw : Guesses W)
    (u : Rules T) :
    ∃ c : Label → Label, ∀ ⦃δ χ d⦄, ClubTests.ClosedAt c δ → Limit f δ χ d →
      Rich W u δ d := by
  choose t y k hk using between E cof hw u
  refine ⟨fun x => max (t x) (y x),fun δ χ d cl hd g hg => ?_⟩
  obtain ⟨x,hx,j,hj⟩ := hd.reaches g hg
  obtain ⟨tx,yx⟩ := max_lt_iff.mp (cl x hx)
  obtain ⟨l,hl⟩ := hd.up _ yx
  refine ⟨_,tx,max (k x) (max j l),fun n hn => ?_⟩
  obtain ⟨kn,jn,ln⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hn)
  obtain ⟨p,hp,ok,lt,up⟩ := hk x n kn
  exact ⟨p,hp,ok,(hj n jn).trans lt,up.trans (hl n ln)⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

def At (A : Set (Pt τ)) (l : Pt τ → Pt τ) (p : Pt τ) : Set (Pt τ) :=
  {d ∈ A | l d < p ∧ p < d}

theorem finite {A : Set (Pt τ)} {l : Pt τ → Pt τ}
    (u : Pt τ → Pt χ) (inj : Set.InjOn u A)
    (cut : ∀ a ∈ A, ∀ d ∈ A, a < d → u a < u d → a < l d) (p : Pt τ) :
    #(At A l p) < ℵ₀ := by
  by_contra! big
  have le : typeLT (Pt ℵ₀) ≤ typeLT (At A l p) := by
    rw [type_toType]
    exact (ord_le_ord.mpr big).trans (ord_le_type _)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp le
  let v (i : Pt ℵ₀) := (e i).val
  obtain ⟨i⟩ := pt_nonempty (le_refl ℵ₀)
  obtain ⟨_,⟨x,rfl⟩,low⟩ := wellFounded_lt.has_min (Set.range fun j => u (v j))
    ⟨_,Set.mem_range_self i⟩
  obtain ⟨y,xy⟩ := Windows.later_point (le_refl ℵ₀) x
  have lt : v x < v y := e.map_rel_iff.mpr xy
  obtain ⟨hx,_,px⟩ := (e x).property
  obtain ⟨hy,yp,_⟩ := (e y).property
  have uv : u (v x) < u (v y) :=
    lt_of_le_of_ne (le_of_not_gt (low _ (Set.mem_range_self y))) fun eq =>
      lt.ne (inj hx hy eq)
  exact px.asymm ((cut _ hx _ hy lt uv).trans yp)

structure Bands (A : Set (Pt τ)) where
  l : Pt τ → Pt τ
  below : ∀ d ∈ A, l d < d
  few : ∀ p, #(At A l p) < ℵ₀

theorem bands (reg : χ.IsRegular) {A : Set (Pt τ)}
    (size : #A ≤ χ) (deep : ∀ d ∈ A, Depth d χ) : Nonempty (Bands A) := by
  classical
  obtain ⟨e⟩ : Nonempty (A ↪ Pt χ) := size.trans_eq (mk_ord_toType χ).symm
  obtain ⟨i⟩ := pt_nonempty reg.aleph0_le
  let u (d : Pt τ) : Pt χ := if h : d ∈ A then e ⟨d,h⟩ else i
  have inj : Set.InjOn u A := by
    intro a ha b hb eq
    simp only [u,dif_pos ha,dif_pos hb] at eq
    exact congrArg Subtype.val (e.injective eq)
  have pick (d) : ∃ t, d ∉ A ∨ t < d ∧ ∀ a ∈ A, a < d → u a < u d → a < t := by
    by_cases h : d ∈ A
    · let B := {a ∈ A | a < d ∧ u a < u d}
      let w (a : B) : Set.Iio (u d) := ⟨_,a.property.2.2⟩
      have iw : Function.Injective w := fun a b eq =>
        Subtype.ext (inj a.property.1 b.property.1 (congrArg Subtype.val eq))
      obtain ⟨t,td,up⟩ := (deep d h).bounds reg
        ((mk_le_of_injective iw).trans_lt (initial_lt (u d))) Subtype.val
          (fun a => a.property.2.1)
      exact ⟨t,.inr ⟨td,fun a ha ad au => up ⟨a,ha,ad,au⟩⟩⟩
    exact ⟨d,.inl h⟩
  choose l h using pick
  have hl := fun d (hd : d ∈ A) => (h d).resolve_left (not_not.mpr hd)
  exact ⟨⟨l,fun d h => (hl d h).1,
    finite u inj (fun a ha d hd => (hl d hd).2 a ha)⟩⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High LocalRows

def Reads (F : Reading η χ) : Prop :=
  ∀ (r : Pt χ → Pt χ) i, ∃ e, ∀ a : ℕ → Pt χ, (∀ n, e < a n) →
    ∃ b, r b < e ∧ ∀ t, b ≤ t → t ≤ r b → ∀ n, ∃ k, F k (a n) t = i

theorem reads (he : ℵ₀ ≤ η) (hg : γ.IsRegular) (lt : ρ < γ) (unc : ℵ₀ < γ)
    (inf : ℵ₀ ≤ χ)
    (D : InitialParts.Assignment η γ χ) (L : Paint.Route ρ χ) :
    ∃ F : Reading η χ, Reads F := by
  obtain ⟨A,hA⟩ := Paint.labelling he D
  obtain ⟨w⟩ := pt_nonempty inf
  refine ⟨fun k p t => (Paint.read L A k p t).2,fun r i => ?_⟩
  obtain ⟨e,⟨deep,eq⟩,_,cl⟩ := hA i i r w
  refine ⟨e,fun a ha => ?_⟩
  choose k b bd ok using fun n => Paint.visits L A hg lt deep (a n) (ha n).le
  obtain ⟨c,ce,bc⟩ := deep.bounds hg (mk_nat.trans_lt unc) b bd
  refine ⟨c,cl _ ce,fun t ct tc n => ⟨k n,?_⟩⟩
  exact congrArg Prod.snd ((ok n t ((bc n).trans_le ct)
    (tc.trans_lt (cl _ ce))).trans eq)

theorem readings {J : ℕ → ℕ} (hj : StrictMono J) {m n : ℕ} (mn : m < n) :
    ∃ F : Reading (Upper J m) (Upper J n), Reads F := by
  have le : Upper J m ≤ Middle J n := level_mono (Nat.succ_le_succ (hj mn))
  have lt : Lower J n < Middle J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n)).symm
  have gt : Middle J n < Upper J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n+1)).symm
  obtain ⟨D⟩ := InitialParts.split (level_infinite _) le (reg_level_succ (J n)) gt
  obtain ⟨U⟩ := ticks (J n+1)
  obtain ⟨C⟩ := Paint.lines (reg_level_succ _) (level_succ _) U
  obtain ⟨L⟩ := Paint.route C
  exact reads (level_infinite _) (reg_level_succ _) lt ((level_infinite _).trans_lt lt)
    (level_infinite _) D L

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

structure Degrees (χ τ : Cardinal.{0}) where
  step : Pt τ → Pt χ → Pt τ
  index : Pt τ → Pt τ → Pt χ
  low : ∀ d, Depth d χ → ∀ a, step d a < d
  up : ∀ d, Depth d χ → ∀ p < d, ∀ a, index d p ≤ a → p < step d a

theorem degrees (reg : χ.IsRegular) : Nonempty (Degrees χ τ) := by
  classical
  obtain ⟨w⟩ := pt_nonempty reg.aleph0_le
  have ex (d : Pt τ) : ∃ (v : Pt χ → Pt τ) (c : Pt τ → Pt χ),
      (Depth d χ → ∀ i, v i < d) ∧
      (Depth d χ → ∀ p < d, ∀ i, c p ≤ i → p < v i) := by
    by_cases h : Depth d χ
    · obtain ⟨a,inc,low,rise⟩ := h
      choose s hs using rise
      refine ⟨a,fun p => if e : p < d then s p e else w,fun _ => low,fun _ p hp i hi => ?_⟩
      simp only [dif_pos hp] at hi
      exact (hs p hp).trans_le (inc.monotone hi)
    exact ⟨fun _ => d,fun _ => w,fun e => (h e).elim,fun e => (h e).elim⟩
  choose v c low up using ex
  exact ⟨⟨v,c,low,up⟩⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

structure Lists (T : ℕ → Cardinal.{0}) where
  points : Label → ℕ → Set Label
  size : ∀ z j, #(points z j) ≤ T j
  cofinality : ∀ z j, ∀ δ ∈ points z j, Order.cof (Set.Iio δ) = T j

def Predict (D : Lists T) : Prop :=
  ∀ c : Label → Label, ∃ z, ∀ l, ∃ j ≥ l, ∃ δ ∈ D.points z j, ClubTests.ClosedAt c δ

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High
variable {R G : ℕ → Cardinal.{0}} {W : High.Lists R G T}
variable {f : Label → VectorOn T} {δ : Label} {d : VectorOn T}

theorem list {S : Set (Pt η)} (inf : ℵ₀ ≤ η) (size : #S ≤ ℵ₀) :
    ∃ r : ℕ → Pt η, ∀ i ∈ S, ∃ k, r k = i := by
  obtain ⟨a⟩ := pt_nonempty inf
  obtain ⟨e⟩ : Nonempty (S ↪ ℕ) := size.trans_eq mk_nat.symm
  refine ⟨Function.extend e Subtype.val (fun _ => a),fun i hi => ⟨e ⟨i,hi⟩,?_⟩⟩
  exact e.injective.extend_apply _ _ _

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High
variable {J : ℕ → ℕ}

def Guessing (T : ℕ → Cardinal.{0}) : Prop := ∃ D : Lists T, Predict D

universe u
end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

noncomputable abbrev size (s : ℕ) := level (s+2)

theorem increasing (hj : StrictMono J) : StrictMono (Upper J) := by
  intro j n jn
  have low : J j + 2 ≤ J n + 1 := Nat.succ_le_succ (hj jn)
  exact (level_mono low).trans_lt ((Order.lt_succ _).trans_eq (level_succ (J n+1)).symm)

theorem grow : StrictMono size := increasing (J := id) strictMono_id

theorem regular (s : ℕ) : (size s).IsRegular := reg_level_succ _

theorem uncountable (s : ℕ) : ℵ₀ < size s :=
  (level_infinite (s+1)).trans_lt ((Order.lt_succ _).trans_eq (level_succ _).symm)

theorem below_mu (δ : Label) : Order.cof (Set.Iio δ) < mu := by
  have co : IsCofinal (Set.univ : Set (Set.Iio δ)) :=
    fun a => ⟨a,Set.mem_univ _,le_rfl⟩
  have lt : Order.cof (Set.Iio δ) < theta :=
    (Order.cof_le co).trans_lt (mk_univ.trans_lt (initial_lt δ))
  have le : Order.cof (Set.Iio δ) ≤ mu := Order.lt_succ_iff.mp (lt.trans_eq theta_eq)
  apply lt_of_le_of_ne le
  intro eq
  have key := cof_ord_cof (typeLT (Set.Iio δ))
  rw [cof_type,eq] at key
  have low : mu.ord.cof = ℵ₀ := by
    rw [mu,ord_aleph,cof_omega isSuccLimit_omega0,cof_omega0]
  exact ((uncountable 0).trans (level_lt_mu 2)).ne (low.symm.trans key)

theorem place {δ : Label} {a : ℕ} (high : Tall (size a) δ) :
    ∃ s ≥ a, Order.cof (Set.Iio δ) = size s := by
  obtain ⟨i,hi⟩ := finite_index ((uncountable a).trans_le high) (below_mu δ)
  cases i with
  | zero =>
    have gt : level 1 < size a :=
      (level_mono (Nat.le_add_left 1 a)).trans_lt
        ((Order.lt_succ _).trans_eq (level_succ (a+1)).symm)
    exact (gt.not_ge (le_trans high hi.le)).elim
  | succ s =>
    have eq : Order.cof (Set.Iio δ) = size s := hi
    exact ⟨s,le_of_not_gt fun h => (grow h).not_ge (le_trans high eq.le),eq⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

theorem constant_cofinal :
    TailCofinal (show Label → VectorOn (fun _ => theta) from fun x _ => x) := by
  intro v
  obtain ⟨b,hb⟩ := countable_above theta_regular (mu_infinite.trans_lt mu_lt_theta) v
  exact ⟨b,fun y by' => ⟨0,fun n _ => (hb n).le.trans by'.le⟩⟩

theorem guess : LabelTest.Guessing size := by
  obtain ⟨W,hw⟩ := High.guesses (R := fun n => level (n+1)) (G := size)
    (T := fun _ => theta) (fun _ => theta_regular) (fun _ => level_infinite _)
    (fun n => level_succ (n+1)) (fun _ => (level_lt_mu _).trans mu_lt_theta)
    constant_cofinal
  let U (z : Label) (s : ℕ) := ⋃ a : Set.Iic s, W.atLevel z a.val
  let P (z s) := {δ ∈ U z s | Order.cof (Set.Iio δ) = size s}
  have sm (z s) : #(P z s) ≤ size s := by
    apply (mk_le_mk_of_subset (Set.sep_subset _ _)).trans
    refine bounded_union (uncountable s).le
      ((mk_set_le _).trans (mk_nat.trans_le (uncountable s).le)) _ (fun a => ?_)
    exact (W.small z a.val).trans
      (level_mono (Nat.succ_le_succ (Nat.le_succ_of_le a.property)))
  refine ⟨⟨P,sm,fun _ _ _ h => h.2⟩,fun u => ?_⟩
  obtain ⟨z,m,hm⟩ := hw (fun _ => u)
  refine ⟨z,fun l => ?_⟩
  obtain ⟨δ,hd,cl⟩ := hm _ (le_max_left m l)
  obtain ⟨s,hs,eq⟩ := place (W.tall _ _ _ hd)
  exact ⟨s,(le_max_right _ _).trans hs,δ,
    ⟨Set.mem_iUnion.mpr ⟨⟨_,hs⟩,hd⟩,eq⟩,cl⟩

theorem available {D : LabelTest.Lists size} (ok : LabelTest.Predict D) (L : Roster)
    (c : Label → Label) {Y : Set Label} (big : #Y = theta) (k : ℕ) :
    ∃ y ∈ Y, ∃ s ≥ k, ∃ z ∈ L.earlier s y, ∃ δ ∈ D.points z s,
      δ < y ∧ ClubTests.ClosedAt c δ := by
  obtain ⟨z,hz⟩ := ok c
  have sm : #(⋃ s, D.points z s) ≤ mu :=
    bounded_union mu_infinite (mk_nat.trans_le mu_infinite) _
      (fun s => (D.size z s).trans (level_lt_mu _).le)
  obtain ⟨a,ha⟩ := small_initial_segment theta_regular _ (sm.trans_lt mu_lt_theta)
  obtain ⟨y,hy,lt⟩ := above_full big (max z a)
  obtain ⟨zy,ay⟩ := max_lt_iff.mp lt
  obtain ⟨l,hl⟩ := L.ready z y zy
  obtain ⟨s,hs,δ,hd,cl⟩ := hz (max k l)
  exact ⟨y,hy,s,le_of_max_le_left hs,z,hl s (le_of_max_le_right hs),δ,hd,
    (ha δ (Set.mem_iUnion.mpr ⟨s,hd⟩)).trans ay,cl⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Tag (η τ : Cardinal.{0}) := Pt τ → Pt τ → Pt η

def Pass (S : Sheet ρ γ τ) (F : Tag η τ) (x y : Label) (p : Pt τ) (j : Pt η) : Prop :=
  p ∈ (S.P y).val ∧ F p (S.h x) = j ∧ S.test x y p

theorem same {S : Sheet ρ γ τ} {F : Tag η τ} {x y z : Label}
    {j k : Pt η} {r q p : Pt τ} (kj : k < j)
    (a : Pass S F x y r j) (b : Pass S F y z q k) (e : Pass S F x z p k) : p = q := by
  obtain ⟨hr,ar,dr,xr,_⟩ := a
  obtain ⟨hq,_,_,yq,onY⟩ := b
  obtain ⟨hp,ap,dp,xp,onX⟩ := e
  rcases lt_trichotomy p q with pq|eq|qp
  · obtain ⟨_,small,big⟩ := onY p hp pq
    rcases lt_trichotomy r p with lt|rfl|lt
    · exact (xr.asymm ((small r hr lt).trans dp)).elim
    · exact (kj.ne (ap.symm.trans ar)).elim
    exact (xp.asymm ((big r hr lt).trans dr)).elim
  · exact eq
  exact (yq.asymm (((onX q hq qp).1.trans xr).trans (S.above y r hr))).elim

variable {ρ' γ' τ' : Cardinal.{0}}
variable (A : Sheet ρ γ τ) (B : Sheet ρ' γ' τ')
variable (F : Tag η τ) (H : Tag η τ')
variable (I : Label → Pt τ → Pt τ' → Pt η) (v : Label → Pt η)

def arrow (x y : Label) : Prop :=
  v y < v x ∧ ∃ p q, Pass A F x y p (v y) ∧ Pass B H x y q (v y) ∧ I y p q = v x

theorem triangle {x y z : Label} (a : arrow A B F H I v x y)
    (b : arrow A B F H I v y z) (e : arrow A B F H I v x z) : False := by
  obtain ⟨ji,_,_,a₁,a₂,_⟩ := a
  obtain ⟨kj,_,_,b₁,b₂,by'⟩ := b
  obtain ⟨_,_,_,e₁,e₂,ex⟩ := e
  rw [same kj a₁ b₁ e₁,same kj a₂ b₂ e₂] at ex
  exact ji.ne (by'.symm.trans ex)

def graph : Graphs Label where
  edge _ x y := arrow A B F H I v x y ∨ arrow A B F H I v y x
  symm _ _ _ h := Or.symm h
  safe _ _ _ _ h k l := by
    rcases h with h|h <;> rcases k with k|k <;> rcases l with l|l
    · exact triangle A B F H I v h k l
    · exact (k.1.trans h.1).asymm l.1
    · exact triangle A B F H I v l k h
    · exact triangle A B F H I v l h k
    · exact triangle A B F H I v h l k
    · exact triangle A B F H I v k l h
    · exact (h.1.trans k.1).asymm l.1
    · exact triangle A B F H I v k h l

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open ListColumns (ListAt)
variable (S : Sheet ρ γ τ) (X : Set Label)

def part (b : Pt τ) (C D : ListAt ρ τ) (t : Pt τ) : Set Label :=
  {x | Request S X b C D x ∧ S.h x = t}

def pool : Set (Set Label) :=
  ⋃ b, ⋃ C : S.D.menu b, ⋃ D : S.D.menu b, Set.range (part S X b C.val D.val)

theorem pool_size (ht : τ.IsRegular) : #(pool S X) ≤ τ := by
  refine bounded_union ht.aleph0_le (mk_ord_toType _).le _ (fun b =>
    bounded_union ht.aleph0_le (S.D.short b).le _ (fun _ =>
      bounded_union ht.aleph0_le (S.D.short b).le _ (fun _ => ?_)))
  exact mk_range_le.trans_eq (mk_ord_toType _)

theorem in_pool {b : Pt τ} {C D : ListAt ρ τ}
    (hC : C ∈ S.D.menu b) (hD : D ∈ S.D.menu b) (t : Pt τ) :
    part S X b C D t ∈ pool S X :=
  Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨⟨C,hC⟩,Set.mem_iUnion.mpr
    ⟨⟨D,hD⟩,Set.mem_range_self t⟩⟩⟩

def Closed (u : Pt τ → Pt τ) : Prop :=
  ∀ b, ∀ C ∈ S.D.menu b, ∀ D ∈ S.D.menu b, (∃ t, #(part S X b C D t) = theta) →
    ∃ t, #(part S X b C D t) = theta ∧ t < u b

theorem close (ht : τ.IsRegular) : ∃ u, Closed S X u := by
  choose v hv using fun b (C : S.D.menu b) =>
    collect ht (S.D.short b) S.h (fun D => fun x => #(part S X b C.val D.val (S.h x)) = theta)
  choose u hu using fun b => small_initial_segment ht (Set.range (v b))
    (mk_range_le.trans_lt (S.D.short b))
  refine ⟨u,fun b C hc D hd ok => ?_⟩
  obtain ⟨t,big⟩ := ok
  obtain ⟨x,_,eq⟩ := mk_ne_zero_iff.mp (theta_regular.pos.trans_eq big.symm).ne'
  obtain ⟨z,hz,lt⟩ := hv b ⟨C,hc⟩ ⟨D,hd⟩ ⟨x,eq.symm ▸ big⟩
  exact ⟨_,hz,lt.trans (hu b _ (Set.mem_range_self _))⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open ListColumns (ListAt)
variable (S : Sheet ρ γ τ) (X : Set Label)

def original (y : Label) (b : Pt τ) : Set Label :=
  {x ∈ X | b < S.h x ∧ S.fits x y ∧ S.fits y x}

def Many (y : Label) : Prop := ∀ b, #(original S X y b) = theta

theorem many (ht : ∀ n, (T n).IsRegular) (B : Prepared W)
    {X : Set Label} (full : #X = theta) (y : Label) :
    ∃ m, ∀ n ≥ m, Many (B.S n) X y := by
  obtain ⟨A,sub,big,m,ok⟩ := uniform_start
    (D := fun x n => (B.S n).fits x y ∧ (B.S n).fits y x)
    full (fun x _ => B.checks x y)
  obtain ⟨k,hk⟩ := B.cofinal.projections big
  refine ⟨max m k,fun n hn b => ?_⟩
  obtain ⟨mn,kn⟩ := max_le_iff.mp hn
  obtain ⟨t,bt⟩ := Windows.later_point (ht n).aleph0_le b
  apply le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _))
  exact (hk n kn t).symm.trans_le (mk_le_mk_of_subset
    (fun x h => ⟨sub h.1,bt.trans_le h.2,ok n mn x h.1⟩))

theorem request (lt : τ < theta) {y : Label} (ok : Many S X y) (b : Pt τ) :
    ∃ x ∈ original S X y b, ∃ t,
      #(part S X b (S.D.stamp (cut (S.P x) b)) (S.D.stamp (cut (S.P y) b)) t) = theta := by
  let C (x) : S.D.menu b := ⟨S.D.stamp (cut (S.P x) b),S.D.listed _ _⟩
  obtain ⟨c,hc⟩ := Holes.full_fibre (ok b) C ((S.D.short b).trans lt)
  obtain ⟨t,ht⟩ := Holes.full_fibre hc S.h ((mk_ord_toType _).trans_lt lt)
  obtain ⟨x,⟨hx,xe⟩,_⟩ := mk_ne_zero_iff.mp (theta_regular.pos.trans_eq ht.symm).ne'
  refine ⟨x,hx,t,le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _)) ?_⟩
  apply ht.symm.trans_le
  apply mk_le_mk_of_subset
  rintro w ⟨⟨⟨hw,bw,_,fit⟩,we⟩,eq⟩
  have same : S.D.stamp (cut (S.P x) b) = S.D.stamp (cut (S.P w) b) :=
    congrArg Subtype.val (xe.trans we.symm)
  rw [same]
  exact ⟨⟨hw,bw,S.D.covers _,fun r hr p hp => fit r hr p (S.D.sub _ _ hp)⟩,eq⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open ListColumns (ListAt)
variable (S : Sheet ρ γ τ) (X : Set Label)
variable (F : LocalRows.Reading η τ)

def Ready (j : Pt η) (v : Pt τ → Pt τ) : Prop :=
  ∀ y, Many S X y → ∀ c ∈ (S.P y).val, ClubTests.ClosedAt v c →
    ∃ A ∈ pool S X, #A = theta ∧ ∀ x ∈ A, x ∈ X ∧ ∃ k, Pass S (F k) x y c j

theorem ready (ht : τ.IsRegular) (lt : τ < theta) (rg : ρ < γ)
    (L : LocalRows.Lands F) (j : Pt η) : ∃ v, Ready S X F j v := by
  obtain ⟨u,hu⟩ := close S X ht
  choose v farther closed visit using L u j
  refine ⟨v,fun y ok c hc good => ?_⟩
  obtain ⟨a,ac,above⟩ := (S.high y c hc).above ((S.P y).property.trans_lt rg)
  let t := max a (S.d y c)
  have tc : t < c := max_lt ac (S.below y c hc)
  have dp := good t tc
  obtain ⟨k,s,sd,okF⟩ := visit t c dp
  let b := max t s
  have bd : b < v t := max_lt (farther t) sd
  obtain ⟨x,⟨_,_,hxy,_⟩,big⟩ := request S X lt ok b
  let C := S.D.stamp (cut (S.P x) b)
  let D := S.D.stamp (cut (S.P y) b)
  have hC : C ∈ S.D.menu b := S.D.listed _ _
  have hD : D ∈ S.D.menu b := S.D.listed _ _
  obtain ⟨w,full,low⟩ := hu b C hC D hD big
  refine ⟨_,in_pool S X hC hD w,full,?_⟩
  rintro z ⟨⟨hz,bz,inc,clear⟩,eq⟩
  have zd := (eq.trans_lt low).trans (closed t b bd)
  refine ⟨hz,k,hc,okF _ ((le_max_right _ _).trans_lt bz) zd,
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt bz),zd.trans dp,?_⟩
  intro p hp pc
  have pb : p < b := (above p hp pc).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨pb.trans bz,fun r hr rp => hxy p hp r (S.D.sub _ _
      (inc (show r ∈ (cut (S.P z) b).val from ⟨hr,rp.trans pb⟩))) rp,
    fun r hr pr => clear r hr p (S.D.covers (cut (S.P y) b) ⟨hp,pb⟩) pr⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
variable (B : Prepared W) (m : ℕ)
variable (F : ∀ n, m < n → LocalRows.Reading η (T n))

def Joint (X : Set Label) (j : Pt η) (u : Rules T) : Prop :=
  ∀ n (mn : m < n) y, Many (B.S n) X y →
    ∀ p ∈ ((B.S n).P y).val, ClubTests.ClosedAt (u n) p →
    ∃ A ∈ pool (B.S n) X, #A = theta ∧
      (∀ x ∈ A, x ∈ X ∧ ∃ k, Pass (B.S n) (F n mn k) x y p j) ∧
      ∀ r (nr : n < r), Plenty (B.S r) A y →
        ∀ q ∈ ((B.S r).P y).val, ClubTests.ClosedAt (u r) q →
          ∃ x ∈ A, ∃ k, Pass (B.S r) (F r (mn.trans nr) k) x y q j

theorem clubs (E : Setting R G T) (inc : StrictMono T) (small : ∀ n, T n < theta)
    (land : ∀ n h, LocalRows.Lands (F n h)) (X : Set Label) (j : Pt η) :
    ∃ u, Joint B m F X j u := by
  have step (n) : ∃ u, ∀ h : m < n, Ready (B.S n) X (F n h) j u := by
    by_cases h : m < n
    · obtain ⟨v,hv⟩ := ready (B.S n) X (F n h) (E.ht n) (small n) (E.rg n) (land n h) j
      exact ⟨v,fun _ => hv⟩
    exact ⟨id,fun e => (h e).elim⟩
  choose v hv using step
  choose w hw using fun A => LocalRows.rules B m F E land A j
  choose a ha using fun n => High.combine (k := n+1) E.ht
    (fun r nr => (pool_size (B.S n) X (E.ht n)).trans_lt (inc nr))
    (fun A => w A.val)
  obtain ⟨b,hb⟩ := High.combine (k := 0) E.ht
    (fun r _ => mk_nat.trans_lt ((E.inf r).trans_lt ((E.rg r).trans (E.gt r)))) a
  refine ⟨fun n p => max (v n p) (b n p),fun n mn y ok p hp cp => ?_⟩
  obtain ⟨A,hA,big,passes⟩ := hv n mn y ok p hp
    (fun t ht => (max_lt_iff.mp (cp t ht)).1)
  refine ⟨A,hA,big,passes,fun r nr enough q hq cq => ?_⟩
  have cb : ClubTests.ClosedAt (b r) q := fun t ht => (max_lt_iff.mp (cq t ht)).2
  have cw := ha n r nr q (hb r (Nat.zero_le _) q cb n) ⟨A,hA⟩
  obtain ⟨x,hx,k,col,tests⟩ := hw A r (mn.trans nr) y enough q hq cw
  exact ⟨x,hx,k,hq,col,tests⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Link (T : ℕ → Cardinal.{0}) :=
  ∀ n r, Pt (T n) → Pt (T r) → Prop

def Linked (A : Region T) (Q : Link T) : Prop :=
  ∃ l, ∀ n ≥ l, ∀ p ∈ A n, ∃ a, ∀ r ≥ a, ∀ q ∈ A r, Q n r p q

def good (B : Prepared W) (u : Rules T) (y : Label) : Region T :=
  fun n => {p ∈ ((B.S n).P y).val | ClubTests.ClosedAt (u n) p}

variable (B : Prepared W) (m : ℕ)
variable (F : ∀ n, m < n → LocalRows.Reading η (T n))

def both (X : Set Label) (j : Pt η) (y : Label) : Link T :=
  fun n r p q => ∃ (mn : m < n) (nr : n < r), ∃ x ∈ X, ∃ k l,
    Pass (B.S n) (F n mn k) x y p j ∧ Pass (B.S r) (F r (mn.trans nr) l) x y q j

theorem linked (ht : ∀ n, (T n).IsRegular) {X : Set Label} (big : #X = theta)
    {j : Pt η} {u : Rules T} (joint : Joint B m F X j u) (y : Label) :
    Linked (good B u y) (both B m F X j y) := by
  obtain ⟨l,hl⟩ := many ht B big y
  refine ⟨max (m+1) l,fun n hn p hp => ?_⟩
  have mn : m < n := Nat.succ_le_iff.mp (le_of_max_le_left hn)
  obtain ⟨A,_,full,left,right⟩ :=
    joint n mn y (hl n (le_of_max_le_right hn)) p hp.1 hp.2
  obtain ⟨a,ha⟩ := plenty ht B full y
  refine ⟨max (n+1) a,fun r hr q hq => ?_⟩
  have nr : n < r := Nat.succ_le_iff.mp (le_of_max_le_left hr)
  obtain ⟨x,hx,t,pass⟩ := right r nr (ha r (le_of_max_le_right hr)) q hq.1 hq.2
  obtain ⟨mem,k,first⟩ := left x hx
  exact ⟨mn,nr,x,mem,k,t,first,pass⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

def Unbounded (A : Region T) (w : ∀ n, Pt (T n) → Pt χ) : Prop :=
  ∃ l, ∀ n ≥ l, ∀ b, ∃ p ∈ A n, b ≤ w n p

theorem pair {A S : Region T} {Q : Link T} {w : ∀ n, Pt (T n) → Pt χ}
    {F : LocalRows.Reading η χ} (read : LabelTest.Reads F)
    (reg : χ.IsRegular) (unc : ℵ₀ < χ) (links : Linked S Q)
    (sub : ∀ n, A n ⊆ S n) (big : Unbounded A w) (i : Pt η) :
    ∃ n r, ∃ p ∈ A n, ∃ q ∈ A r, Q n r p q ∧ ∃ k, F k (w r q) (w n p) = i := by
  obtain ⟨l,hl⟩ := links
  obtain ⟨d,hd⟩ := big
  let n := max l d
  choose p hp ge using hd n (le_max_right _ _)
  choose a ha using fun b => hl n (le_max_left _ _) (p b) (sub _ (hp b))
  obtain ⟨z,hz⟩ := LabelTest.repeated reg (mk_nat.trans_lt unc) a
  choose t high eq using hz
  let r := max d (a z)
  let s (b) := w n (p (t b))
  obtain ⟨e,he⟩ := read s i
  obtain ⟨v,ev⟩ := Windows.later_point reg.aleph0_le e
  obtain ⟨q,hq,vq⟩ := hd r (le_max_left _ _) v
  obtain ⟨b,_,hits⟩ := he (fun _ => w r q) (fun _ => ev.trans_le vq)
  have lt : a (t b) ≤ r := (eq b).trans_le (le_max_right _ _)
  exact ⟨n,r,p (t b),hp _,q,hq,ha _ r lt q (sub r hq),
    hits (s b) ((high b).le.trans (ge _)) le_rfl 0⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open LabelTest
variable {A : Region T}
variable (H : ∀ n, Degrees χ (T n)) (C : ∀ n, LabelTest.Bands (A n))

def eligible (S : Region T) (d : VectorOn T) : Region T :=
  fun n => {p ∈ S n | d n ∈ At (A n) (C n).l p}

theorem indices {u : Rules T} {d : VectorOn T} {δ y : Label}
    (B : Prepared W) (inf : ℵ₀ ≤ χ) (dy : δ < y)
    (points : LabelTest.Rich W u δ d)
    (active : ∃ l, ∀ n ≥ l, d n ∈ A n ∧ Depth (d n) χ) :
    Unbounded (eligible C (good B u y) d) (fun n => (H n).index (d n)) := by
  obtain ⟨l,hl⟩ := active
  let S := eligible C (good B u y) d
  let hit (n : ℕ) (b : Pt χ) := ∃ p ∈ S n, b ≤ (H n).index (d n) p
  obtain ⟨a⟩ := pt_nonempty inf
  have pick (n) : ∃ b, (∀ c, hit n c) ∨ ¬ hit n b := by
    by_cases h : ∀ c, hit n c
    · exact ⟨a,.inl h⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact ⟨b,.inr hb⟩
  choose b hb using pick
  let g (n) := max ((C n).l (d n)) ((H n).step (d n) (b n))
  have low : Below g d := ⟨l,fun n hn => max_lt ((C n).below _ (hl n hn).1)
    ((H n).low _ (hl n hn).2 _)⟩
  obtain ⟨t,td,k,hk⟩ := points g low
  obtain ⟨m,hm⟩ := B.ready t y (td.trans dy)
  refine ⟨max l (max k m),fun n hn => (hb n).resolve_right (not_not.mpr ?_)⟩
  obtain ⟨ln,kn,mn⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hn)
  obtain ⟨p,hp,cl,lo,up⟩ := hk n kn
  obtain ⟨cut,above⟩ := max_lt_iff.mp lo
  exact ⟨p,⟨⟨hm n mn hp,cl⟩,(hl n ln).1,cut,up⟩,le_of_not_gt fun h =>
    above.asymm ((H n).up _ (hl n ln).2 _ up _ h.le)⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open LabelTest
variable {A : Region T}
variable (H : ∀ n, Degrees χ (T n)) (C : ∀ n, LabelTest.Bands (A n))

def offer (F : LocalRows.Reading η χ)
    (n r : ℕ) (p : Pt (T n)) (q : Pt (T r)) : Set (Pt η) :=
  ⋃ a : At (A n) (C n).l p, ⋃ b : At (A r) (C r).l q,
    Set.range fun k => F k ((H r).index b.val q) ((H n).index a.val p)

theorem few (F : LocalRows.Reading η χ)
    (n r : ℕ) (p : Pt (T n)) (q : Pt (T r)) :
    #(offer H C F n r p q) ≤ ℵ₀ :=
  bounded_union le_rfl ((C n).few p).le _ (fun _ =>
    bounded_union le_rfl ((C r).few q).le _ (fun _ => mk_range_le.trans_eq mk_nat))

theorem read {u : Rules T} {d : VectorOn T} {δ y : Label}
    {F : LocalRows.Reading η χ} {Q : Link T}
    (B : Prepared W) (reg : χ.IsRegular) (unc : ℵ₀ < χ)
    (reads : Reads F) (dy : δ < y) (points : LabelTest.Rich W u δ d)
    (active : ∃ l, ∀ n ≥ l, d n ∈ A n ∧ Depth (d n) χ)
    (links : Linked (good B u y) Q) (i : Pt η) :
    ∃ n r p q, Q n r p q ∧ i ∈ offer H C F n r p q := by
  have sub (n) : eligible C (good B u y) d n ⊆ good B u y n := fun _ h => h.1
  obtain ⟨n,r,p,hp,q,hq,both,k,hk⟩ :=
    pair reads reg unc links sub (indices H C B reg.aleph0_le dy points active) i
  exact ⟨n,r,p,q,both,Set.mem_iUnion.mpr ⟨⟨d n,hp.2⟩,
    Set.mem_iUnion.mpr ⟨⟨d r,hq.2⟩,k,hk⟩⟩⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Offers (η : Cardinal.{0}) (T : ℕ → Cardinal.{0}) :=
  Label → ∀ n r, Pt (T n) → Pt (T r) → Set (Pt η)

def Cheap (O : Offers η T) : Prop :=
  ∀ y n r p q, #(O y n r p q) ≤ ℵ₀

def Covers (B : Prepared W) (D : LabelTest.Lists size) (L : Roster)
    (c : Rules T → Label → Label) (s : ℕ) (O : Offers η T) : Prop :=
  ∀ u y, ∀ z ∈ L.earlier s y, ∀ δ ∈ D.points z s,
    δ < y → ClubTests.ClosedAt (c u) δ →
    ∀ Q, Linked (good B u y) Q → ∀ i, ∃ n r p q, Q n r p q ∧ i ∈ O y n r p q

theorem assemble (B : Prepared W) (D : LabelTest.Lists size) (L : Roster)
    {c : Rules T → Label → Label} (s : ℕ)
    (valid : ∀ δ, Order.cof (Set.Iio δ) = size s →
      ∃ d : VectorOn T, (∃ m, ∀ n ≥ m, Depth (d n) (size s)) ∧
        ∀ u, ClubTests.ClosedAt (c u) δ → LabelTest.Rich W u δ d)
    {F : LocalRows.Reading η (size s)} (reads : LabelTest.Reads F) :
    ∃ O : Offers η T, Cheap O ∧ Covers B D L c s O := by
  classical
  choose d deep high using valid
  let P (y : Label) := ⋃ z : L.earlier s y, D.points z.val s
  have sm (y) : #(P y) ≤ size s :=
    bounded_union (uncountable s).le ((L.small s y).trans (level_mono (Nat.le_add_right _ _)))
      _ (fun z => D.size _ _)
  let Z (y) := {δ ∈ P y | Order.cof (Set.Iio δ) = size s}
  let w (y) (n) (z : Z y) := d z.val z.property.2 n
  let A (y) (n) := {p ∈ Set.range (w y n) | Depth p (size s)}
  have small (y n) : #(A y n) ≤ size s :=
    (mk_le_mk_of_subset (Set.sep_subset _ _)).trans (mk_range_le.trans
      ((mk_le_mk_of_subset (Set.sep_subset _ _)).trans (sm y)))
  let C (y n) := Classical.choice (LabelTest.bands (regular s) (small y n) (fun _ h => h.2))
  let H (n) := Classical.choice (LabelTest.degrees (τ := T n) (regular s))
  refine ⟨fun y => offer H (C y) F,fun y => few H (C y) F,
    fun u y z hz δ hd dy cl Q link i => ?_⟩
  have eq := D.cofinality _ _ _ hd
  have mem : δ ∈ P y := Set.mem_iUnion.mpr ⟨⟨z,hz⟩,hd⟩
  apply read H (C y) B (regular s) (uncountable s) reads dy (high δ eq u cl) _ link i
  obtain ⟨m,hm⟩ := deep δ eq
  exact ⟨m,fun n hn => ⟨⟨⟨⟨δ,mem,eq⟩,rfl⟩,hm n hn⟩,hm n hn⟩⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Select (η : Cardinal.{0}) (T : ℕ → Cardinal.{0}) :=
  ℕ → Label → ∀ n r, Pt (T n) → Pt (T r) → Pt η

theorem number (inf : ℵ₀ ≤ η) (O : ℕ → Offers η T) (small : ∀ s, Cheap (O s)) :
    ∃ I : Select η T, ∀ s y n r p q, ∀ i ∈ O s y n r p q, ∃ a, I a y n r p q = i := by
  have sm (y n r p q) : #(⋃ s, O s y n r p q) ≤ ℵ₀ :=
    bounded_union le_rfl mk_nat.le _ (fun s => small s y n r p q)
  choose f hf using fun y n r p q => LabelTest.list inf (sm y n r p q)
  exact ⟨fun a y n r p q => f y n r p q a,fun s y n r p q i hi =>
    hf y n r p q i (Set.mem_iUnion.mpr ⟨s,hi⟩)⟩

def Complete (B : Prepared W) (I : Select η T) : Prop :=
  ∀ (u : Rules T) (Y : Set Label), #Y = theta → ∀ Q : Label → Link T,
    (∀ y ∈ Y, Linked (good B u y) (Q y)) →
    ∀ i, ∃ y ∈ Y, ∃ n r p q, Q y n r p q ∧ ∃ a, I a y n r p q = i

theorem select {B : Prepared W} {D : LabelTest.Lists size} {L : Roster}
    {c : Rules T → Label → Label} (inf : ℵ₀ ≤ η) (pred : LabelTest.Predict D)
    (ok : ∃ l, ∀ s ≥ l, ∃ O : Offers η T, Cheap O ∧ Covers B D L c s O) :
    ∃ I : Select η T, Complete B I := by
  obtain ⟨l,hl⟩ := ok
  have step (s) : ∃ O : Offers η T, Cheap O ∧ (l ≤ s → Covers B D L c s O) := by
    by_cases h : l ≤ s
    · obtain ⟨O,sm,cov⟩ := hl s h
      exact ⟨O,sm,fun _ => cov⟩
    exact ⟨fun _ _ _ _ _ => ∅,by simp [Cheap],fun e => (h e).elim⟩
  choose O sm cov using step
  obtain ⟨I,hI⟩ := number inf O sm
  refine ⟨I,fun u Y big Q links i => ?_⟩
  obtain ⟨y,hy,s,ls,z,hz,δ,hd,dy,cl⟩ := available pred L (c u) big l
  obtain ⟨n,r,p,q,h,hit⟩ := cov s ls u y z hz δ hd dy cl (Q y) (links y hy) i
  exact ⟨y,hy,n,r,p,q,h,hI s y n r p q i hit⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

theorem menus (E : Setting R G T) (hc : 𝔠 < mu)
    {f : Label → VectorOn T} (inc : LabelTest.Rising f)
    (cof : TailCofinal f) (hw : Guesses W) (B : Prepared W) (m : ℕ) :
    ∃ I : Select (size m) T, Complete B I := by
  obtain ⟨D,pred⟩ := guess
  obtain ⟨L,_⟩ := roster_exists
  choose c spec using LabelTest.rich E cof hw
  refine select (B := B) (L := L) (c := c) (regular m).aleph0_le pred ?_
  obtain ⟨k,hk⟩ := exists_level hc
  refine ⟨max (m+1) k,fun s hs => ?_⟩
  obtain ⟨ms,ks⟩ := max_le_iff.mp hs
  obtain ⟨F,hF⟩ := LabelTest.readings (J := id) strictMono_id (Nat.succ_le_iff.mp ms)
  refine assemble B D L s ?_ hF
  intro δ eq
  have le : 𝔠 ≤ level (s+1) := hk.trans (level_mono (ks.trans (Nat.le_succ _)))
  obtain ⟨d,hd⟩ := LabelTest.limits le (Nat.succ_pos _) inc eq
  exact ⟨d,hd.deep,fun u cl => spec u cl hd⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
variable (B : Prepared W) (m : ℕ)
variable (F : ∀ n, m < n → LocalRows.Reading η (T n))
variable (I : Select η T) (v : Label → Pt η)

def family (n r : ℕ) (mn : m < n) (nr : n < r) (a k l : ℕ) : Graphs Label :=
  graph (B.S n) (B.S r) (F n mn k) (F r (mn.trans nr) l)
    (fun y => I a y n r) v

theorem hit (E : Setting R G T) (inc : StrictMono T) (small : ∀ n, T n < theta)
    (land : ∀ n h, LocalRows.Lands (F n h)) (complete : Complete B I)
    {X : Set Label} {i j : Pt η} (ji : j < i)
    (hi : #(sectionAt X v i) = theta) (hj : #(sectionAt X v j) = theta) :
    ∃ n r, ∃ (mn : m < n) (nr : n < r), ∃ a k l, ¬ (family B m F I v n r mn nr a k l).Free X := by
  obtain ⟨u,hu⟩ := clubs B m F E inc small land (sectionAt X v i) j
  have all := linked B m F E.ht hi hu
  obtain ⟨y,⟨hy,vy⟩,n,r,p,q,⟨mn,nr,x,⟨hx,vx⟩,k,l,hp,hq⟩,a,eq⟩ :=
    complete u _ hj (both B m F (sectionAt X v i) j) (fun y _ => all y) i
  refine ⟨n,r,mn,nr,a,k,l,fun free => free x hx y hy 0 (.inl ?_)⟩
  change v y = j at vy
  change v x = i at vx
  exact ⟨vy.trans_lt (ji.trans_eq vx.symm),p,q,vy.symm ▸ hp,vy.symm ▸ hq,eq.trans vx.symm⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

theorem negative (hj : StrictMono J) (E : Setting (Lower J) (Middle J) (Upper J))
    (hc : 𝔠 < mu) : ¬ CardinalCountableColorRamsey theta := by
  intro hp
  obtain ⟨f,inc,cof⟩ := LabelTest.strict E.ht E.hf
  obtain ⟨W,hw⟩ := High.guesses E.ht E.inf (fun n => level_succ (J n)) E.gt cof
  obtain ⟨B⟩ := prepare E W
  have ok (m) : ∃ I : Select (Upper J m) (Upper J), Complete B I :=
    menus E hc inc cof hw B (J m)
  choose I goodI using ok
  have existsF (m n) (h : m < n) :
      ∃ F : LocalRows.Reading (Upper J m) (Upper J n), LocalRows.Lands F :=
    LocalRows.at_level hj h
  choose F lands using existsF
  let v (m) (x : Label) := E.f x m
  let K := {t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) // t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2}
  let _ : Nonempty K := ⟨⟨((0,1,2),(0,0,0)),Nat.zero_lt_one,Nat.lt_succ_self _⟩⟩
  let graphs (t : K) :=
    family B t.val.1.1 (F t.val.1.1) (I t.val.1.1) (v t.val.1.1) t.val.1.2.1 t.val.1.2.2
      t.property.1 t.property.2 t.val.2.1 t.val.2.2.1 t.val.2.2.2
  obtain ⟨X,big,free⟩ := Paint.common hp graphs
  obtain ⟨m,hm⟩ := E.hf.projections big
  have sm : ∀ n, Upper J n < theta := fun _ => (level_lt_mu _).trans mu_lt_theta
  have rows := High.higher (sm m) (hm m le_rfl)
  obtain ⟨b⟩ := pt_nonempty (E.ht m).aleph0_le
  obtain ⟨j,_,hY⟩ := rows b
  obtain ⟨a,ja⟩ := Windows.later_point (E.ht m).aleph0_le j
  obtain ⟨i,ai,hX⟩ := rows a
  obtain ⟨n,r,mn,nr,d,k,l,bad⟩ := hit B m (F m) (I m) (v m) E (increasing hj)
    sm (lands m) (goodI m) (ja.trans_le ai) hX hY
  exact bad (free ⟨((m,n,r),(d,k,l)),mn,nr⟩)

end Erdos1168.TwoLevels
end

open Cardinal Ordinal SimpleGraph Erdos1168.Base

namespace Erdos1168

theorem erdos_1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1)) := by
  apply transfer_negative
  intro hp
  have hc := continuum_small hp
  rw [mk_set,mk_nat,two_power_aleph0] at hc
  obtain ⟨B,h,_⟩ := all_factors (hc.trans mu_lt_theta)
  obtain ⟨J,hj,off,onB⟩ := High.sequence h hp
  obtain ⟨E⟩ := High.setting h hj off onB
  exact TwoLevels.negative hj E hc hp

end Erdos1168

end OMA.P_Erdos1168_erdos_1168

theorem OMA.solution : type_of% @Erdos1168.erdos_1168 :=
  OMA.P_Erdos1168_erdos_1168.Erdos1168.erdos_1168
