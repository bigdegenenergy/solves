import OMAStatements.S_mo_306379_c2

open OMA.S_mo_306379_c2
open scoped BigOperators

private theorem monoGraph {V E : Type} {ends : E → V × V} {A B : Finset E}
    (h : A ⊆ B) : spanningSubgraph ends A ≤ spanningSubgraph ends B := by
  intro x y hxy
  rcases hxy with ⟨hne, ⟨e, he, heq⟩ | ⟨e, he, heq⟩⟩
  · exact ⟨hne, Or.inl ⟨e, h he, heq⟩⟩
  · exact ⟨hne, Or.inr ⟨e, h he, heq⟩⟩

private theorem componentBound {V E : Type} [Fintype V] (ends : E → V × V)
    (A : Finset E) : numComponents ends A ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ Quot.mk_surjective

private theorem componentMono {V E : Type} {ends : E → V × V} {A B : Finset E}
    (h : A ⊆ B) [Finite V] : numComponents ends B ≤ numComponents ends A := by
  exact Nat.card_le_card_of_surjective _ (SimpleGraph.ConnectedComponent.surjective_map_ofLE (monoGraph h))

private theorem cardOne {V E : Type} [Fintype V] [Nonempty V] (ends : E → V × V)
    (A : Finset E) : numComponents ends A = 1 ↔ (spanningSubgraph ends A).Connected := by
  rw [numComponents, Nat.card_eq_one_iff_unique, SimpleGraph.connected_iff]
  exact ⟨fun ⟨h, _⟩ => ⟨fun _ _ => SimpleGraph.ConnectedComponent.exact (h.elim _ _), inferInstance⟩,
    fun h => ⟨h.1.subsingleton_connectedComponent, inferInstance⟩⟩

private theorem fRelation {V E : Type} [Fintype V] [Fintype E] (ends : E → V × V)
    (z : ℤ) : polyF ends z 2 = factorH ends (z + 1) 2 * tutte ends (z + 1) 2 := by
  classical
  simp only [polyF, factorH, tutte, show (2 : ℤ) - 1 = 1 by norm_num,
    one_pow, mul_one, add_sub_cancel_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [← pow_add]
  congr 1
  have hu := componentBound ends (Finset.univ : Finset E)
  have ha := componentBound ends A
  have hm := componentMono (ends := ends) (Finset.subset_univ A)
  unfold rank
  omega

private theorem fLinear {V E : Type} [Fintype V] [Fintype E] [Nonempty V]
    (ends : E → V × V) (z : ℤ) :
    z ^ 2 ∣ polyF ends z 2 - (numConnectedSpanning ends : ℤ) * z := by
  classical
  let S := (Finset.univ : Finset (Finset E)).filter fun A => (spanningSubgraph ends A).Connected
  have hcard : S.card = numConnectedSpanning ends := by
    rw [numConnectedSpanning, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : ∑ A : Finset E, (if (spanningSubgraph ends A).Connected then z else 0) =
      (numConnectedSpanning ends : ℤ) * z := by
    rw [← Finset.sum_filter]
    simp [← hcard, S, nsmul_eq_mul]
  rw [← hsum]
  simp only [polyF, show (2 : ℤ) - 1 = 1 by norm_num, one_pow, mul_one, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro A _
  by_cases hc : (spanningSubgraph ends A).Connected
  · simp [hc, (cardOne ends A).2 hc]
  · rw [if_neg hc, sub_zero]
    apply pow_dvd_pow
    have hp : 0 < numComponents ends A := Nat.card_pos
    have hn : numComponents ends A ≠ 1 := fun h => hc ((cardOne ends A).1 h)
    omega

private theorem parityTutte {V E : Type} [Fintype V] [Fintype E]
    (ends : E → V × V) (hc : (spanningSubgraph ends Finset.univ).Connected) :
    (numConnectedSpanning ends : ℤ) % 2 = tutte ends 3 2 % 2 := by
  letI : Nonempty V := hc.nonempty
  have hd := fLinear ends 2
  rw [fRelation, factorH, (cardOne ends Finset.univ).2 hc] at hd
  norm_num at hd
  obtain ⟨k, hk⟩ := hd
  omega

private theorem countAsSum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Nat.card { x // P x } : ZMod 2) = ∑ x : α, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.sum_boole]

private theorem binaryPow (n : ℕ) : (2 : ZMod 2) ^ n = if n = 0 then 1 else 0 := by
  have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  cases n <;> simp [pow_succ, h]

private theorem rootColorCount {V E : Type} [Fintype V] (ends : E → V × V)
    (A : Finset E) (r : V) :
    Nat.card { f : { f : V → Bool // f r = false } //
      ∀ e ∈ A, f.1 (ends e).1 = f.1 (ends e).2 } = 2 ^ (numComponents ends A - 1) := by
  classical
  let G := spanningSubgraph ends A
  let c := G.connectedComponentMk r
  let C := { d : G.ConnectedComponent // d ≠ c }
  let liftColor (f : V → Bool) (hf : ∀ e ∈ A, f (ends e).1 = f (ends e).2) :
      G.ConnectedComponent → Bool := Quot.lift f fun x y h => by
    change G.Reachable x y at h
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | @cons a b _ adj p ih =>
      apply Eq.trans _ ih
      rcases adj with ⟨_, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
      · simpa [h] using hf e he
      · simpa [h] using (hf e he).symm
  let extend (f : C → Bool) (d : G.ConnectedComponent) : Bool :=
    if h : d ≠ c then f ⟨d, h⟩ else false
  let eqv : { f : { f : V → Bool // f r = false } //
      ∀ e ∈ A, f.1 (ends e).1 = f.1 (ends e).2 } ≃ (C → Bool) :=
    { toFun := fun f d => liftColor f.1.1 f.2 d.1
      invFun := fun f => ⟨⟨fun x => extend f (G.connectedComponentMk x), by simp [extend, c]⟩,
        fun e he => by
          apply congrArg (extend f)
          by_cases h : (ends e).1 = (ends e).2
          · rw [h]
          · exact SimpleGraph.ConnectedComponent.sound
              (SimpleGraph.Adj.reachable ⟨h, Or.inl ⟨e, he, Prod.eta _⟩⟩)⟩
      left_inv := fun f => by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change extend (fun d => liftColor f.1.1 f.2 d.1) (G.connectedComponentMk x) = f.1.1 x
        by_cases h : G.connectedComponentMk x ≠ c
        · rw [show extend (fun d => liftColor f.1.1 f.2 d.1) (G.connectedComponentMk x) =
              liftColor f.1.1 f.2 (G.connectedComponentMk x) by simp [extend, h]]
          rfl
        · have hx : liftColor f.1.1 f.2 (G.connectedComponentMk x) =
              liftColor f.1.1 f.2 c := congrArg _ (not_ne_iff.mp h)
          rw [show extend (fun d => liftColor f.1.1 f.2 d.1) (G.connectedComponentMk x) =
            false by exact dif_neg h]
          change f.1.1 x = f.1.1 r at hx
          exact (hx.trans f.1.2).symm
      right_inv := fun f => funext fun d => by
        obtain ⟨d, hd⟩ := d
        induction d using SimpleGraph.ConnectedComponent.ind with
        | h x =>
          change extend f (G.connectedComponentMk x) = f ⟨G.connectedComponentMk x, hd⟩
          simp [extend, hd] }
  letI := Fintype.ofFinite G.ConnectedComponent
  have hC : Nat.card C = numComponents ends A - 1 := by
    unfold C numComponents
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Nat.card_eq_fintype_card]
  rw [Nat.card_congr eqv, Nat.card_fun, hC, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem boolNeighbor (a b c d : Bool) (hab : a = b) (hac : a ≠ c) (hbd : b ≠ d) :
    c = d := by
  subst b
  cases a <;> cases c <;> cases d <;> simp_all

private theorem properRootSubsingleton {V E : Type} (ends : E → V × V) [Fintype E]
    (hc : (spanningSubgraph ends Finset.univ).Connected) (r : V) :
    Subsingleton { f : { f : V → Bool // f r = false } //
      ∀ e, f.1 (ends e).1 ≠ f.1 (ends e).2 } := by
  constructor
  intro f g
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have reach := (SimpleGraph.reachable_iff_reflTransGen r x).mp (hc r x)
  induction reach with
  | refl => exact f.1.2.trans g.1.2.symm
  | @tail a b _ adj ih =>
    have hEq : f.1.1 a = g.1.1 a := by first | exact ih | exact ih f g
    rcases adj with ⟨_, ⟨e, _, he⟩ | ⟨e, _, he⟩⟩
    · have hf : f.1.1 a ≠ f.1.1 b := by simpa [he] using f.2 e
      have hg : g.1.1 a ≠ g.1.1 b := by simpa [he] using g.2 e
      exact boolNeighbor _ _ _ _ hEq hf hg
    · have hf : f.1.1 a ≠ f.1.1 b := by simpa [he] using (f.2 e).symm
      have hg : g.1.1 a ≠ g.1.1 b := by simpa [he] using (g.2 e).symm
      exact boolNeighbor _ _ _ _ hEq hf hg

private theorem parityCriterion {V E : Type} [Fintype V] [Fintype E] (ends : E → V × V) :
    numConnectedSpanning ends % 2 = 1 ↔
      (spanningSubgraph ends Finset.univ).Connected ∧ IsBipartite ends := by
  classical
  by_cases hc : (spanningSubgraph ends Finset.univ).Connected
  swap
  · haveI : IsEmpty {A : Finset E // (spanningSubgraph ends A).Connected} :=
      ⟨fun A => hc (A.2.mono (monoGraph (Finset.subset_univ A.1)))⟩
    simp [numConnectedSpanning, hc]
  letI : Nonempty V := hc.nonempty
  obtain ⟨r⟩ := hc.nonempty
  let Rooted := { f : V → Bool // f r = false }
  let M (f : Rooted) := (Finset.univ : Finset E).filter fun e => f.1 (ends e).1 = f.1 (ends e).2
  let Proper (f : Rooted) := ∀ e, f.1 (ends e).1 ≠ f.1 (ends e).2
  letI : Fintype Rooted := inferInstanceAs (Fintype { f : V → Bool // f r = false })
  have hcount : (numConnectedSpanning ends : ZMod 2) = (Nat.card { f // Proper f } : ZMod 2) := by
    unfold numConnectedSpanning
    rw [countAsSum, countAsSum]
    calc
      (∑ A : Finset E, if (spanningSubgraph ends A).Connected then (1 : ZMod 2) else 0) =
          ∑ A : Finset E, ∑ f : Rooted, if A ⊆ M f then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        have heq (f : Rooted) : A ⊆ M f ↔ ∀ e ∈ A, f.1 (ends e).1 = f.1 (ends e).2 := by
          simp [M, Finset.subset_iff]
        have hs : (∑ f : Rooted, if A ⊆ M f then (1 : ZMod 2) else 0) =
            (Nat.card { f : Rooted // ∀ e ∈ A, f.1 (ends e).1 = f.1 (ends e).2 } : ZMod 2) := by
          rw [countAsSum]
          exact Finset.sum_congr rfl fun f _ => if_congr (heq f) rfl rfl
        rw [hs, rootColorCount, Nat.cast_pow, Nat.cast_ofNat, binaryPow]
        have hp : 0 < numComponents ends A := Nat.card_pos
        simp only [show numComponents ends A - 1 = 0 ↔ numComponents ends A = 1 by omega, cardOne]
      _ = ∑ f : Rooted, ∑ A : Finset E, if A ⊆ M f then 1 else 0 := Finset.sum_comm
      _ = ∑ f : Rooted, if Proper f then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        rw [← Finset.sum_filter, show (Finset.univ.filter fun A => A ⊆ M f) =
          (M f).powerset by ext A; simp]
        all_goals
          simp [Proper, M, Finset.card_eq_zero, Finset.filter_eq_empty_iff, binaryPow,
            nsmul_eq_mul, Finset.card_powerset]
  rw [and_iff_right hc]
  change numConnectedSpanning ends % 2 = 1 % 2 ↔ _
  rw [← ZMod.natCast_eq_natCast_iff', hcount]
  change (Nat.card { f // Proper f } : ZMod 2) = (1 : ZMod 2) ↔ IsBipartite ends
  haveI : Subsingleton { f // Proper f } := properRootSubsingleton ends hc r
  have hp : IsBipartite ends ↔ Nonempty { f // Proper f } := by
    constructor
    · rintro ⟨f, hf⟩
      cases hr : f r with
      | false => exact ⟨⟨⟨f, hr⟩, hf⟩⟩
      | true =>
        exact ⟨⟨⟨fun x => !(f x), by simp [hr]⟩,
          fun e h => hf e (Bool.not_injective h)⟩⟩
    · rintro ⟨f⟩
      exact ⟨f.1.1, f.2⟩
  rw [hp]
  by_cases hn : Nonempty { f // Proper f }
  · have hcard : Nat.card { f // Proper f } = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, hn⟩
    rw [hcard]
    simp [hn]
  · letI := not_nonempty_iff.mp hn
    simp [hn]

theorem OMA.solution : type_of% @OMA.S_mo_306379_c2.main := by
  classical
  intro V E _ _ ends
  exact ⟨fRelation ends, fun h => @fLinear V E _ _ h ends, parityTutte ends, parityCriterion ends⟩
