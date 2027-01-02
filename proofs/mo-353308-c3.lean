import OMAStatements.S_mo_353308_c3

/-!
Proof of `OMA.S_mo_353308_c3.main` (which reuses the `isoRel` and `Unlabelled`
quotient setup of `mo-353308-c2` and supplies the missing Pólya cycle-index
formula, Möbius-inverted Euler transform, and exponential generating function
identity for connected unlabeled simple graphs of bounded maximum degree).
-/

namespace OMA.P_mo_353308_c3

open OMA.S_mo_353308_c3 SimpleGraph
open Classical

/-! Part 1A: Burnside's lemma on graphs with maxDegree ≤ D -/

abbrev GraphsLe (n D : ℕ) := {G : SimpleGraph (Fin n) // G.maxDegree ≤ D}

lemma comap_maxDegree_eq {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph W) :
    (G.comap e).maxDegree = G.maxDegree := by
  have hdeg : ∀ v : V, (G.comap e).degree v = G.degree (e v) := by
    intro v
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
    · intro w₁ _ w₂ _ h; exact e.injective h
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨e.symm w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa using hw),
        e.apply_symm_apply w⟩
  exact le_antisymm
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => by
      have h1 := G.degree_le_maxDegree (e v)
      have h2 := hdeg v
      omega)
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun w => by
      have h1 := (G.comap e).degree_le_maxDegree (e.symm w)
      have h2 := hdeg (e.symm w)
      rw [e.apply_symm_apply] at h2
      omega)

noncomputable def permuteLe {n D : ℕ} (p : Equiv.Perm (Fin n)) (G : GraphsLe n D) : GraphsLe n D :=
  ⟨G.val.comap p.symm, by
    have h := comap_maxDegree_eq p.symm G.val
    exact h.le.trans G.property⟩

noncomputable instance instMulActionGraphsLe {n D : ℕ} :
    MulAction (Equiv.Perm (Fin n)) (GraphsLe n D) where
  smul := permuteLe
  one_smul G := by apply Subtype.ext; rfl
  mul_smul p q G := by apply Subtype.ext; rfl

lemma out_maxDegree_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Quotient.mk (isoRel n) G).out.maxDegree = G.maxDegree := by
  obtain ⟨f⟩ : Nonempty ((Quotient.mk (isoRel n) G).out ≃g G) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (isoRel n) G))
  exact f.maxDegree_eq

noncomputable def orbitEquivUnlabelledLe (n D : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (GraphsLe n D) ≃
      {q : Unlabelled n // q.out.maxDegree ≤ D} where
  toFun := Quotient.lift
    (fun G : GraphsLe n D =>
      ⟨Quotient.mk (isoRel n) G.val, by rw [out_maxDegree_eq]; exact G.property⟩)
    (by
      intro G H h
      apply Subtype.ext
      rcases h with ⟨p, hp⟩
      apply Quotient.sound
      have hp' : H.val.comap p.symm = G.val := congrArg Subtype.val hp
      exact ⟨(by rw [← hp']; exact SimpleGraph.Iso.comap p.symm H.val : G.val ≃g H.val)⟩)
  invFun := fun ⟨q, hq⟩ => Quotient.mk _ ⟨q.out, hq⟩
  left_inv := by
    intro x
    refine Quotient.inductionOn' x fun G => ?_
    apply Quotient.sound
    obtain ⟨f⟩ : Nonempty ((Quotient.mk (isoRel n) G.val).out ≃g G.val) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (isoRel n) G.val))
    refine ⟨f.toEquiv.symm, Subtype.ext ?_⟩
    ext u v
    change G.val.Adj (f u) (f v) ↔ (Quotient.mk (isoRel n) G.val).out.Adj u v
    exact f.map_rel_iff
  right_inv := by
    rintro ⟨q, hq⟩
    apply Subtype.ext
    exact Quotient.out_eq q

noncomputable def fixedLeOn {V : Type*} [Fintype V] (D : ℕ) (σ : Equiv.Perm V) : ℕ :=
  Nat.card {G : SimpleGraph V //
    G.maxDegree ≤ D ∧ ∀ u v, G.Adj u v ↔ G.Adj (σ u) (σ v)}

lemma card_fixedBy_eq_fixedLeOn {n D : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (GraphsLe n D) σ) = fixedLeOn D σ := by
  have iffFixed (G : GraphsLe n D) :
      σ • G = G ↔ ∀ u v, G.val.Adj u v ↔ G.val.Adj (σ u) (σ v) := by
    constructor
    · intro h u v
      have e := congrArg (fun H : GraphsLe n D => H.val.Adj (σ u) (σ v)) h
      change (G.val.Adj (σ.symm (σ u)) (σ.symm (σ v))) = G.val.Adj (σ u) (σ v) at e
      simpa using Iff.of_eq e
    · intro h
      apply Subtype.ext
      ext u v
      change G.val.Adj (σ.symm u) (σ.symm v) ↔ G.val.Adj u v
      simpa using h (σ.symm u) (σ.symm v)
  let e : MulAction.fixedBy (GraphsLe n D) σ ≃
      {G : SimpleGraph (Fin n) // G.maxDegree ≤ D ∧ ∀ u v, G.Adj u v ↔ G.Adj (σ u) (σ v)} :=
    { toFun := fun ⟨G, h⟩ => ⟨G.val, G.property, (iffFixed G).mp h⟩
      invFun := fun ⟨G, h⟩ => ⟨⟨G, h.1⟩, (iffFixed _).mpr h.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

lemma burnside_allLe (n D : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), fixedLeOn D σ) =
      Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} * n.factorial := by
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (GraphsLe n D)
  simp_rw [← Nat.card_eq_fintype_card, card_fixedBy_eq_fixedLeOn] at h
  rw [Nat.card_congr (orbitEquivUnlabelledLe n D)] at h
  have hg : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hg] at h
  exact h

lemma fixedLeOn_permCongr {V W : Type*} [Fintype V] [Fintype W] (D : ℕ)
    (e : V ≃ W) (σ : Equiv.Perm V) :
    fixedLeOn D (e.permCongr σ) = fixedLeOn D σ := by
  unfold fixedLeOn
  refine Nat.card_congr
    { toFun := fun ⟨G, hG⟩ => ⟨G.comap e, (comap_maxDegree_eq e G).le.trans hG.1, by
        intro u v
        change G.Adj (e u) (e v) ↔ G.Adj (e (σ u)) (e (σ v))
        simpa [Equiv.permCongr_apply] using hG.2 (e u) (e v)⟩
      invFun := fun ⟨G, hG⟩ => ⟨G.comap e.symm, (comap_maxDegree_eq e.symm G).le.trans hG.1, by
        intro u v
        change G.Adj (e.symm u) (e.symm v) ↔
          G.Adj (e.symm ((e.permCongr σ) u)) (e.symm ((e.permCongr σ) v))
        simpa [Equiv.permCongr_apply] using hG.2 (e.symm u) (e.symm v)⟩
      left_inv := fun ⟨G, _⟩ => by apply Subtype.ext; ext u v; simp
      right_inv := fun ⟨G, _⟩ => by apply Subtype.ext; ext u v; simp }

lemma fixedLeOn_conj {n D : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : IsConj σ τ) :
    fixedLeOn D σ = fixedLeOn D τ := by
  rw [isConj_iff] at h
  rcases h with ⟨g, rfl⟩
  have h1 : g * σ * g⁻¹ = g.permCongr σ := by
    ext x
    simp [Equiv.Perm.mul_apply]
  rw [h1, fixedLeOn_permCongr]

/-! Part 1B: Partition class cardinality and centralizerSize -/

def permPart {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition where
  parts := σ.partition.parts
  parts_sum := by simpa using σ.partition.parts_sum
  parts_pos := σ.partition.parts_pos

lemma partition_parts_decomp {n : ℕ} (p : n.Partition) :
    p.parts = p.parts.filter (2 ≤ ·) +
      Multiset.replicate (n - (p.parts.filter (2 ≤ ·)).sum) 1 := by
  have hsplit : p.parts = p.parts.filter (2 ≤ ·) + p.parts.filter (fun x => ¬ 2 ≤ x) :=
    (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
  have hones : p.parts.filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate (p.parts.filter (fun x => ¬ 2 ≤ x)).card 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun x hx => ?_⟩
    rw [Multiset.mem_filter] at hx
    have hpos := p.parts_pos hx.1
    omega
  have hsum := congrArg Multiset.sum hsplit
  rw [p.parts_sum, Multiset.sum_add, hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  have hcard : (p.parts.filter (fun x => ¬ 2 ≤ x)).card = n - (p.parts.filter (2 ≤ ·)).sum := by
    omega
  exact hsplit.trans (by rw [hones, hcard])

lemma permPart_eq_iff_cycleType_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : n.Partition) :
    permPart σ = p ↔ σ.cycleType = p.parts.filter (2 ≤ ·) := by
  constructor
  · intro h
    have hparts : σ.partition.parts = p.parts := congrArg Nat.Partition.parts h
    rw [← hparts]
    exact Equiv.Perm.filter_parts_partition_eq_cycleType.symm
  · intro h
    apply Nat.Partition.ext
    change σ.partition.parts = p.parts
    rw [Equiv.Perm.parts_partition, Fintype.card_fin, ← Equiv.Perm.sum_cycleType, h]
    exact (partition_parts_decomp p).symm

lemma permPart_eq_iff_isConj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    IsConj σ τ ↔ permPart σ = permPart τ := by
  rw [Equiv.Perm.isConj_iff_cycleType_eq, permPart_eq_iff_cycleType_eq]
  change σ.cycleType = τ.cycleType ↔ σ.cycleType = τ.partition.parts.filter (2 ≤ ·)
  rw [Equiv.Perm.filter_parts_partition_eq_cycleType]

lemma centralizerSize_eq_cycleType_denom {n : ℕ} (p : n.Partition) :
    let m := p.parts.filter (2 ≤ ·)
    (n - m.sum).factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial) =
      centralizerSize p := by
  intro m
  have hdec : p.parts = m + Multiset.replicate (n - m.sum) 1 := partition_parts_decomp p
  have h1not : 1 ∉ m := by
    intro h1
    have := (Multiset.mem_filter.mp h1).2
    omega
  have hprod : p.parts.prod = m.prod := by
    rw [hdec, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  have hcount_ne : ∀ k ≠ 1, p.parts.count k = m.count k := by
    intro k hk
    rw [hdec, Multiset.count_add, Multiset.count_replicate, if_neg hk.symm, add_zero]
  have hcount_one : p.parts.count 1 = n - m.sum := by
    rw [hdec, Multiset.count_add, Multiset.count_eq_zero.mpr h1not, zero_add,
      Multiset.count_replicate_self]
  unfold centralizerSize
  rw [hprod]
  by_cases h0 : n - m.sum = 0
  · have hto : p.parts.toFinset = m.toFinset := by
      rw [hdec, h0, Multiset.replicate_zero, add_zero]
    rw [h0, Nat.factorial_zero, one_mul, hto]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : k ≠ 1 := fun h => h1not (h ▸ Multiset.mem_toFinset.mp hk)
    rw [hcount_ne k hk1]
  · have hto : p.parts.toFinset = insert 1 m.toFinset := by
      ext k
      simp only [Multiset.mem_toFinset, Finset.mem_insert, hdec, Multiset.mem_add,
        Multiset.mem_replicate]
      constructor
      · rintro (hk | ⟨_, rfl⟩)
        · exact Or.inr hk
        · exact Or.inl rfl
      · rintro (rfl | hk)
        · exact Or.inr ⟨h0, rfl⟩
        · exact Or.inl hk
    have h1notf : 1 ∉ m.toFinset := by
      simpa [Multiset.mem_toFinset] using h1not
    rw [hto, Finset.prod_insert h1notf, hcount_one]
    have hcongr : ∏ x ∈ m.toFinset, (p.parts.count x).factorial =
        ∏ x ∈ m.toFinset, (m.count x).factorial := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ 1 := fun h => h1not (h ▸ Multiset.mem_toFinset.mp hk)
      rw [hcount_ne k hk1]
    rw [hcongr]
    ring

lemma card_permPart_mul_centralizerSize {n : ℕ} (p : n.Partition) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPart σ = p).card *
      centralizerSize p = n.factorial := by
  let m := p.parts.filter (2 ≤ ·)
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPart σ = p) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp [permPart_eq_iff_cycleType_eq, m]
  rw [hfilt, ← centralizerSize_eq_cycleType_denom p]
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin n) m
  rw [Fintype.card_fin] at hcard
  have hcond : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a := by
    refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    rcases Multiset.le_iff_exists_add.mp (Multiset.filter_le (2 ≤ ·) p.parts) with ⟨r, hr⟩
    have hs := congrArg Multiset.sum hr
    rw [p.parts_sum, Multiset.sum_add] at hs
    dsimp [m]
    omega
  rw [if_pos hcond] at hcard
  exact hcard

lemma centralizerSize_pos {n : ℕ} (p : n.Partition) : 0 < centralizerSize p := by
  unfold centralizerSize
  refine Nat.mul_pos ?_ (Finset.prod_pos fun k _ => Nat.factorial_pos _)
  have haux : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → 0 < s.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.prod_cons]
      exact Nat.mul_pos (hs a (Multiset.mem_cons_self a s))
        (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
  exact haux p.parts fun _ h => p.parts_pos h

/-! Part 1C: Canonical block-cycle permutation on `Σ i, ZMod (c.get i)` -/

abbrev BlockV (c : List ℕ) := Σ i : Fin c.length, ZMod (c.get i)

def canonPerm (c : List ℕ) : Equiv.Perm (BlockV c) where
  toFun v := ⟨v.1, v.2 + 1⟩
  invFun v := ⟨v.1, v.2 - 1⟩
  left_inv v := by simp
  right_inv v := by simp

lemma canonPerm_zpow (c : List ℕ) (k : ℤ) (i : Fin c.length) (t : ZMod (c.get i)) :
    (canonPerm c ^ k) ⟨i, t⟩ = ⟨i, t + (k : ZMod (c.get i))⟩ := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    change (canonPerm c ^ (n : ℤ)) ⟨i, t + 1⟩ = _
    rw [ih (t + 1)]
    congr 1
    push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    change (canonPerm c ^ (-n : ℤ)) ⟨i, t - 1⟩ = _
    rw [ih (t - 1)]
    congr 1
    push_cast; ring

def blockCycle (c : List ℕ) (i : Fin c.length) : Equiv.Perm (BlockV c) where
  toFun v := if v.1 = i then ⟨v.1, v.2 + 1⟩ else v
  invFun v := if v.1 = i then ⟨v.1, v.2 - 1⟩ else v
  left_inv := by
    rintro ⟨j, t⟩
    dsimp only
    by_cases h : j = i
    · rw [if_pos h]; dsimp only; rw [if_pos h]; simp
    · rw [if_neg h]; dsimp only; rw [if_neg h]
  right_inv := by
    rintro ⟨j, t⟩
    dsimp only
    by_cases h : j = i
    · rw [if_pos h]; dsimp only; rw [if_pos h]; simp
    · rw [if_neg h]; dsimp only; rw [if_neg h]

lemma blockCycle_zpow_self (c : List ℕ) (i : Fin c.length) (k : ℤ) (t : ZMod (c.get i)) :
    (blockCycle c i ^ k) ⟨i, t⟩ = ⟨i, t + (k : ZMod (c.get i))⟩ := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    have hstep : blockCycle c i ⟨i, t⟩ = ⟨i, t + 1⟩ := by simp [blockCycle]
    rw [hstep, ih (t + 1)]
    congr 1
    push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    have hstep : (blockCycle c i)⁻¹ ⟨i, t⟩ = ⟨i, t - 1⟩ := by simp [blockCycle]
    rw [hstep, ih (t - 1)]
    congr 1
    push_cast; ring

lemma blockCycle_disjoint (c : List ℕ) {i j : Fin c.length} (hij : i ≠ j) :
    Equiv.Perm.Disjoint (blockCycle c i) (blockCycle c j) := by
  intro v
  by_cases h : v.1 = i
  · right
    have hj : v.1 ≠ j := h ▸ hij
    simp [blockCycle, hj]
  · left
    simp [blockCycle, h]

lemma blockCycle_comm (c : List ℕ) (s : Finset (Fin c.length)) :
    (s : Set (Fin c.length)).Pairwise (Function.onFun Commute (blockCycle c)) :=
  fun _ _ _ _ hij => (blockCycle_disjoint c hij).commute

lemma noncommProd_blockCycle (c : List ℕ) :
    Finset.univ.noncommProd (blockCycle c) (blockCycle_comm c Finset.univ) = canonPerm c := by
  have haux : ∀ (s : Finset (Fin c.length)) (v : BlockV c),
      (s.noncommProd (blockCycle c) (blockCycle_comm c s)) v =
        if v.1 ∈ s then ⟨v.1, v.2 + 1⟩ else v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v
      rw [Finset.noncommProd_empty]
      simp
    | @insert a s ha ih =>
      intro v
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Equiv.Perm.mul_apply, ih]
      by_cases hv : v.1 ∈ s
      · have hva : v.1 ≠ a := fun h => ha (h ▸ hv)
        simp [hv, hva, blockCycle]
      · by_cases hva : v.1 = a
        · rcases v with ⟨j, t⟩
          dsimp at hv hva
          subst hva
          simp [hv, blockCycle]
        · simp [hv, hva, blockCycle]
  exact Equiv.ext fun v => by simp [haux, canonPerm]

lemma multiset_ofList_eq_map_get (c : List ℕ) :
    (Multiset.ofList c) = (Finset.univ : Finset (Fin c.length)).val.map c.get := by
  have h1 : c = (List.finRange c.length).map c.get := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  conv_lhs => rw [h1]
  rw [← Multiset.map_coe]
  rfl

lemma permCongr_canonPerm_cycleType {n : ℕ} (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    (e : BlockV c ≃ Fin n) :
    (e.permCongr (canonPerm c)).cycleType = (Multiset.ofList c).filter (2 ≤ ·) := by
  have : ∀ j : Fin c.length, NeZero (c.get j) := fun j => ⟨(hc j).ne'⟩
  have hdisj : (↑(Finset.univ : Finset (Fin c.length)) : Set (Fin c.length)).Pairwise
      (fun i j => Equiv.Perm.Disjoint (e.permCongr (blockCycle c i)) (e.permCongr (blockCycle c j))) := by
    intro i _ j _ hij x
    rcases blockCycle_disjoint c hij (e.symm x) with h | h
    · left; simp [Equiv.permCongr_apply, h]
    · right; simp [Equiv.permCongr_apply, h]
  have hcomm : ∀ s : Finset (Fin c.length),
      (s : Set (Fin c.length)).Pairwise
        (Function.onFun Commute (fun i => e.permCongr (blockCycle c i))) :=
    fun s i _ j _ hij => (hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij).commute
  have hmap : ∀ s : Finset (Fin c.length),
      e.permCongr (s.noncommProd (blockCycle c) (blockCycle_comm c s)) =
        s.noncommProd (fun i => e.permCongr (blockCycle c i)) (hcomm s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty, Finset.noncommProd_empty]
      exact map_one (Equiv.permCongrHom e)
    | @insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Equiv.permCongr_mul, ih]
  have hprod : e.permCongr (canonPerm c) =
      Finset.univ.noncommProd (fun i => e.permCongr (blockCycle c i)) (hcomm Finset.univ) := by
    rw [← noncommProd_blockCycle c, hmap]
  rw [hprod, Equiv.Perm.Disjoint.cycleType_noncommProd hdisj]
  have hterm : ∀ i : Fin c.length,
      (e.permCongr (blockCycle c i)).cycleType = if 2 ≤ c.get i then {c.get i} else 0 := by
    intro i
    by_cases h2 : 2 ≤ c.get i
    · rw [if_pos h2]
      have h1ne0 : (1 : ZMod (c.get i)) ≠ 0 := by
        intro h
        have hd := (ZMod.natCast_eq_zero_iff 1 (c.get i)).mp (by simpa using h)
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hsupp : (e.permCongr (blockCycle c i)).support =
          Finset.univ.map ⟨fun t : ZMod (c.get i) => e ⟨i, t⟩,
            fun _ _ h => by
              have h' := e.injective h
              simpa using h'⟩ := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · intro hx
          rcases h : e.symm x with ⟨j, t⟩
          have hji : j = i := by
            by_contra hne
            apply hx
            rw [Equiv.permCongr_apply, h]
            have hb : blockCycle c i ⟨j, t⟩ = ⟨j, t⟩ := by simp [blockCycle, hne]
            rw [hb, ← h, Equiv.apply_symm_apply]
          subst hji
          refine ⟨t, ?_⟩
          change e ⟨j, t⟩ = x
          rw [← h, Equiv.apply_symm_apply]
        · rintro ⟨t, rfl⟩
          intro h
          have h' := e.injective (by simpa [Equiv.permCongr_apply] using h)
          simp [blockCycle, h1ne0] at h'
      have hcyc : (e.permCongr (blockCycle c i)).IsCycle := by
        refine ⟨e ⟨i, 0⟩, ?_, ?_⟩
        · intro h
          have h' := e.injective (by simpa [Equiv.permCongr_apply] using h)
          simp [blockCycle, h1ne0] at h'
        · intro y hy
          rcases h : e.symm y with ⟨j, t⟩
          have hji : j = i := by
            by_contra hne
            apply hy
            rw [Equiv.permCongr_apply, h]
            have hb : blockCycle c i ⟨j, t⟩ = ⟨j, t⟩ := by simp [blockCycle, hne]
            rw [hb, ← h, Equiv.apply_symm_apply]
          subst hji
          refine ⟨(t.val : ℤ), ?_⟩
          have hz : e.permCongr (blockCycle c j) ^ (t.val : ℤ) =
              e.permCongr (blockCycle c j ^ (t.val : ℤ)) :=
            (map_zpow (Equiv.permCongrHom e) (blockCycle c j) (t.val : ℤ)).symm
          rw [hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, blockCycle_zpow_self]
          simp [← h]
      rw [hcyc.cycleType, hsupp, Finset.card_map, Finset.card_univ, ZMod.card]
    · rw [if_neg h2]
      have h1 : c.get i = 1 := by have := hc i; omega
      have hbc : blockCycle c i = 1 := by
        refine Equiv.ext fun ⟨j, t⟩ => ?_
        by_cases hji : j = i
        · subst hji
          have : Subsingleton (ZMod (c.get j)) := by rw [h1]; infer_instance
          simp only [blockCycle, Equiv.coe_fn_mk, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
          congr 1
          exact Subsingleton.elim (t + 1) t
        · simp [blockCycle, hji]
      rw [hbc]
      have h1e : e.permCongr 1 = 1 := map_one (Equiv.permCongrHom e)
      rw [h1e, Equiv.Perm.cycleType_one]
  simp_rw [hterm]
  rw [multiset_ofList_eq_map_get c]
  suffices h : ∀ s : Finset (Fin c.length),
      (∑ i ∈ s, if 2 ≤ c.get i then ({c.get i} : Multiset ℕ) else 0) =
        (s.val.map c.get).filter (2 ≤ ·) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.map_cons,
      Multiset.filter_cons, ih]

/-! Part 1D: Edge orbits of `canonPerm c` and degree-tracking polynomial `cyclePoly` -/

abbrev EdgeOrbit (c : List ℕ) :=
  (Σ i : Fin c.length, Fin ((c.get i - 1) / 2)) ⊕
  (Σ i : Fin c.length, PLift (c.get i % 2 = 0)) ⊕
  (Σ i : Fin c.length, Σ j : {j : Fin c.length // i < j},
    ZMod (Nat.gcd (c.get i) (c.get j.1)))

def orbitAdj (c : List ℕ) : EdgeOrbit c → BlockV c → BlockV c → Prop
  | Sum.inl ⟨i, δ⟩, u, v =>
      ∃ t s : ZMod (c.get i), u = ⟨i, t⟩ ∧ v = ⟨i, s⟩ ∧
        (s = t + ((δ.1 + 1 : ℕ) : ZMod (c.get i)) ∨
         t = s + ((δ.1 + 1 : ℕ) : ZMod (c.get i)))
  | Sum.inr (Sum.inl ⟨i, _⟩), u, v =>
      ∃ t s : ZMod (c.get i), u = ⟨i, t⟩ ∧ v = ⟨i, s⟩ ∧
        s = t + ((c.get i / 2 : ℕ) : ZMod (c.get i))
  | Sum.inr (Sum.inr ⟨i, ⟨j, _⟩, r⟩), u, v =>
      let g := Nat.gcd (c.get i) (c.get j)
      let ci := ZMod.castHom (Nat.gcd_dvd_left (c.get i) (c.get j)) (ZMod g)
      let cj := ZMod.castHom (Nat.gcd_dvd_right (c.get i) (c.get j)) (ZMod g)
      (∃ (t : ZMod (c.get i)) (s : ZMod (c.get j)), u = ⟨i, t⟩ ∧ v = ⟨j, s⟩ ∧ cj s - ci t = r) ∨
      (∃ (t : ZMod (c.get i)) (s : ZMod (c.get j)), u = ⟨j, s⟩ ∧ v = ⟨i, t⟩ ∧ cj s - ci t = r)

lemma orbitAdj_symm (c : List ℕ) (o : EdgeOrbit c) {u v : BlockV c}
    (h : orbitAdj c o u v) : orbitAdj c o v u := by
  rcases o with ⟨i, δ⟩ | ⟨i, ⟨hi⟩⟩ | ⟨i, ⟨j, hij⟩, r⟩
  · rcases h with ⟨t, s, rfl, rfl, h1 | h2⟩
    · exact ⟨s, t, rfl, rfl, Or.inr h1⟩
    · exact ⟨s, t, rfl, rfl, Or.inl h2⟩
  · rcases h with ⟨t, s, rfl, rfl, hs⟩
    refine ⟨s, t, rfl, rfl, ?_⟩
    rw [hs, add_assoc]
    have h2 : ((c.get i / 2 : ℕ) : ZMod (c.get i)) + ((c.get i / 2 : ℕ) : ZMod (c.get i)) = 0 := by
      rw [← Nat.cast_add]
      have heq : c.get i / 2 + c.get i / 2 = c.get i := by omega
      rw [heq, ZMod.natCast_self]
    rw [h2, add_zero]
  · rcases h with ⟨t, s, hu, hv, hr⟩ | ⟨t, s, hu, hv, hr⟩
    · exact Or.inr ⟨t, s, hv, hu, hr⟩
    · exact Or.inl ⟨t, s, hv, hu, hr⟩

lemma orbitAdj_irrefl (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    (o : EdgeOrbit c) (u : BlockV c) : ¬ orbitAdj c o u u := by
  have : ∀ j : Fin c.length, NeZero (c.get j) := fun j => ⟨(hc j).ne'⟩
  rcases o with ⟨i, δ⟩ | ⟨i, ⟨hi⟩⟩ | ⟨i, ⟨j, hij⟩, r⟩
  · rintro ⟨t, s, hu, hv, hst | hts⟩
    · have hts' : t = s := by simpa using hu.symm.trans hv
      subst hts'
      have hz : ((δ.1 + 1 : ℕ) : ZMod (c.get i)) = 0 := by
        simpa using eq_sub_of_add_eq' hst.symm
      have hdvd := (ZMod.natCast_eq_zero_iff (δ.1 + 1) (c.get i)).mp hz
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hlt : δ.1 < (c.get i - 1) / 2 := δ.2
      omega
    · have hts' : t = s := by simpa using hu.symm.trans hv
      subst hts'
      have hz : ((δ.1 + 1 : ℕ) : ZMod (c.get i)) = 0 := by
        simpa using eq_sub_of_add_eq' hts.symm
      have hdvd := (ZMod.natCast_eq_zero_iff (δ.1 + 1) (c.get i)).mp hz
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hlt : δ.1 < (c.get i - 1) / 2 := δ.2
      omega
  · rintro ⟨t, s, hu, hv, hs⟩
    have hts' : t = s := by simpa using hu.symm.trans hv
    subst hts'
    have hz : ((c.get i / 2 : ℕ) : ZMod (c.get i)) = 0 := by
      simpa using eq_sub_of_add_eq' hs.symm
    have hdvd := (ZMod.natCast_eq_zero_iff (c.get i / 2) (c.get i)).mp hz
    have hpos : 0 < c.get i / 2 := by have := hc i; omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  · rintro (⟨t, s, hu, hv, _⟩ | ⟨t, s, hu, hv, _⟩)
    · exact hij.ne (congrArg Sigma.fst (hu.symm.trans hv))
    · exact hij.ne (congrArg Sigma.fst (hu.symm.trans hv)).symm

lemma orbitAdj_invariant (c : List ℕ) (o : EdgeOrbit c) (u v : BlockV c) :
    orbitAdj c o (canonPerm c u) (canonPerm c v) ↔ orbitAdj c o u v := by
  have fwd : ∀ a b, orbitAdj c o a b → orbitAdj c o (canonPerm c a) (canonPerm c b) := by
    intro a b hab
    rcases o with ⟨i, δ⟩ | ⟨i, ⟨hi⟩⟩ | ⟨i, ⟨j, hij⟩, r⟩
    · rcases hab with ⟨t, s, rfl, rfl, h1 | h2⟩
      · exact ⟨t + 1, s + 1, rfl, rfl, Or.inl (by rw [h1]; ring)⟩
      · exact ⟨t + 1, s + 1, rfl, rfl, Or.inr (by rw [h2]; ring)⟩
    · rcases hab with ⟨t, s, rfl, rfl, hs⟩
      exact ⟨t + 1, s + 1, rfl, rfl, by rw [hs]; ring⟩
    · rcases hab with ⟨t, s, rfl, rfl, hr⟩ | ⟨t, s, rfl, rfl, hr⟩
      · left
        refine ⟨t + 1, s + 1, rfl, rfl, ?_⟩
        simp only [map_add, map_one]
        rw [← hr]; ring
      · right
        refine ⟨t + 1, s + 1, rfl, rfl, ?_⟩
        simp only [map_add, map_one]
        rw [← hr]; ring
  have bwd : ∀ a b, orbitAdj c o (canonPerm c a) (canonPerm c b) → orbitAdj c o a b := by
    intro a b hab
    rcases o with ⟨i, δ⟩ | ⟨i, ⟨hi⟩⟩ | ⟨i, ⟨j, hij⟩, r⟩
    · rcases a with ⟨ia, ta⟩; rcases b with ⟨ib, tb⟩
      rcases hab with ⟨t, s, ha, hb, h1 | h2⟩
      · simp only [canonPerm, Equiv.coe_fn_mk, Sigma.mk.inj_iff] at ha hb
        rcases ha with ⟨rfl, hta⟩; rcases hb with ⟨rfl, htb⟩
        have hta' : ta + 1 = t := eq_of_heq hta
        have htb' : tb + 1 = s := eq_of_heq htb
        refine ⟨ta, tb, rfl, rfl, Or.inl ?_⟩
        rw [← hta', ← htb'] at h1
        exact add_right_cancel (by rw [h1]; ring)
      · simp only [canonPerm, Equiv.coe_fn_mk, Sigma.mk.inj_iff] at ha hb
        rcases ha with ⟨rfl, hta⟩; rcases hb with ⟨rfl, htb⟩
        have hta' : ta + 1 = t := eq_of_heq hta
        have htb' : tb + 1 = s := eq_of_heq htb
        refine ⟨ta, tb, rfl, rfl, Or.inr ?_⟩
        rw [← hta', ← htb'] at h2
        exact add_right_cancel (by rw [h2]; ring)
    · rcases a with ⟨ia, ta⟩; rcases b with ⟨ib, tb⟩
      rcases hab with ⟨t, s, ha, hb, hs⟩
      simp only [canonPerm, Equiv.coe_fn_mk, Sigma.mk.inj_iff] at ha hb
      rcases ha with ⟨rfl, hta⟩; rcases hb with ⟨rfl, htb⟩
      have hta' : ta + 1 = t := eq_of_heq hta
      have htb' : tb + 1 = s := eq_of_heq htb
      refine ⟨ta, tb, rfl, rfl, ?_⟩
      rw [← hta', ← htb'] at hs
      exact add_right_cancel (by rw [hs]; ring)
    · rcases a with ⟨ia, ta⟩; rcases b with ⟨ib, tb⟩
      rcases hab with ⟨t, s, ha, hb, hr⟩ | ⟨t, s, ha, hb, hr⟩
      · simp only [canonPerm, Equiv.coe_fn_mk, Sigma.mk.inj_iff] at ha hb
        rcases ha with ⟨rfl, hta⟩; rcases hb with ⟨rfl, htb⟩
        have hta' : ta + 1 = t := eq_of_heq hta
        have htb' : tb + 1 = s := eq_of_heq htb
        left
        refine ⟨ta, tb, rfl, rfl, ?_⟩
        rw [← hta', ← htb', map_add, map_add, map_one, map_one] at hr
        rw [← hr]; ring
      · simp only [canonPerm, Equiv.coe_fn_mk, Sigma.mk.inj_iff] at ha hb
        rcases ha with ⟨rfl, hta⟩; rcases hb with ⟨rfl, htb⟩
        have hta' : ta + 1 = s := eq_of_heq hta
        have htb' : tb + 1 = t := eq_of_heq htb
        right
        refine ⟨tb, ta, rfl, rfl, ?_⟩
        rw [← hta', ← htb', map_add, map_add, map_one, map_one] at hr
        rw [← hr]; ring
  exact ⟨bwd u v, fwd u v⟩

lemma orbitAdj_nonempty (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    (o : EdgeOrbit c) : ∃ u v, orbitAdj c o u v := by
  have : ∀ j : Fin c.length, NeZero (c.get j) := fun j => ⟨(hc j).ne'⟩
  rcases o with ⟨i, δ⟩ | ⟨i, ⟨hi⟩⟩ | ⟨i, ⟨j, hij⟩, r⟩
  · exact ⟨⟨i, 0⟩, ⟨i, ((δ.1 + 1 : ℕ) : ZMod (c.get i))⟩, 0, _, rfl, rfl, Or.inl (by simp)⟩
  · exact ⟨⟨i, 0⟩, ⟨i, ((c.get i / 2 : ℕ) : ZMod (c.get i))⟩, 0, _, rfl, rfl, by simp⟩
  · have : NeZero (Nat.gcd (c.get i) (c.get j)) := ⟨(Nat.gcd_pos_of_pos_left _ (hc i)).ne'⟩
    refine ⟨⟨i, 0⟩, ⟨j, (r.val : ZMod (c.get j))⟩,
      Or.inl ⟨0, (r.val : ZMod (c.get j)), rfl, rfl, ?_⟩⟩
    simp

lemma orbitAdj_exists (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    {u v : BlockV c} (huv : u ≠ v) : ∃ o : EdgeOrbit c, orbitAdj c o u v := by
  have : ∀ j : Fin c.length, NeZero (c.get j) := fun j => ⟨(hc j).ne'⟩
  rcases u with ⟨i, t⟩; rcases v with ⟨j, s⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · let g := Nat.gcd (c.get i) (c.get j)
    let r := ZMod.castHom (Nat.gcd_dvd_right (c.get i) (c.get j)) (ZMod g) s -
             ZMod.castHom (Nat.gcd_dvd_left (c.get i) (c.get j)) (ZMod g) t
    exact ⟨Sum.inr (Sum.inr ⟨i, ⟨j, hij⟩, r⟩), Or.inl ⟨t, s, rfl, rfl, rfl⟩⟩
  · have hts : t ≠ s := fun h => huv (by rw [h])
    set d := (s - t).val with hd_def
    have hd_pos : 0 < d := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      have hst : s - t = 0 := by
        rw [← ZMod.natCast_zmod_val (s - t), ← hd_def, h0, Nat.cast_zero]
      exact hts (sub_eq_zero.mp hst).symm
    have hd_lt : d < c.get i := ZMod.val_lt (s - t)
    by_cases hle : 2 * d < c.get i
    · refine ⟨Sum.inl ⟨i, ⟨d - 1, by omega⟩⟩, t, s, rfl, rfl, Or.inl ?_⟩
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1, hd_def, ZMod.natCast_zmod_val]
      ring
    · by_cases heq : 2 * d = c.get i
      · refine ⟨Sum.inr (Sum.inl ⟨i, ⟨by omega⟩⟩), t, s, rfl, rfl, ?_⟩
        have hhalf : c.get i / 2 = d := by omega
        rw [hhalf, hd_def, ZMod.natCast_zmod_val]
        ring
      · let d' := c.get i - d
        have hd'_pos : 0 < d' := by omega
        have hd'_lt : 2 * d' < c.get i := by omega
        refine ⟨Sum.inl ⟨i, ⟨d' - 1, by omega⟩⟩, t, s, rfl, rfl, Or.inr ?_⟩
        have hd1 : d' - 1 + 1 = d' := by omega
        rw [hd1]
        have hcast : (d' : ZMod (c.get i)) = -(s - t) := by
          have : (d' : ZMod (c.get i)) + (d : ZMod (c.get i)) = 0 := by
            rw [← Nat.cast_add]
            have : d' + d = c.get i := by omega
            rw [this, ZMod.natCast_self]
          rw [hd_def, ZMod.natCast_zmod_val] at this
          exact eq_neg_of_add_eq_zero_left this
        rw [hcast]
        ring
  · let g := Nat.gcd (c.get j) (c.get i)
    let r := ZMod.castHom (Nat.gcd_dvd_right (c.get j) (c.get i)) (ZMod g) t -
             ZMod.castHom (Nat.gcd_dvd_left (c.get j) (c.get i)) (ZMod g) s
    exact ⟨Sum.inr (Sum.inr ⟨j, ⟨i, hji⟩, r⟩), Or.inr ⟨s, t, rfl, rfl, rfl⟩⟩

lemma orbitAdj_unique (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    {o₁ o₂ : EdgeOrbit c} {u v : BlockV c}
    (h₁ : orbitAdj c o₁ u v) (h₂ : orbitAdj c o₂ u v) : o₁ = o₂ := by
  have : ∀ j : Fin c.length, NeZero (c.get j) := fun j => ⟨(hc j).ne'⟩
  rcases u with ⟨iu, tu⟩; rcases v with ⟨iv, tv⟩
  rcases o₁ with ⟨i₁, δ₁⟩ | ⟨i₁, ⟨hi₁⟩⟩ | ⟨i₁, ⟨j₁, hij₁⟩, r₁⟩ <;>
  rcases o₂ with ⟨i₂, δ₂⟩ | ⟨i₂, ⟨hi₂⟩⟩ | ⟨i₂, ⟨j₂, hij₂⟩, r₂⟩
  · rcases h₁ with ⟨t₁, s₁, hu₁, hv₁, h₁'⟩
    rcases h₂ with ⟨t₂, s₂, hu₂, hv₂, h₂'⟩
    simp only [Sigma.mk.inj_iff] at hu₁ hv₁ hu₂ hv₂
    rcases hu₁ with ⟨rfl, ht₁⟩; rcases hv₁ with ⟨rfl, hs₁⟩
    rcases hu₂ with ⟨rfl, ht₂⟩; rcases hv₂ with ⟨_, hs₂⟩
    have ht1 : tu = t₁ := eq_of_heq ht₁; have hs1 : tv = s₁ := eq_of_heq hs₁
    have ht2 : tu = t₂ := eq_of_heq ht₂; have hs2 : tv = s₂ := eq_of_heq hs₂
    subst ht1; subst hs1; subst ht2; subst hs2
    have hδ : δ₁ = δ₂ := by
      apply Fin.ext
      have h1lt : 2 * (δ₁.1 + 1) < c.get iv := by have := δ₁.2; omega
      have h2lt : 2 * (δ₂.1 + 1) < c.get iv := by have := δ₂.2; omega
      rcases h₁' with h1 | h1 <;> rcases h₂' with h2 | h2
      · have heq : ((δ₁.1 + 1 : ℕ) : ZMod (c.get iv)) = ((δ₂.1 + 1 : ℕ) : ZMod (c.get iv)) :=
          add_left_cancel (h1.symm.trans h2)
        have hv1 := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
        omega
      · have hsum : ((δ₁.1 + 1 + (δ₂.1 + 1) : ℕ) : ZMod (c.get iv)) = 0 := by
          rw [Nat.cast_add]
          linear_combination -h1 - h2
        have hdvd := (ZMod.natCast_eq_zero_iff _ (c.get iv)).mp hsum
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hsum : ((δ₁.1 + 1 + (δ₂.1 + 1) : ℕ) : ZMod (c.get iv)) = 0 := by
          rw [Nat.cast_add]
          linear_combination -h1 - h2
        have hdvd := (ZMod.natCast_eq_zero_iff _ (c.get iv)).mp hsum
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have heq : ((δ₁.1 + 1 : ℕ) : ZMod (c.get iv)) = ((δ₂.1 + 1 : ℕ) : ZMod (c.get iv)) :=
          add_left_cancel (h1.symm.trans h2)
        have hv1 := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
        omega
    rw [hδ]
  · exfalso
    rcases h₁ with ⟨t₁, s₁, hu₁, hv₁, h₁'⟩
    rcases h₂ with ⟨t₂, s₂, hu₂, hv₂, hs₂⟩
    simp only [Sigma.mk.inj_iff] at hu₁ hv₁ hu₂ hv₂
    rcases hu₁ with ⟨rfl, ht₁⟩; rcases hv₁ with ⟨rfl, hs₁⟩
    rcases hu₂ with ⟨rfl, ht₂⟩; rcases hv₂ with ⟨_, hs₂'⟩
    have ht1 : tu = t₁ := eq_of_heq ht₁; have hs1 : tv = s₁ := eq_of_heq hs₁
    have ht2 : tu = t₂ := eq_of_heq ht₂; have hs2 : tv = s₂ := eq_of_heq hs₂'
    subst ht1; subst hs1; subst ht2; subst hs2
    have h1lt : 2 * (δ₁.1 + 1) < c.get iv := by have := δ₁.2; omega
    rcases h₁' with h1 | h1
    · have heq : ((δ₁.1 + 1 : ℕ) : ZMod (c.get iv)) = ((c.get iv / 2 : ℕ) : ZMod (c.get iv)) :=
        add_left_cancel (h1.symm.trans hs₂)
      have hv1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by have := hc iv; omega)] at hv1
      omega
    · have hsum : ((δ₁.1 + 1 + c.get iv / 2 : ℕ) : ZMod (c.get iv)) = 0 := by
        rw [Nat.cast_add]
        linear_combination -h1 - hs₂
      have hdvd := (ZMod.natCast_eq_zero_iff _ (c.get iv)).mp hsum
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  · exfalso
    rcases h₁ with ⟨_, _, hu₁, hv₁, _⟩
    have hiu : iu = iv := (congrArg Sigma.fst hu₁).trans (congrArg Sigma.fst hv₁).symm
    rcases h₂ with ⟨_, _, hu₂, hv₂, _⟩ | ⟨_, _, hu₂, hv₂, _⟩
    · exact hij₂.ne ((congrArg Sigma.fst hu₂).symm.trans (hiu.trans (congrArg Sigma.fst hv₂)))
    · exact hij₂.ne ((congrArg Sigma.fst hv₂).symm.trans (hiu.symm.trans (congrArg Sigma.fst hu₂)))
  · exfalso
    rcases h₂ with ⟨t₁, s₁, hu₁, hv₁, h₁'⟩
    rcases h₁ with ⟨t₂, s₂, hu₂, hv₂, hs₂⟩
    simp only [Sigma.mk.inj_iff] at hu₁ hv₁ hu₂ hv₂
    rcases hu₁ with ⟨rfl, ht₁⟩; rcases hv₁ with ⟨rfl, hs₁⟩
    rcases hu₂ with ⟨rfl, ht₂⟩; rcases hv₂ with ⟨_, hs₂'⟩
    have ht1 : tu = t₁ := eq_of_heq ht₁; have hs1 : tv = s₁ := eq_of_heq hs₁
    have ht2 : tu = t₂ := eq_of_heq ht₂; have hs2 : tv = s₂ := eq_of_heq hs₂'
    subst ht1; subst hs1; subst ht2; subst hs2
    have h1lt : 2 * (δ₂.1 + 1) < c.get iv := by have := δ₂.2; omega
    rcases h₁' with h1 | h1
    · have heq : ((δ₂.1 + 1 : ℕ) : ZMod (c.get iv)) = ((c.get iv / 2 : ℕ) : ZMod (c.get iv)) :=
        add_left_cancel (h1.symm.trans hs₂)
      have hv1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by have := hc iv; omega)] at hv1
      omega
    · have hsum : ((δ₂.1 + 1 + c.get iv / 2 : ℕ) : ZMod (c.get iv)) = 0 := by
        rw [Nat.cast_add]
        linear_combination -h1 - hs₂
      have hdvd := (ZMod.natCast_eq_zero_iff _ (c.get iv)).mp hsum
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  · rcases h₁ with ⟨_, _, hu₁, _, _⟩
    rcases h₂ with ⟨_, _, hu₂, _, _⟩
    have hi : i₁ = i₂ := (congrArg Sigma.fst hu₁).symm.trans (congrArg Sigma.fst hu₂)
    subst hi
    rfl
  · exfalso
    rcases h₁ with ⟨_, _, hu₁, hv₁, _⟩
    have hiu : iu = iv := (congrArg Sigma.fst hu₁).trans (congrArg Sigma.fst hv₁).symm
    rcases h₂ with ⟨_, _, hu₂, hv₂, _⟩ | ⟨_, _, hu₂, hv₂, _⟩
    · exact hij₂.ne ((congrArg Sigma.fst hu₂).symm.trans (hiu.trans (congrArg Sigma.fst hv₂)))
    · exact hij₂.ne ((congrArg Sigma.fst hv₂).symm.trans (hiu.symm.trans (congrArg Sigma.fst hu₂)))
  · exfalso
    rcases h₂ with ⟨_, _, hu₁, hv₁, _⟩
    have hiu : iu = iv := (congrArg Sigma.fst hu₁).trans (congrArg Sigma.fst hv₁).symm
    rcases h₁ with ⟨_, _, hu₂, hv₂, _⟩ | ⟨_, _, hu₂, hv₂, _⟩
    · exact hij₁.ne ((congrArg Sigma.fst hu₂).symm.trans (hiu.trans (congrArg Sigma.fst hv₂)))
    · exact hij₁.ne ((congrArg Sigma.fst hv₂).symm.trans (hiu.symm.trans (congrArg Sigma.fst hu₂)))
  · exfalso
    rcases h₂ with ⟨_, _, hu₁, hv₁, _⟩
    have hiu : iu = iv := (congrArg Sigma.fst hu₁).trans (congrArg Sigma.fst hv₁).symm
    rcases h₁ with ⟨_, _, hu₂, hv₂, _⟩ | ⟨_, _, hu₂, hv₂, _⟩
    · exact hij₁.ne ((congrArg Sigma.fst hu₂).symm.trans (hiu.trans (congrArg Sigma.fst hv₂)))
    · exact hij₁.ne ((congrArg Sigma.fst hv₂).symm.trans (hiu.symm.trans (congrArg Sigma.fst hu₂)))
  · rcases h₁ with ⟨t₁, s₁, hu₁, hv₁, hr₁⟩ | ⟨t₁, s₁, hu₁, hv₁, hr₁⟩ <;>
    rcases h₂ with ⟨t₂, s₂, hu₂, hv₂, hr₂⟩ | ⟨t₂, s₂, hu₂, hv₂, hr₂⟩
    · simp only [Sigma.mk.inj_iff] at hu₁ hv₁ hu₂ hv₂
      rcases hu₁ with ⟨rfl, ht₁⟩; rcases hv₁ with ⟨rfl, hs₁⟩
      rcases hu₂ with ⟨rfl, ht₂⟩; rcases hv₂ with ⟨rfl, hs₂⟩
      have ht1 : tu = t₁ := eq_of_heq ht₁; have hs1 : tv = s₁ := eq_of_heq hs₁
      have ht2 : tu = t₂ := eq_of_heq ht₂; have hs2 : tv = s₂ := eq_of_heq hs₂
      subst ht1; subst hs1; subst ht2; subst hs2
      have hr : r₁ = r₂ := hr₁.symm.trans hr₂
      subst hr; rfl
    · exfalso
      have h1 : iu = i₁ := congrArg Sigma.fst hu₁
      have h2 : iv = j₁ := congrArg Sigma.fst hv₁
      have h3 : iu = j₂ := congrArg Sigma.fst hu₂
      have h4 : iv = i₂ := congrArg Sigma.fst hv₂
      omega
    · exfalso
      have h1 : iu = j₁ := congrArg Sigma.fst hu₁
      have h2 : iv = i₁ := congrArg Sigma.fst hv₁
      have h3 : iu = i₂ := congrArg Sigma.fst hu₂
      have h4 : iv = j₂ := congrArg Sigma.fst hv₂
      omega
    · simp only [Sigma.mk.inj_iff] at hu₁ hv₁ hu₂ hv₂
      rcases hu₁ with ⟨rfl, hs₁⟩; rcases hv₁ with ⟨rfl, ht₁⟩
      rcases hu₂ with ⟨rfl, hs₂⟩; rcases hv₂ with ⟨rfl, ht₂⟩
      have ht1 : tv = t₁ := eq_of_heq ht₁; have hs1 : tu = s₁ := eq_of_heq hs₁
      have ht2 : tv = t₂ := eq_of_heq ht₂; have hs2 : tu = s₂ := eq_of_heq hs₂
      subst ht1; subst hs1; subst ht2; subst hs2
      have hr : r₁ = r₂ := hr₁.symm.trans hr₂
      subst hr; rfl

lemma orbitAdj_transitive (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    (o : EdgeOrbit c) {u₁ v₁ u₂ v₂ : BlockV c}
    (h₁ : orbitAdj c o u₁ v₁) (h₂ : orbitAdj c o u₂ v₂) :
    ∃ k : ℤ,
      ((canonPerm c ^ k) u₁ = u₂ ∧ (canonPerm c ^ k) v₁ = v₂) ∨
      ((canonPerm c ^ k) u₁ = v₂ ∧ (canonPerm c ^ k) v₁ = u₂) := by
  have : ∀ j : Fin c.length, NeZero (c.get j) := fun j => ⟨(hc j).ne'⟩
  rcases o with ⟨i, δ⟩ | ⟨i, ⟨hi⟩⟩ | ⟨i, ⟨j, hij⟩, r⟩
  · rcases h₁ with ⟨t₁, s₁, rfl, rfl, h₁' | h₁'⟩ <;>
    rcases h₂ with ⟨t₂, s₂, rfl, rfl, h₂' | h₂'⟩
    · refine ⟨((t₂ - t₁).val : ℤ), Or.inl ⟨?_, ?_⟩⟩
      · rw [canonPerm_zpow]; simp
      · rw [canonPerm_zpow]; simp [h₁', h₂']; ring
    · refine ⟨((s₂ - t₁).val : ℤ), Or.inr ⟨?_, ?_⟩⟩
      · rw [canonPerm_zpow]; simp
      · rw [canonPerm_zpow]; simp [h₁', h₂']; ring
    · refine ⟨((t₂ - s₁).val : ℤ), Or.inr ⟨?_, ?_⟩⟩
      · rw [canonPerm_zpow]; simp [h₁', h₂']; ring
      · rw [canonPerm_zpow]; simp
    · refine ⟨((s₂ - s₁).val : ℤ), Or.inl ⟨?_, ?_⟩⟩
      · rw [canonPerm_zpow]; simp [h₁', h₂']; ring
      · rw [canonPerm_zpow]; simp
  · rcases h₁ with ⟨t₁, s₁, rfl, rfl, hs₁⟩
    rcases h₂ with ⟨t₂, s₂, rfl, rfl, hs₂⟩
    refine ⟨((t₂ - t₁).val : ℤ), Or.inl ⟨?_, ?_⟩⟩
    · rw [canonPerm_zpow]; simp
    · rw [canonPerm_zpow]; simp [hs₁, hs₂]; ring
  · have solve_pair : ∀ (t₁ t₂ : ZMod (c.get i)) (s₁ s₂ : ZMod (c.get j)),
        ZMod.castHom (Nat.gcd_dvd_right (c.get i) (c.get j)) (ZMod (Nat.gcd (c.get i) (c.get j))) s₁ -
        ZMod.castHom (Nat.gcd_dvd_left (c.get i) (c.get j)) (ZMod (Nat.gcd (c.get i) (c.get j))) t₁ =
        ZMod.castHom (Nat.gcd_dvd_right (c.get i) (c.get j)) (ZMod (Nat.gcd (c.get i) (c.get j))) s₂ -
        ZMod.castHom (Nat.gcd_dvd_left (c.get i) (c.get j)) (ZMod (Nat.gcd (c.get i) (c.get j))) t₂ →
        ∃ k : ℤ, (canonPerm c ^ k) ⟨i, t₁⟩ = ⟨i, t₂⟩ ∧ (canonPerm c ^ k) ⟨j, s₁⟩ = ⟨j, s₂⟩ := by
      intro t₁ t₂ s₁ s₂ heq
      set g := Nat.gcd (c.get i) (c.get j)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (hc i)
      have : NeZero g := ⟨hg_pos.ne'⟩
      have hdiff : ZMod.castHom (Nat.gcd_dvd_right (c.get i) (c.get j)) (ZMod g) (s₂ - s₁) =
          ZMod.castHom (Nat.gcd_dvd_left (c.get i) (c.get j)) (ZMod g) (t₂ - t₁) := by
        rw [map_sub, map_sub]
        linear_combination -heq
      have hcast_eq : (((((s₂ - s₁).val : ℤ) - ((t₂ - t₁).val : ℤ)) : ℤ) : ZMod g) = 0 := by
        have h1 : (((s₂ - s₁).val : ℕ) : ZMod g) =
            ZMod.castHom (Nat.gcd_dvd_right (c.get i) (c.get j)) (ZMod g) (s₂ - s₁) := by
          conv_rhs => rw [← ZMod.natCast_zmod_val (s₂ - s₁)]
          simp
        have h2 : (((t₂ - t₁).val : ℕ) : ZMod g) =
            ZMod.castHom (Nat.gcd_dvd_left (c.get i) (c.get j)) (ZMod g) (t₂ - t₁) := by
          conv_rhs => rw [← ZMod.natCast_zmod_val (t₂ - t₁)]
          simp
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h1, h2, hdiff, sub_self]
      have hdvd : (g : ℤ) ∣ (((s₂ - s₁).val : ℤ) - ((t₂ - t₁).val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp hcast_eq
      rcases hdvd with ⟨q, hq⟩
      have hbez : (g : ℤ) = (c.get i : ℤ) * Nat.gcdA (c.get i) (c.get j) +
          (c.get j : ℤ) * Nat.gcdB (c.get i) (c.get j) := Nat.gcd_eq_gcd_ab (c.get i) (c.get j)
      let k : ℤ := ((t₂ - t₁).val : ℤ) + (c.get i : ℤ) * Nat.gcdA (c.get i) (c.get j) * q
      have hk_alt : k = ((s₂ - s₁).val : ℤ) - (c.get j : ℤ) * Nat.gcdB (c.get i) (c.get j) * q := by
        dsimp only [k]
        linear_combination -hq - hbez * q
      refine ⟨k, ?_, ?_⟩
      · rw [canonPerm_zpow]
        congr 1
        have hki : (k : ZMod (c.get i)) = t₂ - t₁ := by
          dsimp only [k]
          push_cast
          simp
        rw [hki]; ring
      · rw [canonPerm_zpow]
        congr 1
        have hkj : (k : ZMod (c.get j)) = s₂ - s₁ := by
          rw [hk_alt]
          push_cast
          simp
        rw [hkj]; ring
    rcases h₁ with ⟨t₁, s₁, rfl, rfl, hr₁⟩ | ⟨t₁, s₁, rfl, rfl, hr₁⟩ <;>
    rcases h₂ with ⟨t₂, s₂, rfl, rfl, hr₂⟩ | ⟨t₂, s₂, rfl, rfl, hr₂⟩
    · rcases solve_pair t₁ t₂ s₁ s₂ (hr₁.trans hr₂.symm) with ⟨k, hk1, hk2⟩
      exact ⟨k, Or.inl ⟨hk1, hk2⟩⟩
    · rcases solve_pair t₁ t₂ s₁ s₂ (hr₁.trans hr₂.symm) with ⟨k, hk1, hk2⟩
      exact ⟨k, Or.inr ⟨hk1, hk2⟩⟩
    · rcases solve_pair t₁ t₂ s₁ s₂ (hr₁.trans hr₂.symm) with ⟨k, hk1, hk2⟩
      exact ⟨k, Or.inr ⟨hk2, hk1⟩⟩
    · rcases solve_pair t₁ t₂ s₁ s₂ (hr₁.trans hr₂.symm) with ⟨k, hk1, hk2⟩
      exact ⟨k, Or.inl ⟨hk2, hk1⟩⟩

def graphOfOrbits (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    (S : Finset (EdgeOrbit c)) : SimpleGraph (BlockV c) where
  Adj u v := ∃ o ∈ S, orbitAdj c o u v
  symm := ⟨fun _ _ ⟨o, ho, h⟩ => ⟨o, ho, orbitAdj_symm c o h⟩⟩
  loopless := ⟨fun u ⟨o, _, h⟩ => orbitAdj_irrefl c hc o u h⟩

lemma graphOfOrbits_invariant (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    (S : Finset (EdgeOrbit c)) (u v : BlockV c) :
    (graphOfOrbits c hc S).Adj u v ↔
      (graphOfOrbits c hc S).Adj (canonPerm c u) (canonPerm c v) := by
  simp only [graphOfOrbits, orbitAdj_invariant]

def orbitWeight (c : List ℕ) : EdgeOrbit c → Fin c.length → ℕ
  | Sum.inl ⟨i, _⟩, k => if k = i then 2 else 0
  | Sum.inr (Sum.inl ⟨i, _⟩), k => if k = i then 1 else 0
  | Sum.inr (Sum.inr ⟨i, ⟨j, _⟩, _⟩), k =>
      (if k = i then c.get j / Nat.gcd (c.get i) (c.get j) else 0) +
      (if k = j then c.get i / Nat.gcd (c.get i) (c.get j) else 0)

lemma card_zmod_castHom_fiber {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (hdvd : g ∣ m) (y : ZMod g) : by
    have : NeZero g := ⟨hg.ne'⟩
    have : NeZero m := ⟨hm.ne'⟩
    exact (Finset.univ.filter fun s : ZMod m => ZMod.castHom hdvd (ZMod g) s = y).card = m / g := by
  have : NeZero g := ⟨hg.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hmg : g * (m / g) = m := Nat.mul_div_cancel' hdvd
  have hcard : (Finset.univ : Finset (Fin (m / g))).card = m / g := by simp
  rw [← hcard]
  refine Finset.card_bij (fun s _ => ⟨s.val / g, Nat.div_lt_of_lt_mul (by rw [hmg]; exact ZMod.val_lt s)⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_filter] at hs₁ hs₂
    have hdiv : s₁.val / g = s₂.val / g := congrArg Fin.val heq
    have hmod : ∀ s : ZMod m, ZMod.castHom hdvd (ZMod g) s = y → s.val % g = y.val := by
      intro s hs
      have hcast : (s.val : ZMod g) = y := by
        rw [← hs]
        conv_rhs => rw [← ZMod.natCast_zmod_val s]
        simp
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast] at hv
      exact hv
    have hm1 := hmod s₁ hs₁.2
    have hm2 := hmod s₂ hs₂.2
    have hval : s₁.val = s₂.val := by
      rw [← Nat.div_add_mod s₁.val g, ← Nat.div_add_mod s₂.val g, hdiv, hm1, hm2]
    exact ZMod.val_injective m hval
  · intro q _
    have hlt : y.val + g * q.1 < m := by
      calc y.val + g * q.1 < g + g * q.1 := Nat.add_lt_add_right (ZMod.val_lt y) _
        _ = g * (q.1 + 1) := by ring
        _ ≤ g * (m / g) := Nat.mul_le_mul_left g q.2
        _ = m := hmg
    let s : ZMod m := ((y.val + g * q.1 : ℕ) : ZMod m)
    have hsval : s.val = y.val + g * q.1 := ZMod.val_natCast_of_lt hlt
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only [s]
      rw [ZMod.castHom_apply, ZMod.cast_natCast hdvd, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · apply Fin.ext
      change s.val / g = q.1
      rw [hsval, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt (ZMod.val_lt y), zero_add]

lemma card_orbitAdj_neighbors (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    [∀ j : Fin c.length, NeZero (c.get j)]
    (o : EdgeOrbit c) (k : Fin c.length) (t : ZMod (c.get k)) :
    (Finset.univ.filter fun v : BlockV c => orbitAdj c o ⟨k, t⟩ v).card = orbitWeight c o k := by
  rcases o with ⟨i, δ⟩ | ⟨i, ⟨hi⟩⟩ | ⟨i, ⟨j, hij⟩, r⟩
  · by_cases hki : k = i
    · subst hki
      simp only [orbitWeight, ↓reduceIte]
      have hset : (Finset.univ.filter fun v : BlockV c =>
            orbitAdj c (Sum.inl ⟨k, δ⟩) ⟨k, t⟩ v) =
          ({⟨k, t + ((δ.1 + 1 : ℕ) : ZMod (c.get k))⟩,
            ⟨k, t - ((δ.1 + 1 : ℕ) : ZMod (c.get k))⟩} : Finset (BlockV c)) := by
        ext ⟨j, s⟩
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and]
        dsimp only [orbitAdj]
        constructor
        · rintro ⟨t', s', hu, hv, h1 | h2⟩
          · simp only [Sigma.mk.inj_iff] at hu hv
            rcases hu with ⟨_, ht'⟩; rcases hv with ⟨rfl, hs'⟩
            have ht'' : t = t' := eq_of_heq ht'; have hs'' : s = s' := eq_of_heq hs'
            subst ht''; subst hs''
            exact Or.inl (by simp [h1])
          · simp only [Sigma.mk.inj_iff] at hu hv
            rcases hu with ⟨_, ht'⟩; rcases hv with ⟨rfl, hs'⟩
            have ht'' : t = t' := eq_of_heq ht'; have hs'' : s = s' := eq_of_heq hs'
            subst ht''; subst hs''
            exact Or.inr (by simp [h2])
        · rintro (h | h)
          · simp only [Sigma.mk.inj_iff] at h
            rcases h with ⟨rfl, hs⟩
            have hs' : s = t + ((δ.1 + 1 : ℕ) : ZMod (c.get j)) := eq_of_heq hs
            exact ⟨t, s, rfl, rfl, Or.inl hs'⟩
          · simp only [Sigma.mk.inj_iff] at h
            rcases h with ⟨rfl, hs⟩
            have hs' : s = t - ((δ.1 + 1 : ℕ) : ZMod (c.get j)) := eq_of_heq hs
            exact ⟨t, s, rfl, rfl, Or.inr (by rw [hs']; ring)⟩
      rw [hset, Finset.card_pair]
      intro hpair
      have hsub : t + ((δ.1 + 1 : ℕ) : ZMod (c.get k)) = t - ((δ.1 + 1 : ℕ) : ZMod (c.get k)) := by
        simpa using hpair
      have hz : ((2 * (δ.1 + 1) : ℕ) : ZMod (c.get k)) = 0 := by
        have h1 : ((2 * (δ.1 + 1) : ℕ) : ZMod (c.get k)) =
            (t + ((δ.1 + 1 : ℕ) : ZMod (c.get k))) - (t - ((δ.1 + 1 : ℕ) : ZMod (c.get k))) := by
          push_cast; ring
        rw [h1, hsub, sub_self]
      have hdvd := (ZMod.natCast_eq_zero_iff (2 * (δ.1 + 1)) (c.get k)).mp hz
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hlt := δ.2
      omega
    · simp only [orbitWeight, if_neg hki]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ h
      rcases h with ⟨_, _, hu, _, _⟩
      exact hki (congrArg Sigma.fst hu)
  · by_cases hki : k = i
    · subst hki
      simp only [orbitWeight, ↓reduceIte]
      have hset : (Finset.univ.filter fun v : BlockV c =>
            orbitAdj c (Sum.inr (Sum.inl ⟨k, ⟨hi⟩⟩)) ⟨k, t⟩ v) =
          ({⟨k, t + ((c.get k / 2 : ℕ) : ZMod (c.get k))⟩} : Finset (BlockV c)) := by
        ext ⟨j, s⟩
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and]
        dsimp only [orbitAdj]
        constructor
        · rintro ⟨t', s', hu, hv, hs'⟩
          simp only [Sigma.mk.inj_iff] at hu hv
          rcases hu with ⟨_, ht'⟩; rcases hv with ⟨rfl, hs''⟩
          have ht1 : t = t' := eq_of_heq ht'; have hs1 : s = s' := eq_of_heq hs''
          subst ht1; subst hs1
          simp [hs']
        · intro h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, hs⟩
          exact ⟨t, s, rfl, rfl, eq_of_heq hs⟩
      rw [hset, Finset.card_singleton]
    · simp only [orbitWeight, if_neg hki]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ h
      rcases h with ⟨_, _, hu, _, _⟩
      exact hki (congrArg Sigma.fst hu)
  · by_cases hki : k = i
    · subst hki
      let g := Nat.gcd (c.get k) (c.get j)
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hc k)
      have : NeZero g := ⟨hg.ne'⟩
      have hne : k ≠ j := hij.ne
      simp only [orbitWeight, ↓reduceIte, if_neg hne, add_zero]
      have hbij : (Finset.univ.filter fun v : BlockV c =>
            orbitAdj c (Sum.inr (Sum.inr ⟨k, ⟨j, hij⟩, r⟩)) ⟨k, t⟩ v).card =
          (Finset.univ.filter fun s : ZMod (c.get j) =>
            ZMod.castHom (Nat.gcd_dvd_right (c.get k) (c.get j)) (ZMod g) s =
            ZMod.castHom (Nat.gcd_dvd_left (c.get k) (c.get j)) (ZMod g) t + r).card := by
        refine Finset.card_bij (fun v hv => by
            have hfst : v.1 = j := by
              rw [Finset.mem_filter] at hv
              rcases hv.2 with ⟨_, _, _, hv', _⟩ | ⟨_, _, hu', _, _⟩
              · exact congrArg Sigma.fst hv'
              · exact absurd (congrArg Sigma.fst hu') hne
            exact hfst ▸ v.2) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hv.2 with ⟨t', s', hu', hv', hr⟩ | ⟨_, _, hu', _, _⟩
          · rcases v with ⟨jv, sv⟩
            simp only [Sigma.mk.inj_iff] at hu' hv'
            rcases hu' with ⟨_, ht'⟩; rcases hv' with ⟨rfl, hs'⟩
            have ht1 : t = t' := eq_of_heq ht'; have hs1 : sv = s' := eq_of_heq hs'
            subst ht1; subst hs1
            simpa [sub_eq_iff_eq_add'] using hr
          · exact absurd (congrArg Sigma.fst hu') hne
        · intro v₁ hv₁ v₂ hv₂ heq
          rw [Finset.mem_filter] at hv₁ hv₂
          have h1 : v₁.1 = j := by
            rcases hv₁.2 with ⟨_, _, _, hv', _⟩ | ⟨_, _, hu', _, _⟩
            · exact congrArg Sigma.fst hv'
            · exact absurd (congrArg Sigma.fst hu') hne
          have h2 : v₂.1 = j := by
            rcases hv₂.2 with ⟨_, _, _, hv', _⟩ | ⟨_, _, hu', _, _⟩
            · exact congrArg Sigma.fst hv'
            · exact absurd (congrArg Sigma.fst hu') hne
          rcases v₁ with ⟨j₁, s₁⟩; rcases v₂ with ⟨j₂, s₂⟩
          dsimp at h1 h2 heq
          subst h1; subst h2
          simpa using heq
        · intro s hs
          rw [Finset.mem_filter] at hs
          refine ⟨⟨j, s⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨t, s, rfl, rfl, by rw [hs.2]; ring⟩⟩, rfl⟩
      rw [hbij]
      exact card_zmod_castHom_fiber (hc j) hg (Nat.gcd_dvd_right (c.get k) (c.get j)) _
    · by_cases hkj : k = j
      · subst hkj
        let g := Nat.gcd (c.get i) (c.get k)
        have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hc i)
        have : NeZero g := ⟨hg.ne'⟩
        simp only [orbitWeight, if_neg hki, ↓reduceIte, zero_add]
        have hbij : (Finset.univ.filter fun v : BlockV c =>
              orbitAdj c (Sum.inr (Sum.inr ⟨i, ⟨k, hij⟩, r⟩)) ⟨k, t⟩ v).card =
            (Finset.univ.filter fun s : ZMod (c.get i) =>
              ZMod.castHom (Nat.gcd_dvd_left (c.get i) (c.get k)) (ZMod g) s =
              ZMod.castHom (Nat.gcd_dvd_right (c.get i) (c.get k)) (ZMod g) t - r).card := by
          refine Finset.card_bij (fun v hv => by
              have hfst : v.1 = i := by
                rw [Finset.mem_filter] at hv
                rcases hv.2 with ⟨_, _, hu', _, _⟩ | ⟨_, _, _, hv', _⟩
                · exact absurd (congrArg Sigma.fst hu') hki
                · exact congrArg Sigma.fst hv'
              exact hfst ▸ v.2) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter] at hv ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases hv.2 with ⟨_, _, hu', _, _⟩ | ⟨s', t', hu', hv', hr⟩
            · exact absurd (congrArg Sigma.fst hu') hki
            · rcases v with ⟨iv, sv⟩
              simp only [Sigma.mk.inj_iff] at hu' hv'
              rcases hu' with ⟨_, ht'⟩; rcases hv' with ⟨rfl, hs'⟩
              have ht1 : t = t' := eq_of_heq ht'; have hs1 : sv = s' := eq_of_heq hs'
              subst ht1; subst hs1
              dsimp only [g]
              rw [← hr]; ring
          · intro v₁ hv₁ v₂ hv₂ heq
            rw [Finset.mem_filter] at hv₁ hv₂
            have h1 : v₁.1 = i := by
              rcases hv₁.2 with ⟨_, _, hu', _, _⟩ | ⟨_, _, _, hv', _⟩
              · exact absurd (congrArg Sigma.fst hu') hki
              · exact congrArg Sigma.fst hv'
            have h2 : v₂.1 = i := by
              rcases hv₂.2 with ⟨_, _, hu', _, _⟩ | ⟨_, _, _, hv', _⟩
              · exact absurd (congrArg Sigma.fst hu') hki
              · exact congrArg Sigma.fst hv'
            rcases v₁ with ⟨i₁, s₁⟩; rcases v₂ with ⟨i₂, s₂⟩
            dsimp at h1 h2 heq
            subst h1; subst h2
            simpa using heq
          · intro s hs
            rw [Finset.mem_filter] at hs
            refine ⟨⟨i, s⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr ⟨s, t, rfl, rfl, by rw [hs.2]; ring⟩⟩, rfl⟩
        rw [hbij]
        exact card_zmod_castHom_fiber (hc i) hg (Nat.gcd_dvd_left (c.get i) (c.get k)) _
      · simp only [orbitWeight, if_neg hki, if_neg hkj, add_zero]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ h
        rcases h with ⟨_, _, hu, _, _⟩ | ⟨_, _, hu, _, _⟩
        · exact hki (congrArg Sigma.fst hu)
        · exact hkj (congrArg Sigma.fst hu)

lemma degree_graphOfOrbits (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    [∀ j : Fin c.length, NeZero (c.get j)]
    (S : Finset (EdgeOrbit c)) (k : Fin c.length) (t : ZMod (c.get k)) :
    (graphOfOrbits c hc S).degree ⟨k, t⟩ = ∑ o ∈ S, orbitWeight c o k := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  have hfin : ((graphOfOrbits c hc S).neighborSet ⟨k, t⟩).toFinset =
      S.biUnion fun o => Finset.univ.filter fun v : BlockV c => orbitAdj c o ⟨k, t⟩ v := by
    ext v
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hfin, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun o _ => card_orbitAdj_neighbors c hc o k t
  · intro o₁ _ o₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_filter] at hv₁ hv₂
    exact hne (orbitAdj_unique c hc hv₁.2 hv₂.2)

lemma maxDegree_graphOfOrbits_le (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    [∀ j : Fin c.length, NeZero (c.get j)]
    (S : Finset (EdgeOrbit c)) (D : ℕ) :
    (graphOfOrbits c hc S).maxDegree ≤ D ↔
      ∀ k : Fin c.length, ∑ o ∈ S, orbitWeight c o k ≤ D := by
  constructor
  · intro h k
    have hk := ((graphOfOrbits c hc S).degree_le_maxDegree ⟨k, 0⟩).trans h
    rwa [degree_graphOfOrbits c hc S k 0] at hk
  · intro h
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun ⟨k, t⟩ => ?_
    rw [degree_graphOfOrbits c hc S k t]
    exact h k

lemma fixedLeOn_canonPerm_eq_card_subsets (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    [∀ j : Fin c.length, NeZero (c.get j)]
    [∀ i j : Fin c.length, NeZero (Nat.gcd (c.get i) (c.get j))]
    (D : ℕ) :
    fixedLeOn D (canonPerm c) =
      (Finset.univ.filter fun S : Finset (EdgeOrbit c) =>
        ∀ k : Fin c.length, ∑ o ∈ S, orbitWeight c o k ≤ D).card := by
  unfold fixedLeOn
  have h2 : (Finset.univ.filter fun S : Finset (EdgeOrbit c) =>
        ∀ k : Fin c.length, ∑ o ∈ S, orbitWeight c o k ≤ D).card =
      Nat.card {S : Finset (EdgeOrbit c) //
        ∀ k : Fin c.length, ∑ o ∈ S, orbitWeight c o k ≤ D} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h2]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun S : {S : Finset (EdgeOrbit c) // ∀ k : Fin c.length, ∑ o ∈ S, orbitWeight c o k ≤ D} =>
      ⟨graphOfOrbits c hc S.1, (maxDegree_graphOfOrbits_le c hc S.1 D).mpr S.2,
        graphOfOrbits_invariant c hc S.1⟩)
    ⟨?_, ?_⟩)
  · rintro ⟨S₁, _⟩ ⟨S₂, _⟩ hG
    have hG' : graphOfOrbits c hc S₁ = graphOfOrbits c hc S₂ := congrArg Subtype.val hG
    apply Subtype.ext
    ext o
    rcases orbitAdj_nonempty c hc o with ⟨u, v, huv⟩
    have hadj := congrArg (fun G : SimpleGraph (BlockV c) => G.Adj u v) hG'
    dsimp [graphOfOrbits] at hadj
    constructor
    · intro ho
      have ⟨o', ho', huv'⟩ := hadj.mp ⟨o, ho, huv⟩
      exact (orbitAdj_unique c hc huv' huv) ▸ ho'
    · intro ho
      have ⟨o', ho', huv'⟩ := hadj.mpr ⟨o, ho, huv⟩
      exact (orbitAdj_unique c hc huv' huv) ▸ ho'
  · rintro ⟨G, hGmd, hGinv⟩
    have hinv_zpow : ∀ (k : ℤ) (u v : BlockV c),
        G.Adj u v ↔ G.Adj ((canonPerm c ^ k) u) ((canonPerm c ^ k) v) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro u v; simp
      | succ n ih =>
        intro u v
        rw [zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact (hGinv u v).trans (ih _ _)
      | pred n ih =>
        intro u v
        rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have hstep := hGinv ((canonPerm c)⁻¹ u) ((canonPerm c)⁻¹ v)
        have hca : canonPerm c ((canonPerm c)⁻¹ u) = u := Equiv.apply_symm_apply _ u
        have hcb : canonPerm c ((canonPerm c)⁻¹ v) = v := Equiv.apply_symm_apply _ v
        rw [hca, hcb] at hstep
        exact hstep.symm.trans (ih _ _)
    let S : Finset (EdgeOrbit c) := Finset.univ.filter fun o => ∃ u v, orbitAdj c o u v ∧ G.Adj u v
    have hGS : graphOfOrbits c hc S = G := by
      ext u v
      dsimp [graphOfOrbits]
      constructor
      · rintro ⟨o, ho, huv⟩
        rw [Finset.mem_filter] at ho
        rcases ho.2 with ⟨u₁, v₁, huv₁, hGu₁v₁⟩
        rcases orbitAdj_transitive c hc o huv₁ huv with ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hinv_zpow k u₁ v₁).mp hGu₁v₁
        · exact SimpleGraph.Adj.symm ((hinv_zpow k u₁ v₁).mp hGu₁v₁)
      · intro huv
        have hne : u ≠ v := G.ne_of_adj huv
        rcases orbitAdj_exists c hc hne with ⟨o, ho⟩
        exact ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, ho, huv⟩, ho⟩
    refine ⟨⟨S, ?_⟩, Subtype.ext hGS⟩
    rw [← maxDegree_graphOfOrbits_le c hc S D, hGS]
    exact hGmd

noncomputable def orbitWeightFinsupp (c : List ℕ) (o : EdgeOrbit c) : Fin c.length →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (orbitWeight c o)

lemma prod_orbitWeight_eq_cyclePoly (c : List ℕ) (_hc : ∀ i : Fin c.length, 0 < c.get i)
    [∀ j : Fin c.length, NeZero (c.get j)]
    [∀ i j : Fin c.length, NeZero (Nat.gcd (c.get i) (c.get j))] :
    (∏ o : EdgeOrbit c, (1 + MvPolynomial.monomial (orbitWeightFinsupp c o) (1 : ℕ))) =
      cyclePoly c := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
  unfold cyclePoly
  congr 1
  · rw [Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    · have hmon : ∀ δ : Fin ((c.get i - 1) / 2),
          MvPolynomial.monomial (orbitWeightFinsupp c (Sum.inl ⟨i, δ⟩)) (1 : ℕ) =
            (MvPolynomial.X i : MvPolynomial (Fin c.length) ℕ) ^ 2 := by
        intro δ
        rw [MvPolynomial.X_pow_eq_monomial]
        refine congrArg (fun f => MvPolynomial.monomial f (1 : ℕ)) ?_
        ext k
        simp [orbitWeightFinsupp, orbitWeight, Finsupp.single_apply, eq_comm]
      simp_rw [hmon, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · by_cases hev : c.get i % 2 = 0
      · simp only [if_pos hev, pow_one]
        have : Unique (PLift (c.get i % 2 = 0)) :=
          { default := ⟨hev⟩, uniq := fun ⟨_⟩ => rfl }
        rw [Fintype.prod_unique]
        congr 1
        have hmon : MvPolynomial.monomial (orbitWeightFinsupp c (Sum.inr (Sum.inl ⟨i, ⟨hev⟩⟩))) (1 : ℕ) =
            (MvPolynomial.X i : MvPolynomial (Fin c.length) ℕ) := by
          rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
          refine congrArg (fun f => MvPolynomial.monomial f (1 : ℕ)) ?_
          ext k
          simp [orbitWeightFinsupp, orbitWeight, Finsupp.single_apply, eq_comm]
        exact hmon
      · simp only [if_neg hev, pow_zero]
        have : IsEmpty (PLift (c.get i % 2 = 0)) := ⟨fun ⟨h⟩ => hev h⟩
        exact Fintype.prod_empty _
  · rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_sigma, Finset.prod_subtype (Finset.univ.filter (i < ·)) (p := (i < ·)) (by simp)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hmon : ∀ (hj : i < j) (r : ZMod (Nat.gcd (c.get i) (c.get j))),
        MvPolynomial.monomial (orbitWeightFinsupp c (Sum.inr (Sum.inr ⟨i, ⟨j, hj⟩, r⟩))) (1 : ℕ) =
          (MvPolynomial.X i : MvPolynomial (Fin c.length) ℕ) ^ (c.get j / Nat.gcd (c.get i) (c.get j)) *
          (MvPolynomial.X j : MvPolynomial (Fin c.length) ℕ) ^ (c.get i / Nat.gcd (c.get i) (c.get j)) := by
      intro hj r
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        mul_one]
      refine congrArg (fun f => MvPolynomial.monomial f (1 : ℕ)) ?_
      ext k
      simp [orbitWeightFinsupp, orbitWeight, Finsupp.single_apply, eq_comm]
    simp_rw [hmon, Finset.prod_const, Finset.card_univ, ZMod.card]

lemma cycleFixedCount_eq_card_subsets (c : List ℕ) (hc : ∀ i : Fin c.length, 0 < c.get i)
    [∀ j : Fin c.length, NeZero (c.get j)]
    [∀ i j : Fin c.length, NeZero (Nat.gcd (c.get i) (c.get j))]
    (D : ℕ) :
    cycleFixedCount D c =
      (Finset.univ.filter fun S : Finset (EdgeOrbit c) =>
        ∀ k : Fin c.length, ∑ o ∈ S, orbitWeight c o k ≤ D).card := by
  unfold cycleFixedCount
  rw [← prod_orbitWeight_eq_cyclePoly c hc, Finset.prod_one_add]
  have hprod_mon : ∀ S : Finset (EdgeOrbit c),
      (∏ o ∈ S, MvPolynomial.monomial (orbitWeightFinsupp c o) (1 : ℕ)) =
        MvPolynomial.monomial (∑ o ∈ S, orbitWeightFinsupp c o) (1 : ℕ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul, mul_one, Finset.sum_insert ha]
  simp_rw [hprod_mon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_comm]
  have hpow : (Finset.univ : Finset (EdgeOrbit c)).powerset = Finset.univ := by
    ext S; simp
  rw [hpow, Finset.card_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hle : ∀ k : Fin c.length, ∑ o ∈ S, orbitWeight c o k ≤ D
  · rw [if_pos hle]
    let d₀ : Fin c.length → Fin (D + 1) := fun k =>
      ⟨∑ o ∈ S, orbitWeight c o k, Nat.lt_succ_of_le (hle k)⟩
    rw [Finset.sum_eq_single d₀]
    · rw [if_pos]
      ext k
      simp [d₀, orbitWeightFinsupp]
    · intro d _ hne
      rw [if_neg]
      intro heq
      apply hne
      funext k
      apply Fin.ext
      have hk := congrArg (fun f : Fin c.length →₀ ℕ => f k) heq
      simpa [d₀, orbitWeightFinsupp] using hk.symm
    · intro h; exact absurd (Finset.mem_univ d₀) h
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg]
    intro heq
    apply hle
    intro k
    have hk := congrArg (fun f : Fin c.length →₀ ℕ => f k) heq
    simp only [orbitWeightFinsupp, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply] at hk
    have hlt := (d k).2
    omega

lemma allGraphCount_eq (n D : ℕ) :
    (Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} : ℚ) = allGraphCountQ D n := by
  have hburn := burnside_allLe n D
  have hburnQ : (∑ σ : Equiv.Perm (Fin n), (fixedLeOn D σ : ℚ)) =
      (Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast hburn
  have hgroup : (∑ σ : Equiv.Perm (Fin n), (fixedLeOn D σ : ℚ)) =
      ∑ p : n.Partition, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPart σ = p),
        (fixedLeOn D σ : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := permPart) (fun _ _ => Finset.mem_univ _)]
  have hpart : ∀ p : n.Partition,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPart σ = p),
        (fixedLeOn D σ : ℚ)) =
      (n.factorial : ℚ) * ((cycleFixedCount D (p.parts.sort (· ≤ ·)) : ℚ) / (centralizerSize p : ℚ)) := by
    intro p
    let c := p.parts.sort (· ≤ ·)
    have hc_mem : ∀ x ∈ c, x ∈ p.parts := fun x hx => (Multiset.mem_sort (· ≤ ·)).mp hx
    have hc : ∀ i : Fin c.length, 0 < c.get i := fun i => p.parts_pos (hc_mem _ (List.get_mem c i))
    have : ∀ j : Fin c.length, NeZero (c.get j) := fun j => ⟨(hc j).ne'⟩
    have : ∀ i j : Fin c.length, NeZero (Nat.gcd (c.get i) (c.get j)) :=
      fun i j => ⟨(Nat.gcd_pos_of_pos_left _ (hc i)).ne'⟩
    have hcardV : Fintype.card (BlockV c) = n := by
      rw [Fintype.card_sigma]
      simp_rw [ZMod.card]
      have hsum : (∑ i : Fin c.length, c.get i) = c.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      rw [hsum]
      have hcoe : (c : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≤ ·)
      calc c.sum = (c : Multiset ℕ).sum := rfl
        _ = p.parts.sum := by rw [hcoe]
        _ = n := p.parts_sum
    let e : BlockV c ≃ Fin n := Fintype.equivFinOfCardEq hcardV
    let σ₀ : Equiv.Perm (Fin n) := e.permCongr (canonPerm c)
    have hσ₀_part : permPart σ₀ = p := by
      rw [permPart_eq_iff_cycleType_eq]
      have hct := permCongr_canonPerm_cycleType c hc e
      have hcoe : (c : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≤ ·)
      rw [hct, hcoe]
    have hσ₀_val : fixedLeOn D σ₀ = cycleFixedCount D c := by
      rw [fixedLeOn_permCongr, fixedLeOn_canonPerm_eq_card_subsets c hc D,
        cycleFixedCount_eq_card_subsets c hc D]
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPart σ = p),
        fixedLeOn D σ = cycleFixedCount D c := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hconj : IsConj σ σ₀ :=
        permPart_eq_iff_isConj.mpr (hσ.2.trans hσ₀_part.symm)
      rw [fixedLeOn_conj hconj, hσ₀_val]
    rw [Finset.sum_congr rfl fun σ hσ => by rw [hconst σ hσ], Finset.sum_const, nsmul_eq_mul]
    have hcz_ne : (centralizerSize p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (centralizerSize_pos p).ne'
    have hcc : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPart σ = p).card : ℚ) *
        (centralizerSize p : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast card_permPart_mul_centralizerSize p
    field_simp [hcz_ne]
    linarith [congrArg (· * (cycleFixedCount D c : ℚ)) hcc]
  rw [hgroup] at hburnQ
  simp_rw [hpart, ← Finset.mul_sum] at hburnQ
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  unfold allGraphCountQ
  exact mul_right_cancel₀ hfac_ne (by linarith)



/-! Part 2A: Connected-component multiset bijection -/

abbrev ConnUnlabelled (m D : ℕ) :=
  {q : Unlabelled m // q.out.Connected ∧ q.out.maxDegree ≤ D}

abbrev ConnType (N D : ℕ) :=
  Σ m : Fin N, ConnUnlabelled (m.1 + 1) D

lemma out_connected_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Quotient.mk (isoRel n) G).out.Connected ↔ G.Connected := by
  obtain ⟨f⟩ : Nonempty ((Quotient.mk (isoRel n) G).out ≃g G) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (isoRel n) G))
  exact f.connected_iff

lemma out_maxDegree_eq' {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Quotient.mk (isoRel n) G).out.maxDegree = G.maxDegree := by
  obtain ⟨f⟩ : Nonempty ((Quotient.mk (isoRel n) G).out ≃g G) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (isoRel n) G))
  exact f.maxDegree_eq

lemma component_degree_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) (v : C) :
    C.toSimpleGraph.degree v = G.degree v.val := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact (C.toSimpleGraph_adj v.2 w.2).mp hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwC : w ∈ C := by
      have hvC : G.connectedComponentMk v.val = C := v.2
      have hreach : G.Reachable v.val w := hw.reachable
      have hmk : G.connectedComponentMk w = G.connectedComponentMk v.val :=
        ConnectedComponent.eq.mpr hreach.symm
      exact hmk.trans hvC
    exact ⟨⟨w, hwC⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((C.toSimpleGraph_adj v.2 hwC).mpr hw), rfl⟩

lemma component_maxDegree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : C.toSimpleGraph.maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  rw [component_degree_eq C v]
  exact G.degree_le_maxDegree v.val

lemma connType_ext {N D : ℕ} {x y : ConnType N D} (hm : x.1 = y.1)
    (hiso : Nonempty (x.2.1.out ≃g y.2.1.out)) : x = y := by
  rcases x with ⟨mx, ⟨qx, hx⟩⟩; rcases y with ⟨my, ⟨qy, hy⟩⟩
  dsimp at hm hiso
  subst hm
  congr 1
  apply Subtype.ext
  change qx = qy
  rw [← Quotient.out_eq qx, ← Quotient.out_eq qy]
  exact Quotient.sound hiso

noncomputable def compClass {V : Type*} [Fintype V] {N D : ℕ}
    (hcard : Fintype.card V ≤ N) {G : SimpleGraph V} (hD : G.maxDegree ≤ D)
    (C : G.ConnectedComponent) : ConnType N D :=
  have hpos : 0 < Fintype.card C := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have : Nonempty C := ⟨⟨v, hv⟩⟩
    exact Fintype.card_pos
  have hle : Fintype.card C ≤ Fintype.card V := Fintype.card_subtype_le _
  let m : Fin N := ⟨Fintype.card C - 1, by omega⟩
  have hm : Fintype.card C = m.1 + 1 := by dsimp [m]; omega
  let e : Fin (m.1 + 1) ≃ C := (Fintype.equivFinOfCardEq hm).symm
  let H : SimpleGraph (Fin (m.1 + 1)) := C.toSimpleGraph.comap e
  have hiso : H ≃g C.toSimpleGraph := SimpleGraph.Iso.comap e C.toSimpleGraph
  ⟨m, ⟨Quotient.mk (isoRel (m.1 + 1)) H,
    by
      rw [out_connected_iff]
      exact hiso.connected_iff.mpr C.connected_toSimpleGraph,
    by
      rw [out_maxDegree_eq']
      refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
      have hdeg : H.degree v = C.toSimpleGraph.degree (e v) := by
        rw [SimpleGraph.degree, SimpleGraph.degree]
        refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw
        · intro w₁ _ w₂ _ h; exact e.injective h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨e.symm w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa [H] using hw),
            e.apply_symm_apply w⟩
      have hle' : C.toSimpleGraph.degree (e v) ≤ D :=
        (C.toSimpleGraph.degree_le_maxDegree (e v)).trans ((component_maxDegree_le C).trans hD)
      exact (by convert hdeg : _ = _).le.trans hle'⟩⟩

lemma compClass_iso_out {V : Type*} [Fintype V] {N D : ℕ}
    (hcard : Fintype.card V ≤ N) {G : SimpleGraph V} (hD : G.maxDegree ≤ D)
    (C : G.ConnectedComponent) :
    Nonempty ((compClass hcard hD C).2.1.out ≃g C.toSimpleGraph) := by
  have hpos : 0 < Fintype.card C := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have : Nonempty C := ⟨⟨v, hv⟩⟩
    exact Fintype.card_pos
  have hle : Fintype.card C ≤ Fintype.card V := Fintype.card_subtype_le _
  let m : Fin N := ⟨Fintype.card C - 1, by omega⟩
  have hm : Fintype.card C = m.1 + 1 := by dsimp [m]; omega
  let e : Fin (m.1 + 1) ≃ C := (Fintype.equivFinOfCardEq hm).symm
  obtain ⟨f⟩ : Nonempty ((Quotient.mk (isoRel (m.1 + 1)) (C.toSimpleGraph.comap e)).out ≃g
      C.toSimpleGraph.comap e) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (isoRel (m.1 + 1)) (C.toSimpleGraph.comap e)))
  exact ⟨f.trans (SimpleGraph.Iso.comap e C.toSimpleGraph)⟩

lemma compClass_eq_iff {V W : Type*} [Fintype V] [Fintype W] {N D : ℕ}
    (hV : Fintype.card V ≤ N) (hW : Fintype.card W ≤ N)
    {G : SimpleGraph V} {H : SimpleGraph W} (hGD : G.maxDegree ≤ D) (hHD : H.maxDegree ≤ D)
    (C₁ : G.ConnectedComponent) (C₂ : H.ConnectedComponent) :
    compClass hV hGD C₁ = compClass hW hHD C₂ ↔
      Nonempty (C₁.toSimpleGraph ≃g C₂.toSimpleGraph) := by
  constructor
  · intro heq
    obtain ⟨f₁⟩ := compClass_iso_out hV hGD C₁
    obtain ⟨f₂⟩ := compClass_iso_out hW hHD C₂
    have heq' : Nonempty ((compClass hV hGD C₁).2.1.out ≃g (compClass hW hHD C₂).2.1.out) := by
      rw [heq]; exact ⟨.refl⟩
    obtain ⟨f⟩ := heq'
    exact ⟨f₁.symm.trans (f.trans f₂)⟩
  · rintro ⟨φ⟩
    have hcardC : Fintype.card C₁ = Fintype.card C₂ := Fintype.card_congr φ.toEquiv
    obtain ⟨f₁⟩ := compClass_iso_out hV hGD C₁
    obtain ⟨f₂⟩ := compClass_iso_out hW hHD C₂
    refine connType_ext ?_ ⟨f₁.trans (φ.trans f₂.symm)⟩
    apply Fin.ext
    change Fintype.card C₁ - 1 = Fintype.card C₂ - 1
    rw [hcardC]

noncomputable def compMult {V : Type*} [Fintype V] {N D : ℕ}
    (hcard : Fintype.card V ≤ N) {G : SimpleGraph V} (hD : G.maxDegree ≤ D) :
    ConnType N D → ℕ :=
  fun t => (Finset.univ.filter fun C : G.ConnectedComponent => compClass hcard hD C = t).card

lemma compMult_iso {V W : Type*} [Fintype V] [Fintype W] {N D : ℕ}
    (hV : Fintype.card V ≤ N) (hW : Fintype.card W ≤ N)
    {G : SimpleGraph V} {H : SimpleGraph W} (hGD : G.maxDegree ≤ D) (hHD : H.maxDegree ≤ D)
    (φ : G ≃g H) :
    compMult hV hGD = compMult hW hHD := by
  funext t
  unfold compMult
  let mapC : G.ConnectedComponent → H.ConnectedComponent := ConnectedComponent.map φ.toHom
  let invC : H.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map φ.symm.toHom
  have hleft : ∀ C, invC (mapC C) = C := by
    intro C
    refine ConnectedComponent.ind (fun v => ?_) C
    simp [mapC, invC]
  have hright : ∀ C, mapC (invC C) = C := by
    intro C
    refine ConnectedComponent.ind (fun v => ?_) C
    simp [mapC, invC]
  have hisoC : ∀ C : G.ConnectedComponent, Nonempty (C.toSimpleGraph ≃g (mapC C).toSimpleGraph) := by
    intro C
    refine ⟨{
      toFun := fun ⟨v, hv⟩ => ⟨φ v, by
        have hv' : G.connectedComponentMk v = C := hv
        change H.connectedComponentMk (φ v) = mapC C
        rw [← hv']; rfl⟩
      invFun := fun ⟨w, hw⟩ => ⟨φ.symm w, by
        have hw' : H.connectedComponentMk w = mapC C := hw
        have : invC (H.connectedComponentMk w) = C := by rw [hw', hleft]
        exact this⟩
      left_inv := fun ⟨v, _⟩ => by simp
      right_inv := fun ⟨w, _⟩ => by simp
      map_rel_iff' := by
        intro ⟨u, hu⟩ ⟨v, hv⟩
        simp [ConnectedComponent.toSimpleGraph_adj, φ.map_rel_iff] }⟩
  refine Finset.card_bij (fun C _ => mapC C) ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hC.2]
    exact ((compClass_eq_iff hV hW hGD hHD C (mapC C)).mpr (hisoC C)).symm
  · intro C₁ _ C₂ _ h
    have := congrArg invC h
    simpa [hleft] using this
  · intro C hC
    rw [Finset.mem_filter] at hC
    refine ⟨invC C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hright C⟩
    rw [← hC.2]
    have h1 := hisoC (invC C)
    rw [hright C] at h1
    exact (compClass_eq_iff hV hW hGD hHD (invC C) C).mpr h1

lemma compMult_sum {V : Type*} [Fintype V] {N D : ℕ}
    (hcard : Fintype.card V ≤ N) {G : SimpleGraph V} (hD : G.maxDegree ≤ D) :
    ∑ t : ConnType N D, compMult hcard hD t * (t.1.1 + 1) = Fintype.card V := by
  have h1 : ∀ t : ConnType N D,
      compMult hcard hD t * (t.1.1 + 1) =
        ∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent => compClass hcard hD C = t),
          Fintype.card C := by
    intro t
    have hconst : ∀ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent => compClass hcard hD C = t),
        Fintype.card C = t.1.1 + 1 := by
      intro C hC
      rw [Finset.mem_filter] at hC
      have hpos : 0 < Fintype.card C := by
        obtain ⟨v, hv⟩ := C.nonempty_supp
        have : Nonempty C := ⟨⟨v, hv⟩⟩
        exact Fintype.card_pos
      have hm : (compClass hcard hD C).1.1 = t.1.1 := by rw [hC.2]
      change Fintype.card C - 1 = t.1.1 at hm
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rfl
  simp_rw [h1]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨_, v⟩ => v.val
      invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨C, ⟨v, hv⟩⟩ => by
        have hv' : G.connectedComponentMk v = C := hv
        subst hv'; rfl
      right_inv := fun _ => rfl }

lemma iso_of_compMult_eq {V W : Type*} [Fintype V] [Fintype W] {N D : ℕ}
    (hV : Fintype.card V ≤ N) (hW : Fintype.card W ≤ N)
    {G : SimpleGraph V} {H : SimpleGraph W} (hGD : G.maxDegree ≤ D) (hHD : H.maxDegree ≤ D)
    (heq : compMult hV hGD = compMult hW hHD) :
    Nonempty (G ≃g H) := by
  have hfib : ∀ t : ConnType N D,
      Nonempty ({C : G.ConnectedComponent // compClass hV hGD C = t} ≃
                {C : H.ConnectedComponent // compClass hW hHD C = t}) := by
    intro t
    have hc := congrFun heq t
    unfold compMult at hc
    rw [← Fintype.card_subtype, ← Fintype.card_subtype] at hc
    exact ⟨Fintype.equivOfCardEq hc⟩
  let ψ := fun t => Classical.choice (hfib t)
  have hψ_left : ∀ (t₁ t₂ : ConnType N D) (x : {C : G.ConnectedComponent // compClass hV hGD C = t₁})
      (ht : t₂ = t₁) (hx : compClass hW hHD (ψ t₁ x).1 = t₂),
      ((ψ t₂).symm ⟨(ψ t₁ x).1, hx⟩).1 = x.1 := by
    intro t₁ t₂ x ht hx
    subst ht
    exact congrArg Subtype.val ((ψ t₂).symm_apply_apply x)
  have hψ_right : ∀ (t₁ t₂ : ConnType N D) (y : {C : H.ConnectedComponent // compClass hW hHD C = t₁})
      (ht : t₂ = t₁) (hy : compClass hV hGD ((ψ t₁).symm y).1 = t₂),
      (ψ t₂ ⟨((ψ t₁).symm y).1, hy⟩).1 = y.1 := by
    intro t₁ t₂ y ht hy
    subst ht
    exact congrArg Subtype.val ((ψ t₂).apply_symm_apply y)
  let eC : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := fun C => (ψ (compClass hV hGD C) ⟨C, rfl⟩).1
      invFun := fun C => ((ψ (compClass hW hHD C)).symm ⟨C, rfl⟩).1
      left_inv := fun C => hψ_left _ _ ⟨C, rfl⟩ (ψ (compClass hV hGD C) ⟨C, rfl⟩).2 rfl
      right_inv := fun C => hψ_right _ _ ⟨C, rfl⟩ ((ψ (compClass hW hHD C)).symm ⟨C, rfl⟩).2 rfl }
  have heC_cls : ∀ C : G.ConnectedComponent, compClass hV hGD C = compClass hW hHD (eC C) := by
    intro C
    exact (ψ (compClass hV hGD C) ⟨C, rfl⟩).2.symm
  have hisoC : ∀ C : G.ConnectedComponent, Nonempty (C.toSimpleGraph ≃g (eC C).toSimpleGraph) :=
    fun C => (compClass_eq_iff hV hW hGD hHD C (eC C)).mp (heC_cls C)
  let φ := fun C => Classical.choice (hisoC C)
  let partG : V ≃ Σ C : G.ConnectedComponent, C :=
    { toFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      invFun := fun ⟨_, v⟩ => v.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨C, ⟨v, hv⟩⟩ => by
        have hv' : G.connectedComponentMk v = C := hv
        subst hv'; rfl }
  let partH : W ≃ Σ C : H.ConnectedComponent, C :=
    { toFun := fun w => ⟨H.connectedComponentMk w, ⟨w, rfl⟩⟩
      invFun := fun ⟨_, w⟩ => w.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨C, ⟨w, hw⟩⟩ => by
        have hw' : H.connectedComponentMk w = C := hw
        subst hw'; rfl }
  let eSigma : (Σ C : G.ConnectedComponent, C) ≃ (Σ C : H.ConnectedComponent, C) :=
    Equiv.sigmaCongr eC (fun C => (φ C).toEquiv)
  let eV : V ≃ W := partG.trans (eSigma.trans partH.symm)
  have hphi_eq : ∀ (C₁ C₂ : G.ConnectedComponent) (v : V) (h1 : v ∈ C₁) (h2 : v ∈ C₂),
      C₁ = C₂ → (φ C₁ ⟨v, h1⟩).val = (φ C₂ ⟨v, h2⟩).val := by
    intro C₁ C₂ v h1 h2 hc
    subst hc; rfl
  refine ⟨{
    toEquiv := eV
    map_rel_iff' := by
      intro u v
      change H.Adj (φ (G.connectedComponentMk u) ⟨u, rfl⟩).val
        (φ (G.connectedComponentMk v) ⟨v, rfl⟩).val ↔ G.Adj u v
      constructor
      · intro hadj
        have hcompH : eC (G.connectedComponentMk u) = eC (G.connectedComponentMk v) := by
          have h1 : H.connectedComponentMk (φ (G.connectedComponentMk u) ⟨u, rfl⟩).val =
              eC (G.connectedComponentMk u) := (φ (G.connectedComponentMk u) ⟨u, rfl⟩).2
          have h2 : H.connectedComponentMk (φ (G.connectedComponentMk v) ⟨v, rfl⟩).val =
              eC (G.connectedComponentMk v) := (φ (G.connectedComponentMk v) ⟨v, rfl⟩).2
          rw [← h1, ← h2]
          exact ConnectedComponent.eq.mpr hadj.reachable
        have hcompG : G.connectedComponentMk u = G.connectedComponentMk v := eC.injective hcompH
        set C := G.connectedComponentMk u
        have hvC : v ∈ C := hcompG.symm
        rw [hphi_eq (G.connectedComponentMk v) C v rfl hvC hcompG.symm] at hadj
        have hadj' : (eC C).toSimpleGraph.Adj (φ C ⟨u, rfl⟩) (φ C ⟨v, hvC⟩) :=
          (ConnectedComponent.toSimpleGraph_adj _ _ _).mpr hadj
        have hadjG : C.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hvC⟩ := (φ C).map_rel_iff.mp hadj'
        exact (ConnectedComponent.toSimpleGraph_adj _ _ _).mp hadjG
      · intro hadj
        have hcompG : G.connectedComponentMk u = G.connectedComponentMk v :=
          ConnectedComponent.eq.mpr hadj.reachable
        set C := G.connectedComponentMk u
        have hvC : v ∈ C := hcompG.symm
        rw [hphi_eq (G.connectedComponentMk v) C v rfl hvC hcompG.symm]
        have hadjC : C.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hvC⟩ :=
          (ConnectedComponent.toSimpleGraph_adj _ _ _).mpr hadj
        have hadjH : (eC C).toSimpleGraph.Adj (φ C ⟨u, rfl⟩) (φ C ⟨v, hvC⟩) :=
          (φ C).map_rel_iff.mpr hadjC
        exact (ConnectedComponent.toSimpleGraph_adj _ _ _).mp hadjH }⟩

abbrev DisjointV {N D : ℕ} (f : ConnType N D → ℕ) :=
  Σ t : ConnType N D, Fin (f t) × Fin (t.1.1 + 1)

def disjointGraph {N D : ℕ} (f : ConnType N D → ℕ) : SimpleGraph (DisjointV f) where
  Adj u v := ∃ ht : u.1 = v.1, u.2.1 = ht ▸ v.2.1 ∧ u.1.2.1.out.Adj u.2.2 (ht ▸ v.2.2)
  symm := ⟨fun ⟨t₁, k₁, v₁⟩ ⟨t₂, k₂, v₂⟩ ⟨ht, hk, hadj⟩ => by
    dsimp at ht hk hadj
    subst ht
    exact ⟨rfl, hk.symm, SimpleGraph.Adj.symm hadj⟩⟩
  loopless := ⟨fun u ⟨_, _, hadj⟩ => u.1.2.1.out.irrefl hadj⟩

lemma disjointGraph_adj_same {N D : ℕ} (f : ConnType N D → ℕ)
    (t : ConnType N D) (k₁ k₂ : Fin (f t)) (v₁ v₂ : Fin (t.1.1 + 1)) :
    (disjointGraph f).Adj ⟨t, k₁, v₁⟩ ⟨t, k₂, v₂⟩ ↔ k₁ = k₂ ∧ t.2.1.out.Adj v₁ v₂ := by
  constructor
  · rintro ⟨_, hk, hadj⟩; exact ⟨hk, hadj⟩
  · rintro ⟨rfl, hadj⟩; exact ⟨rfl, rfl, hadj⟩

lemma disjointGraph_maxDegree_le {N D : ℕ} (f : ConnType N D → ℕ) :
    (disjointGraph f).maxDegree ≤ D := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun ⟨t, k, v⟩ => ?_
  have hdeg : (disjointGraph f).degree ⟨t, k, v⟩ = t.2.1.out.degree v := by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w hw => by
      rw [SimpleGraph.mem_neighborFinset] at hw
      have ht : w.1 = t := hw.choose.symm
      exact ht ▸ w.2.2) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      rcases w with ⟨tw, kw, vw⟩
      have h1 : t = tw := hw.choose
      subst h1
      exact hw.choose_spec.2
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      rcases w₁ with ⟨t₁, k₁, v₁⟩; rcases w₂ with ⟨t₂, k₂, v₂⟩
      have h1 : t = t₁ := hw₁.choose
      have h2 : t = t₂ := hw₂.choose
      subst h1; subst h2
      have hk1 : k = k₁ := hw₁.choose_spec.1
      have hk2 : k = k₂ := hw₂.choose_spec.1
      subst hk1; subst hk2
      dsimp at heq
      subst heq
      rfl
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨t, k, w⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, rfl, hw⟩, rfl⟩
  rw [hdeg]
  exact (t.2.1.out.degree_le_maxDegree v).trans t.2.2.2

lemma disjointGraph_reachable_iff {N D : ℕ} (f : ConnType N D → ℕ)
    (u v : DisjointV f) :
    (disjointGraph f).Reachable u v ↔ ∃ ht : u.1 = v.1, u.2.1 = ht ▸ v.2.1 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | @cons a b c hab _ ih =>
      rcases a with ⟨ta, ka, va⟩; rcases b with ⟨tb, kb, vb⟩; rcases c with ⟨tc, kc, vc⟩
      rcases hab with ⟨ht1, hk1, _⟩
      rcases ih with ⟨ht2, hk2⟩
      dsimp at ht1 hk1 ht2 hk2
      subst ht1; subst ht2
      exact ⟨rfl, hk1.trans hk2⟩
  · rintro ⟨ht, hk⟩
    rcases u with ⟨t, k, v₁⟩; rcases v with ⟨t', k', v₂⟩
    dsimp at ht hk
    subst ht; subst hk
    obtain ⟨w⟩ := t.2.2.1 v₁ v₂
    let hhom : t.2.1.out →g disjointGraph f :=
      { toFun := fun x => ⟨t, k, x⟩
        map_rel' := fun hadj => ⟨rfl, rfl, hadj⟩ }
    exact ⟨w.map hhom⟩

lemma compMult_disjointGraph {N D n : ℕ} (hn : n ≤ N) (f : ConnType N D → ℕ)
    (hsum : ∑ t : ConnType N D, f t * (t.1.1 + 1) = n) :
    let hcard : Fintype.card (DisjointV f) ≤ N := by
      have hc : Fintype.card (DisjointV f) = n := by
        rw [Fintype.card_sigma]
        simp_rw [Fintype.card_prod, Fintype.card_fin]
        exact hsum
      omega
    compMult hcard (disjointGraph_maxDegree_le f) = f := by
  intro hcard
  funext t
  have hmult_eq : compMult hcard (disjointGraph_maxDegree_le f) t =
      Nat.card {C : (disjointGraph f).ConnectedComponent //
        compClass hcard (disjointGraph_maxDegree_le f) C = t} := by
    unfold compMult
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext C
    simp
  rw [hmult_eq]
  have hfin : f t = Nat.card (Fin (f t)) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hfin]
  symm
  have hmk_cls : ∀ (t₀ : ConnType N D) (k : Fin (f t₀)),
      compClass hcard (disjointGraph_maxDegree_le f)
        ((disjointGraph f).connectedComponentMk ⟨t₀, k, ⟨0, Nat.zero_lt_succ _⟩⟩) = t₀ := by
    intro t₀ k
    set C := (disjointGraph f).connectedComponentMk ⟨t₀, k, ⟨0, Nat.zero_lt_succ _⟩⟩
    have hiso : t₀.2.1.out ≃g C.toSimpleGraph :=
      { toFun := fun v => ⟨⟨t₀, k, v⟩,
          ConnectedComponent.eq.mpr ((disjointGraph_reachable_iff f _ _).mpr ⟨rfl, rfl⟩)⟩
        invFun := fun ⟨w, hw⟩ =>
          have hr : ∃ ht : w.1 = t₀, w.2.1 = ht ▸ k :=
            (disjointGraph_reachable_iff f w ⟨t₀, k, ⟨0, Nat.zero_lt_succ _⟩⟩).mp
              (ConnectedComponent.eq.mp hw)
          hr.choose ▸ w.2.2
        left_inv := fun v => by simp
        right_inv := fun ⟨⟨tw, kw, vw⟩, hw⟩ => by
          have hr : ∃ ht : tw = t₀, kw = ht ▸ k :=
            (disjointGraph_reachable_iff f ⟨tw, kw, vw⟩ ⟨t₀, k, ⟨0, Nat.zero_lt_succ _⟩⟩).mp
              (ConnectedComponent.eq.mp hw)
          have ht : tw = t₀ := hr.choose
          subst ht
          have hk : kw = k := hr.choose_spec
          subst hk
          rfl
        map_rel_iff' := by
          intro v₁ v₂
          rw [ConnectedComponent.toSimpleGraph_adj]
          change (disjointGraph f).Adj ⟨t₀, k, v₁⟩ ⟨t₀, k, v₂⟩ ↔ _
          rw [disjointGraph_adj_same]
          simp }
    have hcardC : Fintype.card C = t₀.1.1 + 1 := by
      rw [← Fintype.card_congr hiso.toEquiv, Fintype.card_fin]
    obtain ⟨fC⟩ := compClass_iso_out hcard (disjointGraph_maxDegree_le f) C
    refine connType_ext ?_ ⟨fC.trans hiso.symm⟩
    apply Fin.ext
    change Fintype.card C - 1 = t₀.1.1
    rw [hcardC]; omega
  refine Nat.card_congr (Equiv.ofBijective
    (fun k : Fin (f t) =>
      ⟨(disjointGraph f).connectedComponentMk ⟨t, k, ⟨0, Nat.zero_lt_succ _⟩⟩, hmk_cls t k⟩)
    ⟨?_, ?_⟩)
  · intro k₁ k₂ heq
    have hC : (disjointGraph f).connectedComponentMk ⟨t, k₁, ⟨0, Nat.zero_lt_succ _⟩⟩ =
        (disjointGraph f).connectedComponentMk ⟨t, k₂, ⟨0, Nat.zero_lt_succ _⟩⟩ :=
      congrArg Subtype.val heq
    have hr := (disjointGraph_reachable_iff f _ _).mp (ConnectedComponent.eq.mp hC)
    exact hr.choose_spec
  · rintro ⟨C, hC⟩
    obtain ⟨⟨t', k', v'⟩, hv'⟩ := C.nonempty_supp
    have hCeq : C = (disjointGraph f).connectedComponentMk ⟨t', k', ⟨0, Nat.zero_lt_succ _⟩⟩ := by
      have h1 : (disjointGraph f).connectedComponentMk ⟨t', k', v'⟩ = C := hv'
      rw [← h1]
      exact ConnectedComponent.eq.mpr ((disjointGraph_reachable_iff f _ _).mpr ⟨rfl, rfl⟩)
    have hcls : t' = t := by
      rw [← hmk_cls t' k', ← hCeq, hC]
    subst hcls
    exact ⟨k', Subtype.ext hCeq.symm⟩

lemma card_unlabelledLe_eq_card_multiset {N D n : ℕ} (hn : n ≤ N) :
    Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} =
      Nat.card {f : ConnType N D → ℕ // ∑ t : ConnType N D, f t * (t.1.1 + 1) = n} := by
  have hfinN : Fintype.card (Fin n) ≤ N := by rw [Fintype.card_fin]; exact hn
  refine Nat.card_congr (Equiv.ofBijective
    (fun q : {q : Unlabelled n // q.out.maxDegree ≤ D} =>
      ⟨compMult hfinN q.2, by
        have hs := compMult_sum hfinN q.2
        rwa [Fintype.card_fin] at hs⟩)
    ⟨?_, ?_⟩)
  · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
    have hmeq : compMult hfinN h₁ = compMult hfinN h₂ := congrArg Subtype.val heq
    apply Subtype.ext
    change q₁ = q₂
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound (iso_of_compMult_eq hfinN hfinN h₁ h₂ hmeq)
  · rintro ⟨f, hf⟩
    have hcardD : Fintype.card (DisjointV f) = n := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_prod, Fintype.card_fin]
      exact hf
    let e : Fin n ≃ DisjointV f := (Fintype.equivFinOfCardEq hcardD).symm
    let G : SimpleGraph (Fin n) := (disjointGraph f).comap e
    have hiso : G ≃g disjointGraph f := SimpleGraph.Iso.comap e (disjointGraph f)
    have hGD : G.maxDegree ≤ D := by
      rw [hiso.maxDegree_eq]; exact disjointGraph_maxDegree_le f
    let q : Unlabelled n := Quotient.mk (isoRel n) G
    have hqD : q.out.maxDegree ≤ D := by rw [out_maxDegree_eq']; exact hGD
    refine ⟨⟨q, hqD⟩, Subtype.ext ?_⟩
    obtain ⟨fq⟩ : Nonempty (q.out ≃g G) := Quotient.exact (Quotient.out_eq q)
    have hDle : Fintype.card (DisjointV f) ≤ N := by omega
    calc compMult hfinN hqD
        = compMult hDle (disjointGraph_maxDegree_le f) :=
          compMult_iso hfinN hDle hqD (disjointGraph_maxDegree_le f) (fq.trans hiso)
      _ = f := compMult_disjointGraph hn f hf

/-! Part 2B: Finite PowerSeries product, Euler transform, and Möbius inversion -/

noncomputable def geomSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if m ∣ k then 1 else 0

noncomputable def logDerivFactor (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k ≠ 0 ∧ m ∣ k then (m : ℚ) else 0

lemma X_mul_derivative_geomSeries {m : ℕ} (hm : 0 < m) :
    PowerSeries.X * PowerSeries.derivative ℚ (geomSeries m) =
      geomSeries m * logDerivFactor m := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul]
    simp [logDerivFactor, geomSeries]
  | succ k =>
    have hlhs : PowerSeries.coeff (k + 1) (PowerSeries.X * PowerSeries.derivative ℚ (geomSeries m)) =
        if m ∣ (k + 1) then ((k + 1 : ℕ) : ℚ) else 0 := by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [geomSeries, PowerSeries.coeff_mk]
      split_ifs <;> push_cast <;> ring
    rw [hlhs, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (geomSeries m) * PowerSeries.coeff b (logDerivFactor m)) (k + 1)]
    simp only [geomSeries, logDerivFactor, PowerSeries.coeff_mk]
    by_cases hd : m ∣ (k + 1)
    · rw [if_pos hd]
      rcases hd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        subst this; simp at hq
      have hsum : (∑ i ∈ Finset.range (k + 2),
          (if m ∣ i then (1 : ℚ) else 0) *
          (if k + 1 - i ≠ 0 ∧ m ∣ (k + 1 - i) then (m : ℚ) else 0)) =
          ∑ i ∈ (Finset.range (k + 2)).filter (fun i => m ∣ i ∧ i < k + 1), (m : ℚ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        by_cases hmi : m ∣ i
        · by_cases hlt : i < k + 1
          · have hsub : k + 1 - i ≠ 0 := by omega
            have hmd : m ∣ (k + 1 - i) := Nat.dvd_sub ⟨q, hq⟩ hmi
            simp [hmi, hlt, hsub, hmd]
          · have hsub : k + 1 - i = 0 := by omega
            simp [hmi, hlt, hsub]
        · simp [hmi]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range (k + 2)).filter (fun i => m ∣ i ∧ i < k + 1)).card = q := by
        have hqcard : (Finset.range q).card = q := Finset.card_range q
        rw [← hqcard]
        symm
        refine Finset.card_bij (fun r _ => m * r) ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_range] at hr
          rw [Finset.mem_filter, Finset.mem_range]
          have hlt : m * r < k + 1 := by
            rw [hq]; exact Nat.mul_lt_mul_of_pos_left hr hm
          exact ⟨by omega, dvd_mul_right m r, hlt⟩
        · intro r₁ _ r₂ _ h
          exact Nat.eq_of_mul_eq_mul_left hm h
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rcases hi.2.1 with ⟨r, rfl⟩
          refine ⟨r, Finset.mem_range.mpr ?_, rfl⟩
          have : m * r < m * q := by rw [← hq]; exact hi.2.2
          exact (Nat.mul_lt_mul_left hm).mp this
      rw [hcard, hq]
      push_cast
      ring
    · rw [if_neg hd]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases h1 : m ∣ i
      · by_cases h2 : k + 1 - i ≠ 0 ∧ m ∣ (k + 1 - i)
        · exfalso
          apply hd
          have hle : i ≤ k + 1 := by omega
          have hadd : i + (k + 1 - i) = k + 1 := Nat.add_sub_of_le hle
          rw [← hadd]
          exact dvd_add h1 h2.2
        · simp [h2]
      · simp [h1]

lemma X_mul_derivative_prod_geomSeries {ι : Type*} (s : Finset ι) (sz : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < sz i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, geomSeries (sz i)) =
      (∏ i ∈ s, geomSeries (sz i)) * ∑ i ∈ s, logDerivFactor (sz i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    have ha_pos : 0 < sz a := hpos a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < sz i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have h1 := X_mul_derivative_geomSeries ha_pos
    have h2 := ih hs_pos
    simp only [smul_eq_mul]
    linear_combination (∏ i ∈ s, geomSeries (sz i)) * h1 + geomSeries (sz a) * h2

lemma coeff_prod_geomSeries_eq_card {N D n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (∏ t : ConnType N D, geomSeries (t.1.1 + 1)) =
      (Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} : ℚ) := by
  rw [card_unlabelledLe_eq_card_multiset hn]
  rw [PowerSeries.coeff_prod]
  let S := (Finset.finsuppAntidiag (Finset.univ : Finset (ConnType N D)) n).filter
    fun l : ConnType N D →₀ ℕ => ∀ t : ConnType N D, (t.1.1 + 1) ∣ l t
  have hsum : (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (ConnType N D)) n,
      ∏ t : ConnType N D, PowerSeries.coeff (l t) (geomSeries (t.1.1 + 1))) = (S.card : ℚ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [geomSeries, PowerSeries.coeff_mk]
    by_cases hall : ∀ t : ConnType N D, (t.1.1 + 1) ∣ l t
    · rw [if_pos hall]
      have : ∀ t : ConnType N D, (if (t.1.1 + 1) ∣ l t then (1 : ℚ) else 0) = 1 :=
        fun t => if_pos (hall t)
      simp [this]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨t₀, ht₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
  rw [hsum]
  congr 1
  have hbij : ↥S ≃ {f : ConnType N D → ℕ // ∑ t : ConnType N D, f t * (t.1.1 + 1) = n} :=
    { toFun := fun ⟨l, hl⟩ =>
        ⟨fun t => l t / (t.1.1 + 1), by
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
          have hterm : ∀ t : ConnType N D, l t / (t.1.1 + 1) * (t.1.1 + 1) = l t :=
            fun t => Nat.div_mul_cancel (hl.2 t)
          simp_rw [hterm]
          exact hl.1.1⟩
      invFun := fun ⟨f, hf⟩ =>
        ⟨Finsupp.equivFunOnFinite.symm (fun t => f t * (t.1.1 + 1)), by
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
          refine ⟨⟨?_, fun t _ => Finset.mem_univ t⟩, fun t => ?_⟩
          · simp [hf]
          · simp [dvd_mul_left]⟩
      left_inv := fun ⟨l, hl⟩ => by
        rw [Finset.mem_filter] at hl
        apply Subtype.ext
        ext t
        simp [Nat.div_mul_cancel (hl.2 t)]
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext t
        simp [Nat.mul_div_cancel _ (Nat.succ_pos _)] }
  rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma euler_recurrence_true (D n : ℕ) (hn : 1 ≤ n) :
    ((n : ℕ) : ℚ) * (Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} : ℚ) =
      ∑ k ∈ Finset.Icc 1 n,
        (∑ d ∈ k.divisors, (d : ℚ) *
          (Nat.card {q : Unlabelled d // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ)) *
        (Nat.card {q : Unlabelled (n - k) // q.out.maxDegree ≤ D} : ℚ) := by
  let Q : PowerSeries ℚ := ∏ t : ConnType n D, geomSeries (t.1.1 + 1)
  let L : PowerSeries ℚ := ∑ t : ConnType n D, logDerivFactor (t.1.1 + 1)
  have hode : PowerSeries.X * PowerSeries.derivative ℚ Q = Q * L :=
    X_mul_derivative_prod_geomSeries Finset.univ (fun t : ConnType n D => t.1.1 + 1)
      (fun t _ => Nat.succ_pos _)
  have hcoeff := congrArg (PowerSeries.coeff n) hode
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hlhs : PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative ℚ Q) =
      ((m + 1 : ℕ) : ℚ) * (Nat.card {q : Unlabelled (m + 1) // q.out.maxDegree ≤ D} : ℚ) := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      coeff_prod_geomSeries_eq_card (le_refl (m + 1))]
    push_cast; ring
  rw [hlhs, PowerSeries.coeff_mul] at hcoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff a Q * PowerSeries.coeff b L) (m + 1)] at hcoeff
  have hLcoeff : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 →
      PowerSeries.coeff k L = ∑ d ∈ k.divisors, (d : ℚ) *
        (Nat.card {q : Unlabelled d // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ) := by
    intro k hk1 hk2
    dsimp [L]
    rw [map_sum]
    simp only [logDerivFactor, PowerSeries.coeff_mk]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ne_eq, not_false_eq_true, true_and]
    rw [Fintype.sum_sigma]
    have hfin : (∑ a : Fin (m + 1),
        ∑ _b : ConnUnlabelled (a.1 + 1) D, if a.1 + 1 ∣ k then ((a.1 + 1 : ℕ) : ℚ) else 0) =
        ∑ a : Fin (m + 1), if a.1 + 1 ∣ k then
          ((a.1 + 1 : ℕ) : ℚ) * (Nat.card (ConnUnlabelled (a.1 + 1) D) : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
      split_ifs <;> ring
    rw [hfin, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => a.1 + 1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Nat.mem_divisors.mpr ⟨ha.2, hk0⟩
    · intro a₁ _ a₂ _ h
      exact Fin.ext (by omega)
    · intro d hd
      rw [Nat.mem_divisors] at hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd.1
      refine ⟨⟨d - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
      have : d - 1 + 1 = d := by omega
      rw [this]; exact hd.1
    · intro a _
      rfl
  have hL0 : PowerSeries.coeff 0 L = 0 := by
    dsimp [L]; rw [map_sum]; simp [logDerivFactor]
  rw [hcoeff]
  have hswap : (∑ i ∈ Finset.range (m + 2),
      PowerSeries.coeff i Q * PowerSeries.coeff (m + 1 - i) L) =
      ∑ k ∈ Finset.Icc 1 (m + 1),
        PowerSeries.coeff k L * PowerSeries.coeff (m + 1 - k) Q := by
    rw [Finset.sum_range_succ, Nat.sub_self, hL0, mul_zero, add_zero]
    refine Finset.sum_bij (fun i _ => m + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨m + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have : m + 1 - (m + 1 - i) = i := by omega
      rw [this, mul_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [hLcoeff k hk.1 hk.2, coeff_prod_geomSeries_eq_card (by omega)]

lemma card_unlabelledLe_zero (D : ℕ) :
    Nat.card {q : Unlabelled 0 // q.out.maxDegree ≤ D} = 1 := by
  have hall_graph : ∀ G : SimpleGraph (Fin 0), G = ⊥ := fun G => by
    ext u; exact Fin.elim0 u
  have hall_q : ∀ q : Unlabelled 0, q = Quotient.mk (isoRel 0) ⊥ := fun q =>
    Quotient.inductionOn' q fun G => by rw [hall_graph G]
  let q₀ : Unlabelled 0 := Quotient.mk (isoRel 0) ⊥
  have hmax : q₀.out.maxDegree ≤ D := by
    have : q₀.out.maxDegree = 0 := by rw [SimpleGraph.maxDegree]; simp
    omega
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨q₀, hmax⟩, fun ⟨q, _⟩ => Subtype.ext (hall_q q)⟩

lemma eulerAux_eq_divisor_sum (D : ℕ)
    (hAll : ∀ n : ℕ, (Nat.card {q : Unlabelled n // q.out.maxDegree ≤ D} : ℚ) = allGraphCountQ D n) :
    ∀ n : ℕ, 1 ≤ n →
      eulerAux D n = ∑ d ∈ n.divisors, (d : ℚ) *
        (Nat.card {q : Unlabelled d // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hrec := euler_recurrence_true D (m + 1) (by omega)
    rw [hAll (m + 1)] at hrec
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, card_unlabelledLe_zero,
      Nat.cast_one, mul_one] at hrec
    have hsub : (∑ k ∈ Finset.Icc 1 m,
        (∑ d ∈ k.divisors, (d : ℚ) *
          (Nat.card {q : Unlabelled d // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ)) *
        (Nat.card {q : Unlabelled (m + 1 - k) // q.out.maxDegree ≤ D} : ℚ)) =
        ∑ k : Fin m, eulerAux D (k.1 + 1) * allGraphCountQ D (m - k.1) := by
      symm
      refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _
        rw [ih (k.1 + 1) (by omega) (by omega), hAll (m + 1 - (k.1 + 1))]
        have : m + 1 - (k.1 + 1) = m - k.1 := by omega
        rw [this]
    rw [hsub] at hrec
    unfold eulerAux
    linarith

lemma connGraphCountLe_eq (n D : ℕ)
    (hAll : ∀ m : ℕ, (Nat.card {q : Unlabelled m // q.out.maxDegree ≤ D} : ℚ) = allGraphCountQ D m) :
    (Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ) =
      connGraphCountLeQ D n := by
  by_cases hn : n = 0
  · subst hn
    unfold connGraphCountLeQ
    rw [if_pos rfl]
    have hempty : IsEmpty {q : Unlabelled 0 // q.out.Connected ∧ q.out.maxDegree ≤ D} :=
      ⟨fun ⟨q, hq, _⟩ => by
        obtain ⟨v⟩ := hq.nonempty
        exact Fin.elim0 v⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
  · unfold connGraphCountLeQ
    rw [if_neg hn]
    let f : ℕ → ℚ := fun d => (d : ℚ) *
      (Nat.card {q : Unlabelled d // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ)
    let g : ℕ → ℚ := eulerAux D
    have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := fun m hm =>
      (eulerAux_eq_divisor_sum D hAll m hm).symm
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℚ) (f := f) (g := g)).mp hfg
      n (Nat.pos_of_ne_zero hn)
    have hanti : (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * g x.2) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * g d := by
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        exact Nat.mem_divisors.mpr ⟨⟨x.1, by linarith⟩, hx.2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
        have hx2pos : 0 < x₁.2 := by
          by_contra h0
          have : x₁.2 = 0 := by omega
          rw [this, mul_zero] at hx₁
          exact hx₁.2 hx₁.1.symm
        have h1 : x₁.1 * x₁.2 = x₂.1 * x₁.2 := by rw [hx₁.1, heq, hx₂.1]
        have hf : x₁.1 = x₂.1 := Nat.eq_of_mul_eq_mul_right hx2pos h1
        exact Prod.ext hf heq
      · intro d hd
        rw [Nat.mem_divisors] at hd
        exact ⟨(n / d, d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hd.1, hd.2⟩, rfl⟩
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        have hx2pos : 0 < x.2 := by
          by_contra h0
          have : x.2 = 0 := by omega
          rw [this, mul_zero] at hx
          exact hx.2 hx.1.symm
        have hdiv : n / x.2 = x.1 := by
          rw [← hx.1, Nat.mul_div_cancel _ hx2pos]
        rw [hdiv]
    rw [hanti] at hinv
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    dsimp only [f, g] at hinv
    rw [hinv, mul_div_cancel_left₀ _ hnQ]

lemma connGraphCountEq_eq (n D : ℕ)
    (hAll : ∀ m d : ℕ, (Nat.card {q : Unlabelled m // q.out.maxDegree ≤ d} : ℚ) = allGraphCountQ d m) :
    (Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree = D} : ℚ) =
      connGraphCountEqQ D n := by
  cases D with
  | zero =>
    unfold connGraphCountEqQ
    rw [← connGraphCountLe_eq n 0 (fun m => hAll m 0)]
    congr 1
    refine Nat.card_congr
      { toFun := fun ⟨q, hc, hd⟩ => ⟨q, hc, by omega⟩
        invFun := fun ⟨q, hc, hd⟩ => ⟨q, hc, by omega⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  | succ D =>
    dsimp only [connGraphCountEqQ]
    rw [← connGraphCountLe_eq n (D + 1) (fun m => hAll m (D + 1)),
        ← connGraphCountLe_eq n D (fun m => hAll m D)]
    let S₁ := Finset.univ.filter fun q : Unlabelled n => q.out.Connected ∧ q.out.maxDegree ≤ D
    let S₂ := Finset.univ.filter fun q : Unlabelled n => q.out.Connected ∧ q.out.maxDegree = D + 1
    let S := Finset.univ.filter fun q : Unlabelled n => q.out.Connected ∧ q.out.maxDegree ≤ D + 1
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
    have hunion : S = S₁ ∪ S₂ := by
      ext q
      simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : q.out.Connected
      · simp only [hc, true_and]; omega
      · simp [hc]
    have hcard : S.card = S₁.card + S₂.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hconv : ∀ P : Unlabelled n → Prop,
        Nat.card {q : Unlabelled n // P q} = (Finset.univ.filter P).card := by
      intro P
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 : (Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree ≤ D + 1} : ℚ) =
        (S.card : ℚ) := by
      rw [hconv]; congr 1; congr 1; ext q; simp [S]
    have h2 : (Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree ≤ D} : ℚ) =
        (S₁.card : ℚ) := by
      rw [hconv]; congr 1; congr 1; ext q; simp [S₁]
    have h3 : (Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree = D + 1} : ℚ) =
        (S₂.card : ℚ) := by
      rw [hconv]; congr 1; congr 1; ext q; simp [S₂]
    have hcardQ : (S.card : ℚ) = (S₁.card : ℚ) + (S₂.card : ℚ) := by exact_mod_cast hcard
    rw [h1, h2, h3]
    linarith

/-! Part 2C: Exponential generating function identity -/

lemma coeff_polyaLogSeries (D : ℕ)
    (hAll : ∀ m : ℕ, (Nat.card {q : Unlabelled m // q.out.maxDegree ≤ D} : ℚ) = allGraphCountQ D m)
    (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (polyaLogSeries D) = eulerAux D n / (n : ℚ) := by
  have hn0 : n ≠ 0 := by omega
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  simp only [polyaLogSeries, PowerSeries.coeff_mk, if_neg hn0, connGraphSeries]
  rw [eulerAux_eq_divisor_sum D hAll n hn]
  have hterm : ∀ k ∈ n.divisors,
      connGraphCountLeQ D (n / k) / (k : ℚ) =
        (((n / k : ℕ) : ℚ) * connGraphCountLeQ D (n / k)) / (n : ℚ) := by
    intro k hk
    rw [Nat.mem_divisors] at hk
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk.1 (by omega)
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    have hmul : ((n / k : ℕ) : ℚ) * (k : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hk.1
    field_simp [hkQ, hnQ]
    rw [← hmul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  refine Finset.sum_bij (fun k _ => n / k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Nat.mem_divisors] at hk ⊢
    exact ⟨Nat.div_dvd_of_dvd hk.1, hk.2⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Nat.mem_divisors] at hk₁ hk₂
    have h1 := Nat.div_mul_cancel hk₁.1
    have h2 := Nat.div_mul_cancel hk₂.1
    have hpos : 0 < n / k₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hk₂.1)
      (Nat.pos_of_dvd_of_pos hk₂.1 (by omega))
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩, ?_⟩
    exact Nat.div_div_self hd.1 hn0
  · intro k _
    rw [connGraphCountLe_eq (n / k) D hAll]

lemma allGraphSeries_eq_exp (D : ℕ)
    (hAll : ∀ m : ℕ, (Nat.card {q : Unlabelled m // q.out.maxDegree ≤ D} : ℚ) = allGraphCountQ D m) :
    allGraphSeries D = (PowerSeries.exp ℚ).subst (polyaLogSeries D) := by
  let G : PowerSeries ℚ := allGraphSeries D
  let L : PowerSeries ℚ := polyaLogSeries D
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [G, allGraphSeries, PowerSeries.coeff_mk, ← hAll 0, card_unlabelledLe_zero, Nat.cast_one]
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [L, polyaLogSeries]
  have hSubL : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  have hSubNegL : PowerSeries.HasSubst (-L) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hL0])
  have hdG : PowerSeries.derivative ℚ G = G * PowerSeries.derivative ℚ L := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a G * PowerSeries.coeff b (PowerSeries.derivative ℚ L)) n]
    have hLderiv : ∀ b : ℕ,
        PowerSeries.coeff b (PowerSeries.derivative ℚ L) = eulerAux D (b + 1) := by
      intro b
      rw [PowerSeries.coeff_derivative, coeff_polyaLogSeries D hAll (b + 1) (by omega)]
      have hb : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
      push_cast
      field_simp
    simp_rw [hLderiv]
    have hdef : eulerAux D (n + 1) =
        ((n + 1 : ℕ) : ℚ) * allGraphCountQ D (n + 1) -
          ∑ k : Fin n, eulerAux D (k.1 + 1) * allGraphCountQ D (n - k.1) := by
      rw [eulerAux]
    have hGcoeff : ∀ a, PowerSeries.coeff a G = allGraphCountQ D a := fun a => by
      simp [G, allGraphSeries]
    simp_rw [hGcoeff]
    have hsum_eq : (∑ i ∈ Finset.range (n + 1), allGraphCountQ D i * eulerAux D (n - i + 1)) =
        eulerAux D (n + 1) + ∑ k : Fin n, eulerAux D (k.1 + 1) * allGraphCountQ D (n - k.1) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, ← hAll 0, card_unlabelledLe_zero,
        Nat.cast_one, one_mul, add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun k _ => n - k.1 - 1) ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_range]; omega
      · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨⟨n - i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _
        have h1 : n - (n - k.1 - 1 + 1) + 1 = k.1 + 1 := by omega
        have h2 : n - k.1 - 1 + 1 = n - k.1 := by omega
        rw [h1, h2, mul_comm]
    rw [hsum_eq, hdef]
    push_cast
    ring
  let E : PowerSeries ℚ := (PowerSeries.exp ℚ).subst L
  let Einv : PowerSeries ℚ := (PowerSeries.exp ℚ).subst (-L)
  have hdE : PowerSeries.derivative ℚ E = E * PowerSeries.derivative ℚ L := by
    dsimp [E]
    rw [PowerSeries.derivative_subst hSubL, PowerSeries.derivative_exp]
  have hdEinv : PowerSeries.derivative ℚ Einv = -(Einv * PowerSeries.derivative ℚ L) := by
    dsimp [Einv]
    rw [PowerSeries.derivative_subst hSubNegL, PowerSeries.derivative_exp, map_neg]
    ring
  have hconst_subst_exp : ∀ (A : PowerSeries ℚ), PowerSeries.constantCoeff A = 0 →
      PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst A) = 1 := by
    intro A hA0
    have hSubA : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero' hA0
    change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst A) = 1
    rw [PowerSeries.constantCoeff_subst hSubA]
    have hsupp : ∀ d : ℕ, d ≠ 0 →
        PowerSeries.coeff d (PowerSeries.exp ℚ) • MvPowerSeries.constantCoeff (A ^ d) = 0 := by
      intro d hd
      have hApow : MvPowerSeries.constantCoeff (A ^ d) = 0 := by
        change PowerSeries.constantCoeff (A ^ d) = 0
        rw [map_pow, hA0, zero_pow hd]
      rw [hApow, smul_zero]
    rw [finsum_eq_single _ 0 hsupp]
    simp
  have hE0 : PowerSeries.constantCoeff E = 1 := hconst_subst_exp L hL0
  have hEinv0 : PowerSeries.constantCoeff Einv = 1 := hconst_subst_exp (-L) (by simp [hL0])
  have eq_one_of_deriv_zero : ∀ H : PowerSeries ℚ,
      PowerSeries.derivative ℚ H = 0 → PowerSeries.constantCoeff H = 1 → H = 1 := by
    intro H hdH hH0
    ext n
    cases n with
    | zero => simpa using hH0
    | succ k =>
      have hk := congrArg (PowerSeries.coeff k) hdH
      rw [PowerSeries.coeff_derivative, map_zero] at hk
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      have h0 : PowerSeries.coeff (k + 1) H = 0 := (mul_eq_zero.mp hk).resolve_right hne
      rw [h0, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
  have hGEinv : G * Einv = 1 := by
    refine eq_one_of_deriv_zero (G * Einv) ?_ ?_
    · rw [Derivation.leibniz, hdG, hdEinv]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, hG0, hEinv0, mul_one]
  have hEEinv : E * Einv = 1 := by
    refine eq_one_of_deriv_zero (E * Einv) ?_ ?_
    · rw [Derivation.leibniz, hdE, hdEinv]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, hE0, hEinv0, mul_one]
  calc G = G * 1 := (mul_one G).symm
    _ = G * (Einv * E) := by rw [mul_comm Einv E, hEEinv]
    _ = (G * Einv) * E := (mul_assoc G Einv E).symm
    _ = 1 * E := by rw [hGEinv]
    _ = E := one_mul E

end OMA.P_mo_353308_c3

theorem OMA.solution : type_of% @OMA.S_mo_353308_c3.main := by
  refine ⟨fun n D => ?_, fun D => ?_⟩
  · exact ⟨OMA.P_mo_353308_c3.allGraphCount_eq n D,
      OMA.P_mo_353308_c3.connGraphCountLe_eq n D
        (fun m => OMA.P_mo_353308_c3.allGraphCount_eq m D),
      OMA.P_mo_353308_c3.connGraphCountEq_eq n D
        OMA.P_mo_353308_c3.allGraphCount_eq⟩
  · exact OMA.P_mo_353308_c3.allGraphSeries_eq_exp D
      (fun m => OMA.P_mo_353308_c3.allGraphCount_eq m D)
