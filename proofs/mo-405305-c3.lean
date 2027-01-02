import OMAStatements.S_mo_405305_c3

namespace OMA.P_mo_405305_c3

open OMA.S_mo_405305_c3

section DynkinBasics

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma generated_mem {E : Finset (Finset Ω)} {A : Finset Ω} (hA : A ∈ E) :
    generated E A :=
  fun _ _ hE => hE A hA

lemma generated_univ (E : Finset (Finset Ω)) : generated E Finset.univ :=
  fun _ hD _ => hD.1

lemma generated_compl {E : Finset (Finset Ω)} {A : Finset Ω} (hA : generated E A) :
    generated E Aᶜ :=
  fun D hD hE => hD.2.1 A (hA D hD hE)

lemma generated_empty (E : Finset (Finset Ω)) : generated E ∅ := by
  have h := generated_compl (generated_univ E)
  simpa using h

lemma generated_union {E : Finset (Finset Ω)} {A B : Finset Ω}
    (hA : generated E A) (hB : generated E B) (hdisj : Disjoint A B) :
    generated E (A ∪ B) :=
  fun D hD hE => hD.2.2 A (hA D hD hE) B (hB D hD hE) hdisj

lemma generated_sdiff {E : Finset (Finset Ω)} {A B : Finset Ω}
    (hA : generated E A) (hB : generated E B) (hBA : B ⊆ A) :
    generated E (A \ B) := by
  have hdisj : Disjoint Aᶜ B := by
    rw [Finset.disjoint_left]
    intro x hxAc hxB
    exact (Finset.mem_compl.mp hxAc) (hBA hxB)
  have heq : A \ B = (Aᶜ ∪ B)ᶜ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    tauto
  rw [heq]
  exact generated_compl (generated_union (generated_compl hA) hB hdisj)

lemma generated_biUnion {ι : Type*} [DecidableEq ι] {E : Finset (Finset Ω)}
    (s : Finset ι) (f : ι → Finset Ω)
    (hf : ∀ i ∈ s, generated E (f i))
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    generated E (s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using generated_empty E
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert]
    apply generated_union
    · exact hf a (Finset.mem_insert_self a t)
    · apply ih
      · intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      · exact hdisj.subset (Finset.subset_insert a t)
    · rw [Finset.disjoint_biUnion_right]
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) hne

end DynkinBasics

section Part1

def xPt (k : ℕ) (i : Fin k) : Fin (3 * k) := ⟨3 * i.1, by omega⟩
def yPt (k : ℕ) (i : Fin k) : Fin (3 * k) := ⟨3 * i.1 + 1, by omega⟩
def zPt (k : ℕ) (i : Fin k) : Fin (3 * k) := ⟨3 * i.1 + 2, by omega⟩

def pairA (k : ℕ) (i : Fin k) : Finset (Fin (3 * k)) := {xPt k i, yPt k i}
def pairB (k : ℕ) (i : Fin k) : Finset (Fin (3 * k)) := {yPt k i, zPt k i}

def expE (k : ℕ) : Finset (Finset (Fin (3 * k))) :=
  Finset.univ.image (pairA k) ∪ Finset.univ.image (pairB k)

def pickPt (k : ℕ) (c : Fin k → Bool) (i : Fin k) : Fin (3 * k) :=
  if c i then xPt k i else zPt k i

def minSet (k : ℕ) (c : Fin k → Bool) : Finset (Fin (3 * k)) :=
  Finset.univ.image (pickPt k c)

def score (k : ℕ) (i : Fin k) (A : Finset (Fin (3 * k))) : ℤ :=
  (if xPt k i ∈ A then 1 else 0) -
  (if yPt k i ∈ A then 1 else 0) +
  (if zPt k i ∈ A then 1 else 0)

def invDynkin (k : ℕ) : Set (Finset (Fin (3 * k))) :=
  {A | ∀ i j : Fin k, score k i A = score k j A}

lemma pairA_inj (k : ℕ) : Function.Injective (pairA k) := by
  intro i j h
  have hx : xPt k i ∈ pairA k j := by
    rw [← h]
    simp [pairA]
  simp only [pairA, Finset.mem_insert, Finset.mem_singleton, xPt, yPt, Fin.ext_iff] at hx
  ext
  omega

lemma pairB_inj (k : ℕ) : Function.Injective (pairB k) := by
  intro i j h
  have hz : zPt k i ∈ pairB k j := by
    rw [← h]
    simp [pairB]
  simp only [pairB, Finset.mem_insert, Finset.mem_singleton, yPt, zPt, Fin.ext_iff] at hz
  ext
  omega

lemma expE_card (k : ℕ) : (expE k).card = 2 * k := by
  unfold expE
  have hdisj : Disjoint (Finset.univ.image (pairA k)) (Finset.univ.image (pairB k)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨j, _, hEq⟩
    have hx : xPt k i ∈ pairB k j := by
      rw [hEq]
      simp [pairA]
    simp only [pairB, Finset.mem_insert, Finset.mem_singleton, xPt, yPt, zPt, Fin.ext_iff] at hx
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (pairA_inj k),
    Finset.card_image_of_injective _ (pairB_inj k), Finset.card_univ, Fintype.card_fin]
  omega

lemma minSet_inj (k : ℕ) : Function.Injective (minSet k) := by
  intro c1 c2 h
  funext i
  have hmem : pickPt k c1 i ∈ minSet k c2 := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  unfold pickPt at hj
  cases h1 : c1 i <;> cases h2 : c2 j <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, xPt, zPt, Fin.ext_iff] at hj
  · have hij : i = j := Fin.ext (by omega)
    rw [hij, h2]
  · omega
  · omega
  · have hij : i = j := Fin.ext (by omega)
    rw [hij, h2]

lemma invDynkin_isDynkin (k : ℕ) : IsDynkin (invDynkin k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [score]
  · intro A hA i j
    have h1 : ∀ p : Fin (3 * k),
        (if p ∈ Aᶜ then (1 : ℤ) else 0) = 1 - (if p ∈ A then 1 else 0) := by
      intro p
      by_cases hp : p ∈ A <;> simp [hp]
    have hcomp : ∀ r : Fin k, score k r Aᶜ = 1 - score k r A := by
      intro r
      unfold score
      rw [h1 (xPt k r), h1 (yPt k r), h1 (zPt k r)]
      omega
    rw [hcomp i, hcomp j, hA i j]
  · intro A hA B hB hdisj i j
    have h1 : ∀ p : Fin (3 * k),
        (if p ∈ A ∪ B then (1 : ℤ) else 0) =
        (if p ∈ A then 1 else 0) + (if p ∈ B then 1 else 0) := by
      intro p
      by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B
      · exact (Finset.disjoint_left.mp hdisj hpA hpB).elim
      · simp [hpA, hpB]
      · simp [hpA, hpB]
      · simp [hpA, hpB]
    have hadd : ∀ r : Fin k, score k r (A ∪ B) = score k r A + score k r B := by
      intro r
      unfold score
      rw [h1 (xPt k r), h1 (yPt k r), h1 (zPt k r)]
      omega
    rw [hadd i, hadd j, hA i j, hB i j]

lemma expE_subset_invDynkin (k : ℕ) : ∀ B ∈ expE k, B ∈ invDynkin k := by
  intro B hB
  rcases Finset.mem_union.mp hB with hB | hB
  · rcases Finset.mem_image.mp hB with ⟨m, _, rfl⟩
    have h0 : ∀ r : Fin k, score k r (pairA k m) = 0 := by
      intro r
      unfold score pairA
      simp only [Finset.mem_insert, Finset.mem_singleton, xPt, yPt, zPt, Fin.ext_iff]
      by_cases hrm : r.1 = m.1
      · split_ifs <;> omega
      · split_ifs <;> omega
    intro i j
    rw [h0 i, h0 j]
  · rcases Finset.mem_image.mp hB with ⟨m, _, rfl⟩
    have h0 : ∀ r : Fin k, score k r (pairB k m) = 0 := by
      intro r
      unfold score pairB
      simp only [Finset.mem_insert, Finset.mem_singleton, xPt, yPt, zPt, Fin.ext_iff]
      by_cases hrm : r.1 = m.1
      · split_ifs <;> omega
      · split_ifs <;> omega
    intro i j
    rw [h0 i, h0 j]

lemma minSet_generated (k : ℕ) (c : Fin k → Bool) : generated (expE k) (minSet k c) := by
  let f : Fin k → Finset (Fin (3 * k)) := fun i => if c i then pairB k i else pairA k i
  have hf_gen : ∀ i ∈ (Finset.univ : Finset (Fin k)), generated (expE k) (f i) := by
    intro i _
    apply generated_mem
    unfold f expE
    cases c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · simp only [↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hf_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint f := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have hdiv : ∀ (r : Fin k), p ∈ f r → p.1 / 3 = r.1 := by
      intro r hr
      unfold f at hr
      cases hcr : c r <;> simp only [hcr, Bool.false_eq_true, ↓reduceIte, pairA, pairB,
        Finset.mem_insert, Finset.mem_singleton, xPt, yPt, zPt, Fin.ext_iff] at hr <;> omega
    exact hij (Fin.ext ((hdiv i hp1).symm.trans (hdiv j hp2)))
  have hU : generated (expE k) (Finset.univ.biUnion f) :=
    generated_biUnion Finset.univ f hf_gen hf_disj
  have heq : (Finset.univ.biUnion f)ᶜ = minSet k c := by
    ext p
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists,
      minSet, Finset.mem_image]
    let r : Fin k := ⟨p.1 / 3, by omega⟩
    constructor
    · intro hp
      refine ⟨r, ?_⟩
      have hpr := hp r
      unfold f at hpr
      unfold pickPt
      cases hcr : c r <;> simp only [hcr, Bool.false_eq_true, ↓reduceIte, pairA, pairB,
        Finset.mem_insert, Finset.mem_singleton, xPt, yPt, zPt, Fin.ext_iff, r] at hpr ⊢ <;> omega
    · rintro ⟨j, hj⟩ i hi
      unfold f at hi
      unfold pickPt at hj
      cases hci : c i <;> cases hcj : c j <;>
        simp only [hci, hcj, Bool.false_eq_true, ↓reduceIte, pairA, pairB,
          Finset.mem_insert, Finset.mem_singleton, xPt, yPt, zPt, Fin.ext_iff] at hi hj
      · have hij : i = j := Fin.ext (by omega)
        subst hij; rw [hci] at hcj; omega
      · have hij : i = j := Fin.ext (by omega)
        subst hij; rw [hci] at hcj; cases hcj
      · have hij : i = j := Fin.ext (by omega)
        subst hij; rw [hci] at hcj; cases hcj
      · have hij : i = j := Fin.ext (by omega)
        subst hij; omega
  rw [← heq]
  exact generated_compl hU

lemma minSet_isMinNonempty (k : ℕ) (hk : 1 ≤ k) (c : Fin k → Bool) :
    IsMinNonempty (expE k) (minSet k c) := by
  refine ⟨minSet_generated k c, ?_, ?_⟩
  · exact ⟨pickPt k c ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro B hBgen hBne hBsub
    have hBinv : B ∈ invDynkin k := hBgen (invDynkin k) (invDynkin_isDynkin k) (expE_subset_invDynkin k)
    have hscore : ∀ i : Fin k, score k i B = if pickPt k c i ∈ B then 1 else 0 := by
      intro i
      have hy : yPt k i ∉ B := by
        intro hyB
        have hyM := hBsub hyB
        rcases Finset.mem_image.mp hyM with ⟨j, _, hj⟩
        unfold pickPt at hj
        cases hcj : c j <;> simp only [hcj, Bool.false_eq_true, ↓reduceIte, xPt, yPt, zPt, Fin.ext_iff] at hj <;> omega
      unfold score pickPt
      cases hci : c i
      · simp only [Bool.false_eq_true, ↓reduceIte, hy]
        have hx : xPt k i ∉ B := by
          intro hxB
          rcases Finset.mem_image.mp (hBsub hxB) with ⟨j, _, hj⟩
          unfold pickPt at hj
          cases hcj : c j <;> simp only [hcj, Bool.false_eq_true, ↓reduceIte, xPt, zPt, Fin.ext_iff] at hj
          · omega
          · have hij : i = j := Fin.ext (by omega)
            rw [hij, hcj] at hci; cases hci
        simp only [hx, ↓reduceIte]
        split_ifs <;> omega
      · simp only [↓reduceIte, hy]
        have hz : zPt k i ∉ B := by
          intro hzB
          rcases Finset.mem_image.mp (hBsub hzB) with ⟨j, _, hj⟩
          unfold pickPt at hj
          cases hcj : c j <;> simp only [hcj, Bool.false_eq_true, ↓reduceIte, xPt, zPt, Fin.ext_iff] at hj
          · have hij : i = j := Fin.ext (by omega)
            rw [hij, hcj] at hci; cases hci
          · omega
        simp only [hz, ↓reduceIte]
        split_ifs <;> omega
    rcases hBne with ⟨p, hpB⟩
    rcases Finset.mem_image.mp (hBsub hpB) with ⟨i0, _, rfl⟩
    have hi0 : score k i0 B = 1 := by rw [hscore i0, if_pos hpB]
    apply Finset.Subset.antisymm hBsub
    intro q hqM
    rcases Finset.mem_image.mp hqM with ⟨j, _, rfl⟩
    have hj : score k j B = 1 := (hBinv j i0).trans hi0
    rw [hscore j] at hj
    by_contra hnot
    rw [if_neg hnot] at hj
    omega

theorem part1 :
    ∀ k : ℕ, 1 ≤ k →
      ∃ E : Finset (Finset (Fin (3 * k))),
        E.card = 2 * k ∧
        ∃ S : Finset (Finset (Fin (3 * k))),
          2 ^ k ≤ S.card ∧ ∀ A ∈ S, IsMinNonempty E A := by
  intro k hk
  refine ⟨expE k, expE_card k, Finset.univ.image (minSet k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (minSet_inj k), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨c, _, rfl⟩
    exact minSet_isMinNonempty k hk c

end Part1

section DynkinVerificationChar

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma atom_decomp (M : Finset (Finset Ω))
    (hmin : ∀ A : Finset Ω, A ∈ M ↔ IsMinNonempty M A) :
    ∀ X : Finset Ω, generated M X →
      ∃ T : Finset (Finset Ω), T ⊆ M ∧ (T : Set (Finset Ω)).PairwiseDisjoint id ∧
        T.biUnion id = X := by
  classical
  intro X
  induction hcard : X.card using Nat.strong_induction_on generalizing X with
  | h m ih =>
    intro hX
    by_cases hXe : X = ∅
    · subst hXe
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
      let cand : Finset (Finset Ω) :=
        Finset.univ.filter fun B => generated M B ∧ B.Nonempty ∧ B ⊆ X
      have hcand_ne : cand.Nonempty :=
        ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, hXne, Finset.Subset.refl _⟩⟩
      obtain ⟨A, hA_cand, hA_min⟩ := Finset.exists_min_image cand Finset.card hcand_ne
      obtain ⟨_, hAgen, hAne, hAX⟩ := Finset.mem_filter.mp hA_cand
      have hA_isMin : IsMinNonempty M A := by
        refine ⟨hAgen, hAne, ?_⟩
        intro B hBgen hBne hBA
        have hB_cand : B ∈ cand :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBgen, hBne, hBA.trans hAX⟩
        exact Finset.eq_of_subset_of_card_le hBA (hA_min B hB_cand)
      have hAM : A ∈ M := (hmin A).mpr hA_isMin
      have hrem_gen : generated M (X \ A) := generated_sdiff hX hAgen hAX
      have hrem_lt : (X \ A).card < m := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hAX]
        have h1 : 0 < A.card := Finset.card_pos.mpr hAne
        have h2 : A.card ≤ X.card := Finset.card_le_card hAX
        omega
      obtain ⟨T', hT'M, hT'disj, hT'eq⟩ := ih (X \ A).card hrem_lt (X \ A) rfl hrem_gen
      refine ⟨insert A T', Finset.insert_subset_iff.mpr ⟨hAM, hT'M⟩, ?_, ?_⟩
      · intro B hB C hC hBC
        have hA_disj_T' : ∀ D ∈ T', Disjoint A D := by
          intro D hD
          have hDsub : D ⊆ X \ A := by
            rw [← hT'eq]
            exact Finset.subset_biUnion_of_mem id hD
          exact disjoint_sdiff_self_right.mono_right hDsub
        rcases Finset.mem_insert.mp hB with rfl | hB'
        · rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact (hBC rfl).elim
          · exact hA_disj_T' C hC'
        · rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact (hA_disj_T' B hB').symm
          · exact hT'disj hB' hC' hBC
      · simp only [Finset.biUnion_insert, id_eq, hT'eq, Finset.union_sdiff_of_subset hAX]

theorem minNonempty_self_iff (M : Finset (Finset Ω))
    (hne : ∀ A ∈ M, A.Nonempty)
    (hanti : ∀ A ∈ M, ∀ B ∈ M, A ⊆ B → A = B) :
    (∀ A : Finset Ω, A ∈ M ↔ IsMinNonempty M A) ↔
    (∀ S : Finset (Finset Ω), S ⊆ M → (S : Set (Finset Ω)).PairwiseDisjoint id →
      (∀ B ∈ M, ∃ A ∈ S, ¬ Disjoint A B) → S.biUnion id = Finset.univ) := by
  classical
  constructor
  · intro hmin S hSM hSdisj hSmax
    have hUgen : generated M (S.biUnion id) :=
      generated_biUnion S id (fun A hA => generated_mem (hSM hA)) hSdisj
    have hUc_gen : generated M (S.biUnion id)ᶜ := generated_compl hUgen
    by_contra hne_univ
    have hUc_ne : (S.biUnion id)ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne_univ
      have := congrArg (fun X => Xᶜ) hemp
      simpa using this
    obtain ⟨T, hTM, _, hTeq⟩ := atom_decomp M hmin (S.biUnion id)ᶜ hUc_gen
    have hTne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty] at hTe
      subst hTe
      simp at hTeq
      exact hUc_ne.ne_empty hTeq.symm
    rcases hTne with ⟨B, hBT⟩
    have hBM : B ∈ M := hTM hBT
    obtain ⟨A, hAS, hnotdisj⟩ := hSmax B hBM
    have hBsub : B ⊆ (S.biUnion id)ᶜ := by
      rw [← hTeq]
      exact Finset.subset_biUnion_of_mem id hBT
    have hAsub : A ⊆ S.biUnion id := Finset.subset_biUnion_of_mem id hAS
    exact hnotdisj (disjoint_compl_right.mono hAsub hBsub)
  · intro hmax
    let D : Set (Finset Ω) :=
      {X | ∃ T : Finset (Finset Ω), T ⊆ M ∧ (T : Set (Finset Ω)).PairwiseDisjoint id ∧
        T.biUnion id = X}
    have hD_compl : ∀ X ∈ D, Xᶜ ∈ D := by
      rintro X ⟨T, hTM, hTdisj, rfl⟩
      let exts : Finset (Finset (Finset Ω)) :=
        M.powerset.filter fun S => T ⊆ S ∧ (S : Set (Finset Ω)).PairwiseDisjoint id
      have hexts_ne : exts.Nonempty :=
        ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTM, Finset.Subset.refl _, hTdisj⟩⟩
      obtain ⟨S, hS_exts, hS_maxcard⟩ := Finset.exists_max_image exts Finset.card hexts_ne
      obtain ⟨hSM_pow, hTS, hSdisj⟩ := Finset.mem_filter.mp hS_exts
      have hSM : S ⊆ M := Finset.mem_powerset.mp hSM_pow
      have hSmax : ∀ B ∈ M, ∃ A ∈ S, ¬ Disjoint A B := by
        intro B hBM
        by_contra hall
        push_neg at hall
        have hBnotS : B ∉ S := by
          intro hBS
          have hd := hall B hBS
          exact (hne B hBM).ne_empty (disjoint_self.mp hd)
        have hS' : insert B S ∈ exts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset_iff.mpr ⟨hBM, hSM⟩), hTS.trans (Finset.subset_insert B S), ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · rcases Finset.mem_insert.mp hY with rfl | hY'
            · exact (hXY rfl).elim
            · exact (hall Y hY').symm
          · rcases Finset.mem_insert.mp hY with rfl | hY'
            · exact hall X hX'
            · exact hSdisj hX' hY' hXY
        have hle := hS_maxcard (insert B S) hS'
        rw [Finset.card_insert_of_notMem hBnotS] at hle
        omega
      have hSuniv : S.biUnion id = Finset.univ := hmax S hSM hSdisj hSmax
      refine ⟨S \ T, Finset.sdiff_subset.trans hSM, hSdisj.subset Finset.sdiff_subset, ?_⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, id_eq, Finset.mem_compl, not_exists, not_and]
      constructor
      · rintro ⟨A, ⟨hAS, hAnT⟩, hxA⟩ B hBT hxB
        have hBS : B ∈ S := hTS hBT
        have hAB : A ≠ B := fun h => hAnT (h ▸ hBT)
        exact Finset.disjoint_left.mp (hSdisj hAS hBS hAB) hxA hxB
      · intro hnotT
        have hxU : x ∈ S.biUnion id := by rw [hSuniv]; exact Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hxU with ⟨A, hAS, hxA⟩
        exact ⟨A, ⟨hAS, fun hAT => hnotT A hAT hxA⟩, hxA⟩
    have hD_dyn : IsDynkin D := by
      refine ⟨?_, hD_compl, ?_⟩
      · have hemp : (∅ : Finset Ω) ∈ D := ⟨∅, Finset.empty_subset _, by simp, by simp⟩
        simpa using hD_compl ∅ hemp
      · rintro X ⟨T1, hT1M, hT1d, rfl⟩ Y ⟨T2, hT2M, hT2d, rfl⟩ hXY
        refine ⟨T1 ∪ T2, Finset.union_subset hT1M hT2M, ?_, ?_⟩
        · intro A hA B hB hAB
          have hcross : ∀ A1 ∈ T1, ∀ B2 ∈ T2, Disjoint A1 B2 := fun A1 hA1 B2 hB2 =>
            hXY.mono (Finset.subset_biUnion_of_mem id hA1)
              (Finset.subset_biUnion_of_mem id hB2)
          rcases Finset.mem_union.mp hA with hA1 | hA2
          · rcases Finset.mem_union.mp hB with hB1 | hB2
            · exact hT1d hA1 hB1 hAB
            · exact hcross A hA1 B hB2
          · rcases Finset.mem_union.mp hB with hB1 | hB2
            · exact (hcross B hB1 A hA2).symm
            · exact hT2d hA2 hB2 hAB
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_union, id_eq]
          constructor
          · rintro ⟨a, ha | ha, hx⟩
            · exact Or.inl ⟨a, ha, hx⟩
            · exact Or.inr ⟨a, ha, hx⟩
          · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
            · exact ⟨a, Or.inl ha, hx⟩
            · exact ⟨a, Or.inr ha, hx⟩
    have hM_D : ∀ B ∈ M, B ∈ D := fun B hBM =>
      ⟨{B}, Finset.singleton_subset_iff.mpr hBM, by simp, by simp⟩
    intro A
    constructor
    · intro hAM
      refine ⟨generated_mem hAM, hne A hAM, ?_⟩
      intro B hBgen hBne hBA
      obtain ⟨T, hTM, _, rfl⟩ := hBgen D hD_dyn hM_D
      have hTne : T.Nonempty := by
        by_contra hTe
        rw [Finset.not_nonempty_iff_eq_empty] at hTe
        subst hTe
        simp at hBne
      rcases hTne with ⟨C, hCT⟩
      have hCA : C ⊆ A := (Finset.subset_biUnion_of_mem id hCT).trans hBA
      have heqCA : C = A := hanti C (hTM hCT) A hAM hCA
      exact Finset.Subset.antisymm hBA (heqCA ▸ Finset.subset_biUnion_of_mem id hCT)
    · rintro ⟨hAgen, hAne, hAmin⟩
      obtain ⟨T, hTM, _, hTeq⟩ := hAgen D hD_dyn hM_D
      have hTne : T.Nonempty := by
        by_contra hTe
        rw [Finset.not_nonempty_iff_eq_empty] at hTe
        subst hTe
        simp at hTeq
        exact hAne.ne_empty hTeq.symm
      rcases hTne with ⟨C, hCT⟩
      have hCA : C ⊆ A := hTeq ▸ Finset.subset_biUnion_of_mem id hCT
      have heqCA : C = A := hAmin C (generated_mem (hTM hCT)) (hne C (hTM hCT)) hCA
      exact heqCA ▸ hTM hCT

end DynkinVerificationChar

section Normalization

lemma evalLit_neg {n : ℕ} (a : Fin n → Bool) (l : Lit n) :
    evalLit a l.neg = !(evalLit a l) := by
  unfold evalLit Lit.neg
  cases l.pos <;> simp

lemma liftLit_var_lt (n : ℕ) (l : Lit n) : (liftLit n l).var.1 < n := l.var.2

lemma padLit_var_ge (n : ℕ) (k : Fin 6) (pos : Bool) : (padLit n k pos).var.1 = n + k.1 := rfl

lemma liftLit_ne_padLit (n : ℕ) (l : Lit n) (k : Fin 6) (pos : Bool) :
    (liftLit n l).var ≠ (padLit n k pos).var := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [liftLit, padLit] at h1
  omega

lemma padLit_var_eq (n : ℕ) (k1 k2 : Fin 6) (b1 b2 : Bool) :
    (padLit n k1 b1).var = (padLit n k2 b2).var ↔ k1 = k2 := by
  simp only [padLit, Fin.ext_iff]
  omega

lemma expandClause_len_le (n : ℕ) (c : Clause n) : (expandClause n c).length ≤ 4 := by
  unfold expandClause
  dsimp only
  split_ifs
  · simp
  · generalize hls : [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup = ls
    cases ls with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t2 =>
        cases t2 with
        | nil => simp
        | cons d t3 =>
          cases t3 with
          | nil => simp
          | cons e t4 => simp

lemma padClauses_len (n : ℕ) : (padClauses n).length = 8 + 2 * n := by
  unfold padClauses
  simp [List.length_flatMap, List.length_finRange]
  omega

lemma normClauses_len_le (n : ℕ) (φ : Formula n) :
    (normClauses n φ).length ≤ 4 * φ.length + 2 * n + 8 := by
  have h2 : (φ.flatMap (expandClause n)).length ≤ 4 * φ.length := by
    induction φ with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hc := expandClause_len_le n c
      omega
  unfold normClauses
  have h1 : (φ.flatMap (expandClause n) ++ padClauses n).dedup.length ≤
      (φ.flatMap (expandClause n) ++ padClauses n).length :=
    (List.dedup_sublist _).length_le
  rw [List.length_append, padClauses_len] at h1
  omega

lemma expandClause_valid (n : ℕ) (c : Clause n) (C : Finset (Lit (n + 6)))
    (hC : C ∈ expandClause n c) :
    C.card = 3 ∧ ∀ l1 ∈ C, ∀ l2 ∈ C, l1.var = l2.var → l1 = l2 := by
  unfold expandClause at hC
  dsimp only at hC
  split_ifs at hC with htaut
  · simp at hC
  · push_neg at htaut
    rcases htaut with ⟨h12, h13, h23⟩
    have hnd : [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup.Nodup :=
      List.nodup_dedup _
    have hsub : ∀ x ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup,
        x = liftLit n c.1 ∨ x = liftLit n c.2.1 ∨ x = liftLit n c.2.2 := by
      intro x hx
      rw [List.mem_dedup] at hx
      simpa using hx
    have hvar_lt : ∀ x ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup, x.var.1 < n := by
      intro x hx
      rcases hsub x hx with rfl | rfl | rfl <;> exact liftLit_var_lt n _
    have hvar_inj : ∀ x ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup,
        ∀ y ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup,
        x.var = y.var → x = y := by
      intro x hx y hy hxy
      by_contra hne
      have hneg : x.neg = y := by
        cases x with | mk vx px =>
        cases y with | mk vy py =>
        simp only at hxy
        subst hxy
        unfold Lit.neg
        cases px <;> cases py <;> simp_all
      have hneg_symm : y.neg = x := by
        cases x with | mk vx px =>
        cases y with | mk vy py =>
        simp only at hxy
        subst hxy
        unfold Lit.neg
        cases px <;> cases py <;> simp_all
      rcases hsub x hx with rfl | rfl | rfl <;>
        rcases hsub y hy with rfl | rfl | rfl
      · exact hne rfl
      · exact h12 hneg
      · exact h13 hneg
      · exact h12 hneg_symm
      · exact hne rfl
      · exact h23 hneg
      · exact h13 hneg_symm
      · exact h23 hneg_symm
      · exact hne rfl
    generalize hls : [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup = ls at hC hnd hvar_lt hvar_inj
    cases ls with
    | nil => simp at hC
    | cons a t =>
      cases t with
      | nil =>
        have ha : a.var.1 < n := hvar_lt a (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl | rfl <;>
        · refine ⟨?_, ?_⟩
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · intro h; rw [Finset.mem_singleton] at h; have := congrArg (fun x => x.var.1) h; simp [padLit] at this
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by have := congrArg (fun x => x.var.1) h; simp [padLit] at this; omega,
                     fun h => by have := congrArg (fun x => x.var.1) h; simp [padLit] at this; omega⟩
          · intro l1 hl1 l2 hl2 hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2
            rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl <;>
              first | rfl | (exfalso; have := congrArg Fin.val hv; simp [padLit] at this; try omega)
      | cons b t2 =>
        cases t2 with
        | nil =>
          have ha : a.var.1 < n := hvar_lt a (by simp)
          have hb : b.var.1 < n := hvar_lt b (by simp)
          have hab_ne : a ≠ b := by
            simp only [List.nodup_cons, List.mem_singleton] at hnd
            exact hnd.1
          have hab_var : a.var ≠ b.var := fun hv => hab_ne (hvar_inj a (by simp) b (by simp) hv)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;>
          · refine ⟨?_, ?_⟩
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · intro h; rw [Finset.mem_singleton] at h; have := congrArg (fun x => x.var.1) h; simp [padLit] at this; omega
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hab_ne, fun h => by have := congrArg (fun x => x.var.1) h; simp [padLit] at this; omega⟩
            · intro l1 hl1 l2 hl2 hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2
              rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl <;>
                first | rfl | exact (hab_var hv).elim | exact (hab_var hv.symm).elim |
                  (exfalso; have := congrArg Fin.val hv; simp [padLit] at this; omega)
        | cons d t3 =>
          cases t3 with
          | nil =>
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
            rcases hnd with ⟨⟨hab_ne, had_ne⟩, ⟨hbd_ne, _⟩⟩
            have hab_var : a.var ≠ b.var := fun hv => hab_ne (hvar_inj a (by simp) b (by simp) hv)
            have had_var : a.var ≠ d.var := fun hv => had_ne (hvar_inj a (by simp) d (by simp) hv)
            have hbd_var : b.var ≠ d.var := fun hv => hbd_ne (hvar_inj b (by simp) d (by simp) hv)
            simp only [List.mem_singleton] at hC
            subst hC
            refine ⟨?_, ?_⟩
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hbd_ne]
              · simp [hab_ne, had_ne]
            · intro l1 hl1 l2 hl2 hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2
              rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl <;>
                first | rfl | exact (hab_var hv).elim | exact (hab_var hv.symm).elim |
                  exact (had_var hv).elim | exact (had_var hv.symm).elim |
                  exact (hbd_var hv).elim | exact (hbd_var hv.symm).elim
          | cons e t4 => simp at hC

lemma padClauses_valid (n : ℕ) (C : Finset (Lit (n + 6))) (hC : C ∈ padClauses n) :
    C.card = 3 ∧ ∀ l1 ∈ C, ∀ l2 ∈ C, l1.var = l2.var → l1 = l2 := by
  unfold padClauses at hC
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at hC
  have aux_triple : ∀ (a b d : Lit (n + 6)), a.var ≠ b.var → a.var ≠ d.var → b.var ≠ d.var →
      ({a, b, d} : Finset (Lit (n + 6))).card = 3 ∧
      ∀ l1 ∈ ({a, b, d} : Finset (Lit (n + 6))), ∀ l2 ∈ ({a, b, d} : Finset (Lit (n + 6))),
        l1.var = l2.var → l1 = l2 := by
    intro a b d hab had hbd
    have h1 : a ≠ b := fun h => hab (congrArg Lit.var h)
    have h2 : a ≠ d := fun h => had (congrArg Lit.var h)
    have h3 : b ≠ d := fun h => hbd (congrArg Lit.var h)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h3]
      · simp [h1, h2]
    · intro l1 hl1 l2 hl2 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2
      rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl <;>
        first | rfl | exact (hab hv).elim | exact (hab hv.symm).elim |
          exact (had hv).elim | exact (had hv.symm).elim |
          exact (hbd hv).elim | exact (hbd hv.symm).elim
  rcases hC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
  all_goals
    apply aux_triple
    all_goals
      intro hv
      have := congrArg Fin.val hv
      simp [padLit, liftLit] at this
      try omega

lemma normClauses_valid (n : ℕ) (φ : Formula n) (C : Finset (Lit (n + 6)))
    (hC : C ∈ normClauses n φ) :
    C.card = 3 ∧ ∀ l1 ∈ C, ∀ l2 ∈ C, l1.var = l2.var → l1 = l2 := by
  unfold normClauses at hC
  rw [List.mem_dedup, List.mem_append] at hC
  rcases hC with hC | hC
  · rcases List.mem_flatMap.mp hC with ⟨c, _, hc⟩
    exact expandClause_valid n c C hc
  · exact padClauses_valid n C hC

lemma normClauses_mem_of_pad (n : ℕ) (φ : Formula n) (C : Finset (Lit (n + 6)))
    (hC : C ∈ padClauses n) : C ∈ normClauses n φ := by
  unfold normClauses
  rw [List.mem_dedup, List.mem_append]
  exact Or.inr hC

lemma normClauses_all_lits (n : ℕ) (φ : Formula n) (l : Lit (n + 6)) :
    ∃ C ∈ normClauses n φ, l ∈ C := by
  by_cases hlt : l.var.1 < n
  · let i : Fin n := ⟨l.var.1, hlt⟩
    cases hpos : l.pos
    · refine ⟨{padLit n 0 true, padLit n 1 true, liftLit n ⟨i, false⟩}, ?_, ?_⟩
      · apply normClauses_mem_of_pad
        unfold padClauses
        rw [List.mem_append]
        right
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
      · have hl : l = liftLit n ⟨i, false⟩ := by
          cases l with | mk v p =>
          simp only at hpos
          subst hpos
          simp [liftLit, i]
        rw [hl]
        simp
    · refine ⟨{padLit n 0 true, padLit n 1 true, liftLit n ⟨i, true⟩}, ?_, ?_⟩
      · apply normClauses_mem_of_pad
        unfold padClauses
        rw [List.mem_append]
        right
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
      · have hl : l = liftLit n ⟨i, true⟩ := by
          cases l with | mk v p =>
          simp only at hpos
          subst hpos
          simp [liftLit, i]
        rw [hl]
        simp
  · have hge : n ≤ l.var.1 := Nat.le_of_not_lt hlt
    have hk : l.var.1 - n < 6 := by omega
    have hkl : ∃ k : Fin 6, l = padLit n k l.pos := by
      cases l with | mk v p =>
      simp only at hge hk
      refine ⟨⟨v.1 - n, hk⟩, ?_⟩
      simp only [padLit, Lit.mk.injEq, Fin.ext_iff, and_true]
      omega
    rcases hkl with ⟨k, hl⟩
    rw [hl]
    fin_cases k <;> cases l.pos
    · exact ⟨{padLit n 0 false, padLit n 1 false, padLit n 3 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 2 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 false, padLit n 1 false, padLit n 3 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 2 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 2 false},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 2 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 false, padLit n 1 false, padLit n 3 false},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 false, padLit n 1 false, padLit n 3 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 4 false},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 4 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 5 false},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩
    · exact ⟨{padLit n 0 true, padLit n 1 true, padLit n 5 true},
        normClauses_mem_of_pad n φ _ (by simp [padClauses]), by simp⟩

lemma normClauses_not_all (n : ℕ) (φ : Formula n) (l : Lit (n + 6)) :
    ∃ C ∈ normClauses n φ, l ∉ C := by
  let C1 : Finset (Lit (n + 6)) := {padLit n 0 true, padLit n 1 true, padLit n 2 true}
  let C2 : Finset (Lit (n + 6)) := {padLit n 0 false, padLit n 1 false, padLit n 3 true}
  have hC1 : C1 ∈ normClauses n φ := normClauses_mem_of_pad n φ C1 (by simp [padClauses, C1])
  have hC2 : C2 ∈ normClauses n φ := normClauses_mem_of_pad n φ C2 (by simp [padClauses, C2])
  by_cases h1 : l ∈ C1
  · refine ⟨C2, hC2, ?_⟩
    intro h2
    simp only [C1, C2, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      first | (have := congrArg Lit.pos h; simp [padLit] at this; done) |
        (have := congrArg (fun x => x.var.1) h; simp [padLit] at this)
  · exact ⟨C1, hC1, h1⟩

lemma normClauses_ge_two (n : ℕ) (φ : Formula n) : 2 ≤ (normClauses n φ).length := by
  let C1 : Finset (Lit (n + 6)) := {padLit n 0 true, padLit n 1 true, padLit n 2 true}
  let C2 : Finset (Lit (n + 6)) := {padLit n 0 false, padLit n 1 false, padLit n 3 true}
  have hC1 : C1 ∈ normClauses n φ := normClauses_mem_of_pad n φ C1 (by simp [padClauses, C1])
  have hC2 : C2 ∈ normClauses n φ := normClauses_mem_of_pad n φ C2 (by simp [padClauses, C2])
  have hne : C1 ≠ C2 := by
    intro h
    have hm : padLit n 0 true ∈ C2 := by rw [← h]; simp [C1]
    simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 | h1
    · have := congrArg Lit.pos h1; simp [padLit] at this
    · have := congrArg (fun x => x.var.1) h1; simp [padLit] at this
    · have := congrArg (fun x => x.var.1) h1; simp [padLit] at this
  obtain ⟨j1, hj1_lt, hj1⟩ := List.getElem_of_mem hC1
  obtain ⟨j2, hj2_lt, hj2⟩ := List.getElem_of_mem hC2
  have hjne : j1 ≠ j2 := by
    intro h; subst h; exact hne (hj1.symm.trans hj2)
  omega

lemma normClauses_equisat (n : ℕ) (φ : Formula n) :
    Satisfiable φ ↔
      ∃ a : Fin (n + 6) → Bool, ∀ C ∈ normClauses n φ, ∃ l ∈ C, evalLit a l = true := by
  constructor
  · rintro ⟨a, ha⟩
    let a' : Fin (n + 6) → Bool := fun x =>
      if h : x.1 < n then a ⟨x.1, h⟩ else decide (x.1 = n)
    have ha'_lift : ∀ l : Lit n, evalLit a' (liftLit n l) = evalLit a l := by
      intro l
      unfold evalLit liftLit a'
      simp [l.var.2]
    have ha'_y1 : evalLit a' (padLit n 0 true) = true := by
      unfold evalLit padLit a'
      have hnot : ¬ (n + 0 < n) := by omega
      simp [hnot]
    have ha'_ny2 : evalLit a' (padLit n 1 false) = true := by
      unfold evalLit padLit a'
      have hnot : ¬ (n + 1 < n) := by omega
      have hne : ¬ (n + 1 = n) := by omega
      simp [hnot, hne]
    refine ⟨a', ?_⟩
    intro C hC
    unfold normClauses at hC
    rw [List.mem_dedup, List.mem_append] at hC
    rcases hC with hC | hC
    · rcases List.mem_flatMap.mp hC with ⟨c, hcφ, hcC⟩
      have hcsat := ha c hcφ
      unfold expandClause at hcC
      dsimp only at hcC
      split_ifs at hcC with htaut
      · simp at hcC
      · have hmem_dedup : ∀ x, x ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup ↔
            x = liftLit n c.1 ∨ x = liftLit n c.2.1 ∨ x = liftLit n c.2.2 := by
          intro x; simp [List.mem_dedup]
        have hex_ls : ∃ l ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup,
            evalLit a' l = true := by
          rcases hcsat with h | h | h
          · exact ⟨liftLit n c.1, (hmem_dedup _).mpr (Or.inl rfl), by rw [ha'_lift]; exact h⟩
          · exact ⟨liftLit n c.2.1, (hmem_dedup _).mpr (Or.inr (Or.inl rfl)), by rw [ha'_lift]; exact h⟩
          · exact ⟨liftLit n c.2.2, (hmem_dedup _).mpr (Or.inr (Or.inr rfl)), by rw [ha'_lift]; exact h⟩
        generalize [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup = ls at hcC hex_ls
        cases ls with
        | nil => simp at hcC
        | cons x t =>
          cases t with
          | nil =>
            rcases hex_ls with ⟨l, hl, hlt⟩
            simp only [List.mem_singleton] at hl; subst hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcC
            rcases hcC with rfl | rfl | rfl | rfl <;> exact ⟨l, by simp, hlt⟩
          | cons y t2 =>
            cases t2 with
            | nil =>
              rcases hex_ls with ⟨l, hl, hlt⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hcC
              rcases hcC with rfl | rfl <;> rcases hl with rfl | rfl <;> exact ⟨l, by simp, hlt⟩
            | cons z t3 =>
              cases t3 with
              | nil =>
                rcases hex_ls with ⟨l, hl, hlt⟩
                simp only [List.mem_singleton] at hcC; subst hcC
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> exact ⟨l, by simp, hlt⟩
              | cons w t4 => simp at hcC
    · unfold padClauses at hC
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_finRange, true_and] at hC
      rcases hC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
      · exact ⟨padLit n 1 false, by simp, ha'_ny2⟩
      · exact ⟨padLit n 1 false, by simp, ha'_ny2⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
      · exact ⟨padLit n 0 true, by simp, ha'_y1⟩
  · rintro ⟨a', ha'⟩
    let a : Fin n → Bool := fun i => a' ⟨i.1, by omega⟩
    have ha_lift : ∀ l : Lit n, evalLit a' (liftLit n l) = evalLit a l := by
      intro l
      rfl
    refine ⟨a, ?_⟩
    intro c hcφ
    by_cases htaut : (liftLit n c.1).neg = liftLit n c.2.1 ∨
        (liftLit n c.1).neg = liftLit n c.2.2 ∨ (liftLit n c.2.1).neg = liftLit n c.2.2
    · rcases htaut with h | h | h
      · have h1 := evalLit_neg a' (liftLit n c.1)
        rw [h, ha_lift, ha_lift] at h1
        cases hv : evalLit a c.1 <;> simp [hv] at h1 ⊢ <;> simp [h1]
      · have h1 := evalLit_neg a' (liftLit n c.1)
        rw [h, ha_lift, ha_lift] at h1
        cases hv : evalLit a c.1 <;> simp [hv] at h1 ⊢ <;> simp [h1]
      · have h1 := evalLit_neg a' (liftLit n c.2.1)
        rw [h, ha_lift, ha_lift] at h1
        cases hv : evalLit a c.2.1 <;> simp [hv] at h1 ⊢ <;> simp [h1]
    · have hexp_mem : ∀ C ∈ expandClause n c, C ∈ normClauses n φ := by
        intro C hC
        unfold normClauses
        rw [List.mem_dedup, List.mem_append]
        exact Or.inl (List.mem_flatMap.mpr ⟨c, hcφ, hC⟩)
      have hls_sub : ∀ x ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup,
          x = liftLit n c.1 ∨ x = liftLit n c.2.1 ∨ x = liftLit n c.2.2 := by
        intro x hx; rw [List.mem_dedup] at hx; simpa using hx
      have hls_len : [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup.length ≤ 3 :=
        (List.dedup_sublist _).length_le
      have hls_ne : [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup ≠ [] := by
        intro hemp
        have hm : liftLit n c.1 ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup := by
          rw [List.mem_dedup]; simp
        rw [hemp] at hm; simp at hm
      have hgoal_of_ls : (∃ l ∈ [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup,
          evalLit a' l = true) →
          evalLit a c.1 = true ∨ evalLit a c.2.1 = true ∨ evalLit a c.2.2 = true := by
        rintro ⟨l, hl, hlt⟩
        rcases hls_sub l hl with rfl | rfl | rfl
        · exact Or.inl (by rwa [← ha_lift])
        · exact Or.inr (Or.inl (by rwa [← ha_lift]))
        · exact Or.inr (Or.inr (by rwa [← ha_lift]))
      apply hgoal_of_ls
      have hexp_eq : expandClause n c =
          let ls := [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup
          let y5 := padLit n 4 true
          let ny5 := padLit n 4 false
          let y6 := padLit n 5 true
          let ny6 := padLit n 5 false
          match ls with
          | [x, y, z] => [{x, y, z}]
          | [x, y] => [{x, y, y5}, {x, y, ny5}]
          | [x] => [{x, y5, y6}, {x, y5, ny6}, {x, ny5, y6}, {x, ny5, ny6}]
          | _ => [] := by
        unfold expandClause
        dsimp only
        rw [if_neg htaut]
        rfl
      generalize [liftLit n c.1, liftLit n c.2.1, liftLit n c.2.2].dedup = ls at hls_len hls_ne hexp_eq
      cases ls with
      | nil => exact (hls_ne rfl).elim
      | cons x t =>
        cases t with
        | nil =>
          -- Choose the sign of y5 and y6 that evaluates to false under a'
          cases hy5 : a' ⟨n + 4, by omega⟩ <;> cases hy6 : a' ⟨n + 5, by omega⟩
          · obtain ⟨l, hl, hlt⟩ := ha' {x, padLit n 4 true, padLit n 5 true}
              (hexp_mem _ (by rw [hexp_eq]; simp))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl
            · exact ⟨l, by simp, hlt⟩
            · simp [evalLit, padLit, hy5] at hlt
            · simp [evalLit, padLit, hy6] at hlt
          · obtain ⟨l, hl, hlt⟩ := ha' {x, padLit n 4 true, padLit n 5 false}
              (hexp_mem _ (by rw [hexp_eq]; simp))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl
            · exact ⟨l, by simp, hlt⟩
            · simp [evalLit, padLit, hy5] at hlt
            · simp [evalLit, padLit, hy6] at hlt
          · obtain ⟨l, hl, hlt⟩ := ha' {x, padLit n 4 false, padLit n 5 true}
              (hexp_mem _ (by rw [hexp_eq]; simp))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl
            · exact ⟨l, by simp, hlt⟩
            · simp [evalLit, padLit, hy5] at hlt
            · simp [evalLit, padLit, hy6] at hlt
          · obtain ⟨l, hl, hlt⟩ := ha' {x, padLit n 4 false, padLit n 5 false}
              (hexp_mem _ (by rw [hexp_eq]; simp))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl
            · exact ⟨l, by simp, hlt⟩
            · simp [evalLit, padLit, hy5] at hlt
            · simp [evalLit, padLit, hy6] at hlt
        | cons y t2 =>
          cases t2 with
          | nil =>
            cases hy5 : a' ⟨n + 4, by omega⟩
            · obtain ⟨l, hl, hlt⟩ := ha' {x, y, padLit n 4 true}
                (hexp_mem _ (by rw [hexp_eq]; simp))
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl
              · exact ⟨l, by simp, hlt⟩
              · exact ⟨l, by simp, hlt⟩
              · simp [evalLit, padLit, hy5] at hlt
            · obtain ⟨l, hl, hlt⟩ := ha' {x, y, padLit n 4 false}
                (hexp_mem _ (by rw [hexp_eq]; simp))
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl
              · exact ⟨l, by simp, hlt⟩
              · exact ⟨l, by simp, hlt⟩
              · simp [evalLit, padLit, hy5] at hlt
          | cons z t3 =>
            cases t3 with
            | nil =>
              obtain ⟨l, hl, hlt⟩ := ha' {x, y, z} (hexp_mem _ (by rw [hexp_eq]; simp))
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl
              · exact ⟨l, by simp, hlt⟩
              · exact ⟨l, by simp, hlt⟩
              · exact ⟨l, by simp, hlt⟩
            | cons w t4 => simp at hls_len; omega

end Normalization

section GraphAndCliques

lemma graphVerts_len_le (n : ℕ) (cs : List (Finset (Lit n))) :
    (graphVerts n cs).length ≤ 2 * n + cs.length * (2 * n + 1) := by
  unfold graphVerts
  rw [List.length_append]
  have h1 : ((List.finRange n).flatMap (fun i => [GVert.lit (m := cs.length) i true, GVert.lit i false])).length = 2 * n := by
    simp [List.length_flatMap, List.length_finRange]
    omega
  have h2 : ((List.finRange cs.length).flatMap fun j =>
      GVert.cls j ::
        ((List.finRange n).filter (fun k => !varInClause cs[j] k)).flatMap
          (fun k => [GVert.aux j k true, GVert.aux j k false])).length ≤ cs.length * (2 * n + 1) := by
    rw [List.length_flatMap]
    have hbound : ∀ j ∈ List.finRange cs.length,
        (GVert.cls j :: ((List.finRange n).filter (fun k => !varInClause cs[j] k)).flatMap
          (fun k => [GVert.aux j k true, GVert.aux j k false])).length ≤ 2 * n + 1 := by
      intro j _
      simp only [List.length_cons, List.length_nil, List.length_flatMap, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have hf : ((List.finRange n).filter (fun k => !varInClause cs[j] k)).length ≤ n := by
        calc ((List.finRange n).filter _).length ≤ (List.finRange n).length := List.length_filter_le _ _
          _ = n := List.length_finRange
      omega
    calc ((List.finRange cs.length).map _).sum
        ≤ ((List.finRange cs.length).map (fun _ => 2 * n + 1)).sum :=
          List.sum_le_sum hbound
      _ = cs.length * (2 * n + 1) := by simp [List.length_finRange]
  omega

lemma mem_graphVerts_iff {n : ℕ} (cs : List (Finset (Lit n))) (v : GVert n cs.length) :
    v ∈ graphVerts n cs ↔
      match v with
      | .lit _ _ => True
      | .cls _ => True
      | .aux j k _ => varInClause cs[j] k = false := by
  unfold graphVerts
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  cases v with
  | lit i b =>
    simp only [iff_true]
    left
    refine ⟨i, List.mem_finRange i, ?_⟩
    cases b <;> simp
  | cls j =>
    simp only [iff_true]
    right
    exact ⟨j, List.mem_finRange j, by simp⟩
  | aux j k b =>
    constructor
    · rintro (⟨i, _, hi⟩ | ⟨j', _, hj'⟩)
      · simp at hi
      · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_filter,
          List.mem_finRange, true_and, Bool.not_eq_true'] at hj'
        rcases hj' with ⟨k', hk', hb⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, GVert.aux.injEq] at hb
        rcases hb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> exact hk'
    · intro h
      right
      refine ⟨j, List.mem_finRange j, ?_⟩
      simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_filter,
        List.mem_finRange, true_and, Bool.not_eq_true']
      refine ⟨k, h, ?_⟩
      cases b <;> simp

lemma graphAdj_irrefl {n : ℕ} (cs : List (Finset (Lit n))) (v : GVert n cs.length) :
    graphAdj cs v v = false := by
  cases v <;> simp [graphAdj]

lemma graphAdj_symm {n : ℕ} (cs : List (Finset (Lit n))) (v w : GVert n cs.length) :
    graphAdj cs v w = graphAdj cs w v := by
  cases v <;> cases w <;> simp [graphAdj, eq_comm, ne_comm]

lemma extendClique_mem_of_init {α : Type} [DecidableEq α] (V : List α) (adj : α → α → Bool)
    (init : List α) : ∀ x ∈ init, x ∈ extendClique V adj init := by
  unfold extendClique
  induction V generalizing init with
  | nil => intro x hx; exact hx
  | cons u us ih =>
    intro x hx
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact List.mem_cons_of_mem u hx
    · exact hx

lemma extendClique_subset_V {α : Type} [DecidableEq α] (V : List α) (adj : α → α → Bool)
    (W : List α) (init : List α) (hVW : ∀ u ∈ V, u ∈ W) (hinit : ∀ x ∈ init, x ∈ W) :
    ∀ x ∈ extendClique V adj init, x ∈ W := by
  unfold extendClique
  induction V generalizing init with
  | nil => exact hinit
  | cons u us ih =>
    simp only [List.foldl_cons]
    apply ih _ (fun v hv => hVW v (List.mem_cons_of_mem u hv))
    intro x hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hVW x (List.mem_cons_self ..)
      · exact hinit x hx'
    · exact hinit x hx

lemma extendClique_isClique {α : Type} [DecidableEq α] (V : List α) (adj : α → α → Bool)
    (hsymm : ∀ x y, adj x y = adj y x)
    (init : List α) (hinit : ∀ x ∈ init, ∀ y ∈ init, x ≠ y → adj x y = true) :
    ∀ x ∈ extendClique V adj init, ∀ y ∈ extendClique V adj init, x ≠ y → adj x y = true := by
  unfold extendClique
  induction V generalizing init with
  | nil => exact hinit
  | cons u us ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs with hall
    · rw [List.all_eq_true] at hall
      intro x hx y hy hxy
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact hall y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rw [hsymm]; exact hall x hx'
        · exact hinit x hx' y hy' hxy
    · exact hinit

lemma extendClique_maximal {α : Type} [DecidableEq α] (V : List α) (adj : α → α → Bool)
    (init : List α) :
    ∀ u ∈ V, (∀ x ∈ extendClique V adj init, adj u x = true) → u ∈ extendClique V adj init := by
  unfold extendClique
  induction V generalizing init with
  | nil => intro u hu; simp at hu
  | cons v vs ih =>
    intro u hu hadj
    simp only [List.foldl_cons] at hadj ⊢
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hsub : ∀ x ∈ init, x ∈ List.foldl (fun C u => if C.all (fun x => adj u x) then u :: C else C)
          (if init.all (fun x => adj u x) then u :: init else init) vs := by
        intro x hx
        apply extendClique_mem_of_init
        split_ifs
        · exact List.mem_cons_of_mem u hx
        · exact hx
      have hall : init.all (fun x => adj u x) = true := by
        rw [List.all_eq_true]
        intro x hx
        exact hadj x (hsub x hx)
      rw [if_pos hall]
      exact extendClique_mem_of_init vs adj (u :: init) u (List.mem_cons_self ..)
    · exact ih _ u hu' hadj

lemma reduceSize_bounds (n : ℕ) (φ : Formula n) :
    reduceN n φ ≤ 15000 * (n + φ.length + 1) ^ 4 ∧
    (reduceFamily n φ).card ≤ 120 * (n + φ.length + 1) ^ 2 := by
  set B := n + φ.length + 1
  have hB : 1 ≤ B := by omega
  set cs := normClauses n φ
  set V := graphVerts (n + 6) cs
  have hm : cs.length ≤ 4 * φ.length + 2 * n + 8 := normClauses_len_le n φ
  have hmB : cs.length ≤ 8 * B := by omega
  have hVlen : V.length ≤ 2 * (n + 6) + cs.length * (2 * (n + 6) + 1) :=
    graphVerts_len_le (n + 6) cs
  have hVle : V.length ≤ 120 * B ^ 2 := by
    have h1 : 2 * (n + 6) + 1 ≤ 13 * B := by omega
    have h2 : cs.length + 1 ≤ 9 * B := by omega
    nlinarith
  have hNle : reduceN n φ ≤ 1 + V.length * V.length := by
    unfold reduceN reduceCliques
    simp only [List.length_cons, List.length_flatMap]
    have hrow : ∀ v ∈ V, ((V.filter fun w => graphAdj cs v w).map fun w =>
        extendClique V (graphAdj cs) [v, w]).length ≤ V.length := by
      intro v _
      rw [List.length_map]
      exact List.length_filter_le _ _
    have hsum : (V.map fun v => ((V.filter fun w => graphAdj cs v w).map fun w =>
        extendClique V (graphAdj cs) [v, w]).length).sum ≤ V.length * V.length := by
      calc (V.map _).sum ≤ (V.map (fun _ => V.length)).sum := List.sum_le_sum hrow
        _ = V.length * V.length := by simp
    exact Nat.add_comm (V.length * V.length) 1 ▸ Nat.succ_le_succ hsum
  constructor
  · have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B (by omega)
    have hV2 : V.length * V.length ≤ 14400 * B ^ 4 := by nlinarith
    omega
  · unfold reduceFamily
    calc (V.toFinset.image _).card ≤ V.toFinset.card := Finset.card_image_le
      _ ≤ V.length := List.toFinset_card_le V
      _ ≤ 120 * B ^ 2 := hVle

end GraphAndCliques

section CISReduction

-- Properties of the Tao-Yang-Zang graph for cs = normClauses n φ

lemma K0_isClique (n : ℕ) (φ : Formula n) :
    let cs := normClauses n φ
    let K0 := (List.finRange cs.length).map (GVert.cls (n := n + 6))
    (∀ x ∈ K0, x ∈ graphVerts (n + 6) cs) ∧
    (∀ x ∈ K0, ∀ y ∈ K0, x ≠ y → graphAdj cs x y = true) ∧
    (∀ u ∈ graphVerts (n + 6) cs, (∀ x ∈ K0, graphAdj cs u x = true) → u ∈ K0) := by
  intro cs K0
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    rw [mem_graphVerts_iff]; trivial
  · intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨j1, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨j2, _, rfl⟩
    simp only [graphAdj, decide_eq_true_eq]
    intro h; exact hxy (congrArg GVert.cls h)
  · intro u hu hadj
    cases u with
    | cls j => exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    | aux j k b =>
      have h := hadj (GVert.cls j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      simp [graphAdj] at h
    | lit i b =>
      obtain ⟨C, hC, hlnot⟩ := normClauses_not_all n φ ⟨i, b⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      have h := hadj (GVert.cls ⟨j, hj⟩) (List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩)
      simp only [graphAdj, decide_eq_true_eq] at h
      exact (hlnot h).elim

lemma reduceCliques_all_max_cliques (n : ℕ) (φ : Formula n) :
    let cs := normClauses n φ
    let V := graphVerts (n + 6) cs
    ∀ K ∈ reduceCliques n φ,
      (∀ x ∈ K, x ∈ V) ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → graphAdj cs x y = true) ∧
      (∀ u ∈ V, (∀ x ∈ K, graphAdj cs u x = true) → u ∈ K) := by
  intro cs V K hK
  unfold reduceCliques at hK
  dsimp only at hK
  rcases List.mem_cons.mp hK with rfl | hK'
  · exact K0_isClique n φ
  · rcases List.mem_flatMap.mp hK' with ⟨v, hvV, hK''⟩
    rcases List.mem_map.mp hK'' with ⟨w, hwF, rfl⟩
    obtain ⟨hwV, hvw⟩ := List.mem_filter.mp hwF
    have hinitV : ∀ x ∈ [v, w], x ∈ V := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    have hinitC : ∀ x ∈ [v, w], ∀ y ∈ [v, w], x ≠ y → graphAdj cs x y = true := by
      intro x hx y hy hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hvw
      · rw [graphAdj_symm]; exact hvw
      · exact (hxy rfl).elim
    exact ⟨extendClique_subset_V V (graphAdj cs) V [v, w] (fun _ h => h) hinitV,
      extendClique_isClique V (graphAdj cs) (graphAdj_symm cs) [v, w] hinitC,
      extendClique_maximal V (graphAdj cs) [v, w]⟩

lemma graph_has_neighbor (n : ℕ) (φ : Formula n) :
    let cs := normClauses n φ
    let V := graphVerts (n + 6) cs
    ∀ v ∈ V, ∃ w ∈ V, graphAdj cs v w = true := by
  intro cs V v hv
  cases v with
  | lit i b =>
    refine ⟨GVert.lit i (!b), ?_, ?_⟩
    · rw [mem_graphVerts_iff]; trivial
    · simp [graphAdj]
  | cls j =>
    have hge : 2 ≤ cs.length := normClauses_ge_two n φ
    let j' : Fin cs.length := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : j ≠ j' := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [j'] at hval
      split_ifs at hval <;> simp at hval <;> omega
    refine ⟨GVert.cls j', ?_, ?_⟩
    · rw [mem_graphVerts_iff]; trivial
    · simp [graphAdj, hne]
  | aux j k b =>
    rw [mem_graphVerts_iff] at hv
    refine ⟨GVert.aux j k (!b), ?_, ?_⟩
    · rw [mem_graphVerts_iff]; exact hv
    · simp [graphAdj]

lemma graph_no_domination (n : ℕ) (φ : Formula n) :
    let cs := normClauses n φ
    let V := graphVerts (n + 6) cs
    ∀ v ∈ V, ∀ w ∈ V, v ≠ w → graphAdj cs v w = true →
      ∃ z ∈ V, graphAdj cs v z = true ∧ z ≠ w ∧ graphAdj cs w z = false := by
  intro cs V v hv w hw hvw hadj
  have hnodup : cs.Nodup := List.nodup_dedup _
  cases v with
  | lit i b =>
    cases w with
    | lit i' b' =>
      simp only [graphAdj, decide_eq_true_eq] at hadj
      rcases hadj with ⟨rfl, hbb'⟩
      obtain ⟨C, hC, hlC⟩ := normClauses_all_lits n φ ⟨i, b⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      refine ⟨GVert.cls ⟨j, hj⟩, (mem_graphVerts_iff cs _).mpr trivial, ?_, by simp, ?_⟩
      · simp only [graphAdj, decide_eq_true_eq]; exact hlC
      · simp only [graphAdj, decide_eq_false_iff_not]
        intro hl'
        have hv1 := (normClauses_valid n φ cs[j] (List.getElem_mem hj)).2 ⟨i, b⟩ hlC ⟨i, b'⟩ hl' rfl
        exact hbb' (congrArg Lit.pos hv1)
    | cls j =>
      refine ⟨GVert.lit i (!b), (mem_graphVerts_iff cs _).mpr trivial, by simp [graphAdj], by simp, ?_⟩
      simp only [graphAdj, decide_eq_true_eq] at hadj
      simp only [graphAdj, decide_eq_false_iff_not]
      intro hl'
      have hv1 := (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).2 ⟨i, b⟩ hadj ⟨i, !b⟩ hl' rfl
      have := congrArg Lit.pos hv1
      cases b <;> simp at this
    | aux j k b' =>
      rw [mem_graphVerts_iff] at hw
      refine ⟨GVert.lit i (!b), (mem_graphVerts_iff cs _).mpr trivial, by simp [graphAdj], by simp, ?_⟩
      simp only [graphAdj, decide_eq_true_eq] at hadj
      simp only [graphAdj, decide_eq_false_iff_not, not_or]
      rcases hadj with hlC | ⟨rfl, rfl⟩
      · constructor
        · intro hl'
          have hv1 := (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).2 ⟨i, b⟩ hlC ⟨i, !b⟩ hl' rfl
          have := congrArg Lit.pos hv1
          cases b <;> simp at this
        · rintro ⟨rfl, _⟩
          unfold varInClause at hw
          simp only [decide_eq_false_iff_not, not_or] at hw
          cases b
          · exact hw.2 hlC
          · exact hw.1 hlC
      · constructor
        · intro hl'
          unfold varInClause at hw
          simp only [decide_eq_false_iff_not, not_or] at hw
          cases b
          · exact hw.1 hl'
          · exact hw.2 hl'
        · rintro ⟨_, hbp⟩
          cases b <;> simp at hbp
  | cls j =>
    cases w with
    | lit i b =>
      simp only [graphAdj, decide_eq_true_eq] at hadj
      have hcard := (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).1
      have hdiff : (cs[j] \ {⟨i, b⟩}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hadj),
          Finset.card_singleton, hcard]
        omega
      rcases hdiff with ⟨⟨lv, lp⟩, hl⟩
      obtain ⟨hlC, hlne⟩ := Finset.mem_sdiff.mp hl
      simp only [Finset.mem_singleton] at hlne
      have hvar_ne : lv ≠ i := by
        intro hveq
        exact hlne ((normClauses_valid n φ cs[j] (List.getElem_mem j.2)).2 ⟨lv, lp⟩ hlC ⟨i, b⟩ hadj hveq)
      refine ⟨GVert.lit lv lp, (mem_graphVerts_iff cs _).mpr trivial, ?_, ?_, ?_⟩
      · simp only [graphAdj, decide_eq_true_eq]; exact hlC
      · intro heq; exact hvar_ne (GVert.lit.inj heq).1
      · simp [graphAdj, hvar_ne.symm]
    | cls j' =>
      simp only [graphAdj, decide_eq_true_eq] at hadj
      have hne_set : cs[j] ≠ cs[j'] := by
        intro h
        exact hadj (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h))
      have hcard_j := (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).1
      have hcard_j' := (normClauses_valid n φ cs[j'] (List.getElem_mem j'.2)).1
      have hnot_sub : ¬ cs[j] ⊆ cs[j'] := by
        intro hsub
        exact hne_set (Finset.eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨⟨lv, lp⟩, hl1, hl2⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨GVert.lit lv lp, (mem_graphVerts_iff cs _).mpr trivial, ?_, by simp, ?_⟩
      · simp only [graphAdj, decide_eq_true_eq]; exact hl1
      · simp only [graphAdj, decide_eq_false_iff_not]; exact hl2
    | aux j' k b' =>
      simp only [graphAdj, decide_eq_true_eq] at hadj
      refine ⟨GVert.cls j', (mem_graphVerts_iff cs _).mpr trivial, ?_, by simp, ?_⟩
      · simp [graphAdj, hadj]
      · simp [graphAdj]
  | aux j k b =>
    rw [mem_graphVerts_iff] at hv
    cases w with
    | lit i b' =>
      simp only [graphAdj, decide_eq_true_eq] at hadj
      rcases hadj with hlC | ⟨rfl, rfl⟩
      · refine ⟨GVert.lit k b, (mem_graphVerts_iff cs _).mpr trivial, ?_, ?_, ?_⟩
        · simp [graphAdj]
        · intro heq
          rcases GVert.lit.inj heq with ⟨rfl, rfl⟩
          unfold varInClause at hv
          simp only [decide_eq_false_iff_not, not_or] at hv
          cases b
          · exact hv.2 hlC
          · exact hv.1 hlC
        · simp only [graphAdj, decide_eq_false_iff_not, not_and]
          rintro rfl
          unfold varInClause at hv
          simp only [decide_eq_false_iff_not, not_or] at hv
          cases b'
          · exact (hv.2 hlC).elim
          · exact (hv.1 hlC).elim
      · refine ⟨GVert.aux j i (!b'), (mem_graphVerts_iff cs _).mpr hv, by simp [graphAdj], by simp, ?_⟩
        simp only [graphAdj, decide_eq_false_iff_not, not_or]
        constructor
        · intro hlC
          unfold varInClause at hv
          simp only [decide_eq_false_iff_not, not_or] at hv
          cases b'
          · exact hv.2 hlC
          · exact hv.1 hlC
        · rintro ⟨_, hbp⟩
          cases b' <;> simp at hbp
    | cls j' =>
      simp only [graphAdj, decide_eq_true_eq] at hadj
      -- Neighborhood of aux j k b in V1 has size 4 (cs[j] union {⟨k, b⟩}), while cs[j'] has size 3
      let S4 : Finset (Lit (n + 6)) := insert ⟨k, b⟩ cs[j]
      have hnotmem : ⟨k, b⟩ ∉ cs[j] := by
        intro hm
        unfold varInClause at hv
        simp only [decide_eq_false_iff_not, not_or] at hv
        cases b
        · exact hv.2 hm
        · exact hv.1 hm
      have hcard4 : S4.card = 4 := by
        rw [Finset.card_insert_of_notMem hnotmem, (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).1]
      have hcard3 : cs[j'].card = 3 := (normClauses_valid n φ cs[j'] (List.getElem_mem j'.2)).1
      have hnot_sub : ¬ S4 ⊆ cs[j'] := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨⟨lv, lp⟩, hl1, hl2⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨GVert.lit lv lp, (mem_graphVerts_iff cs _).mpr trivial, ?_, by simp, ?_⟩
      · simp only [graphAdj, decide_eq_true_eq]
        rcases Finset.mem_insert.mp hl1 with heq | hlj
        · rcases Lit.mk.inj heq with ⟨rfl, rfl⟩
          exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl hlj
      · simp only [graphAdj, decide_eq_false_iff_not]; exact hl2
    | aux j' k' b' =>
      by_cases hjj : j = j'
      · subst hjj
        simp only [graphAdj, ne_eq, not_true_eq_false, false_or, decide_eq_true_eq] at hadj
        rcases hadj with ⟨rfl, hbb'⟩
        refine ⟨GVert.lit k b, (mem_graphVerts_iff cs _).mpr trivial, by simp [graphAdj], by simp, ?_⟩
        simp only [graphAdj, decide_eq_false_iff_not, not_or]
        constructor
        · intro hlC
          unfold varInClause at hv
          simp only [decide_eq_false_iff_not, not_or] at hv
          cases b
          · exact hv.2 hlC
          · exact hv.1 hlC
        · rintro ⟨_, hbp⟩
          exact hbb' hbp
      · refine ⟨GVert.cls j', (mem_graphVerts_iff cs _).mpr trivial, ?_, by simp, ?_⟩
        · simp [graphAdj, hjj]
        · simp [graphAdj]

-- Vertex-to-set map for reduceFamily
def vSet (n : ℕ) (φ : Formula n) (v : GVert (n + 6) (normClauses n φ).length) :
    Finset (Fin (reduceN n φ)) :=
  Finset.univ.filter fun p : Fin (reduceN n φ) => v ∈ (reduceCliques n φ)[p]

lemma reduceFamily_eq_image (n : ℕ) (φ : Formula n) :
    reduceFamily n φ = (graphVerts (n + 6) (normClauses n φ)).toFinset.image (vSet n φ) := rfl

lemma vSet_nonempty (n : ℕ) (φ : Formula n) (v : GVert (n + 6) (normClauses n φ).length)
    (hv : v ∈ graphVerts (n + 6) (normClauses n φ)) :
    (vSet n φ v).Nonempty := by
  obtain ⟨w, hw, hvw⟩ := graph_has_neighbor n φ v hv
  have hK : extendClique (graphVerts (n + 6) (normClauses n φ)) (graphAdj (normClauses n φ)) [v, w] ∈
      reduceCliques n φ := by
    unfold reduceCliques
    apply List.mem_cons_of_mem
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, hvw⟩, rfl⟩⟩
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hK
  refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change v ∈ (reduceCliques n φ)[idx]'hidx
  rw [hget]
  exact extendClique_mem_of_init _ _ [v, w] v (by simp)

lemma vSet_disjoint_iff (n : ℕ) (φ : Formula n)
    (v w : GVert (n + 6) (normClauses n φ).length)
    (hv : v ∈ graphVerts (n + 6) (normClauses n φ))
    (hw : w ∈ graphVerts (n + 6) (normClauses n φ)) :
    Disjoint (vSet n φ v) (vSet n φ w) ↔ v ≠ w ∧ graphAdj (normClauses n φ) v w = false := by
  constructor
  · intro hdisj
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact (vSet_nonempty n φ v hv).ne_empty (disjoint_self.mp hdisj)
    · by_contra hadj
      have hvw : graphAdj (normClauses n φ) v w = true := by
        cases h : graphAdj (normClauses n φ) v w <;> simp_all
      have hK : extendClique (graphVerts (n + 6) (normClauses n φ)) (graphAdj (normClauses n φ)) [v, w] ∈
          reduceCliques n φ := by
        unfold reduceCliques
        apply List.mem_cons_of_mem
        refine List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, hvw⟩, rfl⟩⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hK
      have hvK : ⟨idx, hidx⟩ ∈ vSet n φ v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change v ∈ (reduceCliques n φ)[idx]'hidx
        rw [hget]
        exact extendClique_mem_of_init _ _ [v, w] v (by simp)
      have hwK : ⟨idx, hidx⟩ ∈ vSet n φ w := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change w ∈ (reduceCliques n φ)[idx]'hidx
        rw [hget]
        exact extendClique_mem_of_init _ _ [v, w] w (by simp)
      exact Finset.disjoint_left.mp hdisj hvK hwK
  · rintro ⟨hne, hnadj⟩
    rw [Finset.disjoint_left]
    intro p hpv hpw
    have hvK : v ∈ (reduceCliques n φ)[p] := (Finset.mem_filter.mp hpv).2
    have hwK : w ∈ (reduceCliques n φ)[p] := (Finset.mem_filter.mp hpw).2
    have hcl := (reduceCliques_all_max_cliques n φ _ (List.getElem_mem p.2)).2.1 v hvK w hwK hne
    rw [hnadj] at hcl
    cases hcl

lemma vSet_subset_eq (n : ℕ) (φ : Formula n)
    (v w : GVert (n + 6) (normClauses n φ).length)
    (hv : v ∈ graphVerts (n + 6) (normClauses n φ))
    (hw : w ∈ graphVerts (n + 6) (normClauses n φ))
    (hsub : vSet n φ v ⊆ vSet n φ w) : v = w := by
  by_contra hne
  by_cases hadj : graphAdj (normClauses n φ) v w = true
  · obtain ⟨z, hzV, hvz, hzw, hwz⟩ := graph_no_domination n φ v hv w hw hne hadj
    have hK : extendClique (graphVerts (n + 6) (normClauses n φ)) (graphAdj (normClauses n φ)) [v, z] ∈
        reduceCliques n φ := by
      unfold reduceCliques
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hzV, hvz⟩, rfl⟩⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hK
    have hvK : ⟨idx, hidx⟩ ∈ vSet n φ v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change v ∈ (reduceCliques n φ)[idx]'hidx
      rw [hget]
      exact extendClique_mem_of_init _ _ [v, z] v (by simp)
    have hwK : w ∈ (reduceCliques n φ)[idx]'hidx := (Finset.mem_filter.mp (hsub hvK)).2
    have hzK : z ∈ (reduceCliques n φ)[idx]'hidx := by
      rw [hget]
      exact extendClique_mem_of_init _ _ [v, z] z (by simp)
    have hcl := (reduceCliques_all_max_cliques n φ _ (List.getElem_mem hidx)).2.1 w hwK z hzK hzw.symm
    rw [hwz] at hcl
    cases hcl
  · have hnadj : graphAdj (normClauses n φ) v w = false := by
      cases h : graphAdj (normClauses n φ) v w <;> simp_all
    have hdisj := (vSet_disjoint_iff n φ v w hv hw).mpr ⟨hne, hnadj⟩
    rcases vSet_nonempty n φ v hv with ⟨p, hp⟩
    exact Finset.disjoint_left.mp hdisj hp (hsub hp)

-- Maximal stable set in the Tao-Yang-Zang graph
def IsMaxStable (n : ℕ) (φ : Formula n)
    (S : Finset (GVert (n + 6) (normClauses n φ).length)) : Prop :=
  (∀ v ∈ S, v ∈ graphVerts (n + 6) (normClauses n φ)) ∧
  (∀ v ∈ S, ∀ w ∈ S, graphAdj (normClauses n φ) v w = false) ∧
  (∀ u ∈ graphVerts (n + 6) (normClauses n φ), u ∉ S →
    ∃ v ∈ S, graphAdj (normClauses n φ) u v = true)

-- Claim (12) of Tao-Yang-Zang: every maximal stable set containing a non-literal vertex
-- intersects every maximal clique of G.
lemma claim12 (n : ℕ) (φ : Formula n)
    (S : Finset (GVert (n + 6) (normClauses n φ).length))
    (hS : IsMaxStable n φ S)
    (hnonlit : ∃ v ∈ S, ∀ i b, v ≠ GVert.lit i b)
    (C : List (GVert (n + 6) (normClauses n φ).length))
    (hCV : ∀ x ∈ C, x ∈ graphVerts (n + 6) (normClauses n φ))
    (hCcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → graphAdj (normClauses n φ) x y = true)
    (hCmax : ∀ u ∈ graphVerts (n + 6) (normClauses n φ),
      (∀ x ∈ C, graphAdj (normClauses n φ) u x = true) → u ∈ C) :
    ∃ x ∈ C, x ∈ S := by
  let cs := normClauses n φ
  let V := graphVerts (n + 6) cs
  -- First obtain the clause index j such that S meets H_j
  have hex_j : ∃ j : Fin cs.length, GVert.cls j ∈ S ∨ ∃ k b, GVert.aux j k b ∈ S := by
    rcases hnonlit with ⟨v, hvS, hvnl⟩
    cases v with
    | lit i b => exact (hvnl i b rfl).elim
    | cls j => exact ⟨j, Or.inl hvS⟩
    | aux j k b => exact ⟨j, Or.inr ⟨k, b, hvS⟩⟩
  rcases hex_j with ⟨j, hjS⟩
  -- S contains no vertex of H_{j'} for j' ≠ j
  have hno_other_H : ∀ j' : Fin cs.length, j' ≠ j →
      GVert.cls j' ∉ S ∧ ∀ k b, GVert.aux j' k b ∉ S := by
    intro j' hjj'
    have hdis : ∀ w ∈ S, w = GVert.cls j' ∨ (∃ k b, w = GVert.aux j' k b) → False := by
      intro w hwS hwH
      rcases hjS with hcls | ⟨k0, b0, haux⟩
      · have h := hS.2.1 _ hcls _ hwS
        rcases hwH with rfl | ⟨k1, b1, rfl⟩ <;> simp [graphAdj, hjj'.symm] at h
      · have h := hS.2.1 _ haux _ hwS
        rcases hwH with rfl | ⟨k1, b1, rfl⟩ <;> simp [graphAdj, hjj'.symm] at h
    exact ⟨fun h => hdis _ h (Or.inl rfl), fun k b h => hdis _ h (Or.inr ⟨k, b, rfl⟩)⟩
  -- S contains no literal occurring in cs[j]
  have hno_pos_lit : ∀ i b, ⟨i, b⟩ ∈ cs[j] → GVert.lit i b ∉ S := by
    intro i b hl hmem
    rcases hjS with hcls | ⟨k0, b0, haux⟩
    · have h := hS.2.1 _ hmem _ hcls
      simp only [graphAdj, decide_eq_false_iff_not] at h
      exact h hl
    · have h := hS.2.1 _ hmem _ haux
      simp only [graphAdj, decide_eq_false_iff_not, not_or] at h
      exact h.1 hl
  -- For every i, S contains exactly one of lit i true / lit i false
  have hS_lit_cov : ∀ i : Fin (n + 6), GVert.lit i true ∈ S ∨ GVert.lit i false ∈ S := by
    intro i
    by_contra hneither
    push_neg at hneither
    rcases hneither with ⟨hnt, hnf⟩
    have hlit_t : GVert.lit i true ∈ V := (mem_graphVerts_iff cs _).mpr trivial
    have hlit_f : GVert.lit i false ∈ V := (mem_graphVerts_iff cs _).mpr trivial
    obtain ⟨vt, hvtS, hadjt⟩ := hS.2.2 _ hlit_t hnt
    obtain ⟨vf, hvfS, hadjf⟩ := hS.2.2 _ hlit_f hnf
    -- vt cannot be lit (since lit i false ∉ S), so vt ∈ H_j
    have hvtH : (vt = GVert.cls j) ∨ (∃ k b, vt = GVert.aux j k b) := by
      cases vt with
      | lit i' b' =>
        simp only [graphAdj, decide_eq_true_eq] at hadjt
        rcases hadjt with ⟨rfl, hb'⟩
        cases b'
        · exact (hnf hvtS).elim
        · exact (hb' rfl).elim
      | cls j' =>
        by_cases hjj : j' = j
        · exact Or.inl (by rw [hjj])
        · exact ((hno_other_H j' hjj).1 hvtS).elim
      | aux j' k b =>
        by_cases hjj : j' = j
        · exact Or.inr ⟨k, b, by rw [hjj]⟩
        · exact ((hno_other_H j' hjj).2 k b hvtS).elim
    have hvfH : (vf = GVert.cls j) ∨ (∃ k b, vf = GVert.aux j k b) := by
      cases vf with
      | lit i' b' =>
        simp only [graphAdj, decide_eq_true_eq] at hadjf
        rcases hadjf with ⟨rfl, hb'⟩
        cases b'
        · exact (hb' rfl).elim
        · exact (hnt hvfS).elim
      | cls j' =>
        by_cases hjj : j' = j
        · exact Or.inl (by rw [hjj])
        · exact ((hno_other_H j' hjj).1 hvfS).elim
      | aux j' k b =>
        by_cases hjj : j' = j
        · exact Or.inr ⟨k, b, by rw [hjj]⟩
        · exact ((hno_other_H j' hjj).2 k b hvfS).elim
    -- Now check adjacency of lit i true to vt and lit i false to vf
    rcases hvtH with rfl | ⟨kt, bt, rfl⟩
    · simp only [graphAdj, decide_eq_true_eq] at hadjt
      -- ⟨i, true⟩ ∈ cs[j], so ⟨i, false⟩ ∉ cs[j] and varInClause cs[j] i = true
      have hnf_cl : ⟨i, false⟩ ∉ cs[j] := by
        intro hf
        have := (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).2 ⟨i, true⟩ hadjt ⟨i, false⟩ hf rfl
        simp at this
      rcases hvfH with rfl | ⟨kf, bf, rfl⟩
      · simp only [graphAdj, decide_eq_true_eq] at hadjf
        exact hnf_cl hadjf
      · simp only [graphAdj, decide_eq_true_eq] at hadjf
        rcases hadjf with hf | ⟨rfl, rfl⟩
        · exact hnf_cl hf
        · have hvfV := hS.1 _ hvfS
          rw [mem_graphVerts_iff] at hvfV
          unfold varInClause at hvfV
          simp only [decide_eq_false_iff_not, not_or] at hvfV
          exact hvfV.1 hadjt
    · simp only [graphAdj, decide_eq_true_eq] at hadjt
      rcases hadjt with ht | ⟨rfl, rfl⟩
      · have hnf_cl : ⟨i, false⟩ ∉ cs[j] := by
          intro hf
          have := (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).2 ⟨i, true⟩ ht ⟨i, false⟩ hf rfl
          simp at this
        rcases hvfH with rfl | ⟨kf, bf, rfl⟩
        · simp only [graphAdj, decide_eq_true_eq] at hadjf
          exact hnf_cl hadjf
        · simp only [graphAdj, decide_eq_true_eq] at hadjf
          rcases hadjf with hf | ⟨rfl, rfl⟩
          · exact hnf_cl hf
          · have hvfV := hS.1 _ hvfS
            rw [mem_graphVerts_iff] at hvfV
            unfold varInClause at hvfV
            simp only [decide_eq_false_iff_not, not_or] at hvfV
            exact hvfV.1 ht
      · -- vt = aux j i true ∈ S, so varInClause cs[j] i = false
        have hvtV := hS.1 _ hvtS
        rw [mem_graphVerts_iff] at hvtV
        unfold varInClause at hvtV
        simp only [decide_eq_false_iff_not, not_or] at hvtV
        rcases hvfH with rfl | ⟨kf, bf, rfl⟩
        · simp only [graphAdj, decide_eq_true_eq] at hadjf
          exact hvtV.2 hadjf
        · simp only [graphAdj, decide_eq_true_eq] at hadjf
          rcases hadjf with hf | ⟨rfl, rfl⟩
          · exact hvtV.2 hf
          · -- Both aux j i true and aux j i false are in S, impossible since they are adjacent!
            have h := hS.2.1 _ hvtS _ hvfS
            simp [graphAdj] at h
  -- Also cls j ∈ S!
  have hcls_in_S : GVert.cls j ∈ S := by
    by_contra hnot
    obtain ⟨v, hvS, hadjv⟩ := hS.2.2 _ ((mem_graphVerts_iff cs _).mpr trivial) hnot
    cases v with
    | lit i b =>
      simp only [graphAdj, decide_eq_true_eq] at hadjv
      exact hno_pos_lit i b hadjv hvS
    | cls j' =>
      simp only [graphAdj, decide_eq_true_eq] at hadjv
      exact (hno_other_H j' hadjv.symm).1 hvS
    | aux j' k b =>
      simp only [graphAdj, decide_eq_true_eq] at hadjv
      exact (hno_other_H j' hadjv.symm).2 k b hvS
  -- For every k with varInClause cs[j] k = false, if lit k b ∈ S then aux j k (!b) ∈ S
  have haux_in_S : ∀ k b, varInClause cs[j] k = false → GVert.lit k b ∈ S →
      GVert.aux j k (!b) ∈ S := by
    intro k b hZ hlitS
    by_contra hnot
    have hVaux : GVert.aux j k (!b) ∈ V := (mem_graphVerts_iff cs _).mpr hZ
    obtain ⟨v, hvS, hadjv⟩ := hS.2.2 _ hVaux hnot
    cases v with
    | lit i b' =>
      simp only [graphAdj, decide_eq_true_eq] at hadjv
      rcases hadjv with hlC | ⟨rfl, rfl⟩
      · exact hno_pos_lit i b' hlC hvS
      · have h := hS.2.1 _ hlitS _ hvS
        simp [graphAdj] at h
    | cls j' =>
      simp only [graphAdj, decide_eq_true_eq] at hadjv
      exact (hno_other_H j' hadjv.symm).1 hvS
    | aux j' k' b' =>
      by_cases hjj' : j = j'
      · subst hjj'
        simp only [graphAdj, ne_eq, not_true_eq_false, false_or, decide_eq_true_eq] at hadjv
        rcases hadjv with ⟨rfl, hbb'⟩
        have hbb : b' = b := by
          cases b <;> cases b'
          · rfl
          · exact (hbb' rfl).elim
          · exact (hbb' rfl).elim
          · rfl
        subst hbb
        have h := hS.2.1 _ hlitS _ hvS
        simp [graphAdj] at h
      · exact (hno_other_H j' (Ne.symm hjj')).2 k' b' hvS
  -- Now prove C intersects S by contradiction!
  by_contra hdisjCS
  push_neg at hdisjCS
  -- Note: C can contain at most one lit vertex (since two adjacent lits are lit i true and lit i false,
  -- and one of them is in S!)
  have hC_lit_uniq : ∀ i1 b1 i2 b2, GVert.lit i1 b1 ∈ C → GVert.lit i2 b2 ∈ C →
      i1 = i2 ∧ b1 = b2 := by
    intro i1 b1 i2 b2 h1 h2
    by_contra hne
    have hneV : GVert.lit (m := cs.length) i1 b1 ≠ GVert.lit i2 b2 := by
      intro h; rcases GVert.lit.inj h with ⟨rfl, rfl⟩; exact hne ⟨rfl, rfl⟩
    have hadj := hCcl _ h1 _ h2 hneV
    simp only [graphAdj, decide_eq_true_eq] at hadj
    rcases hadj with ⟨rfl, hbb⟩
    rcases hS_lit_cov i1 with ht | hf
    · cases b1 <;> cases b2
      · exact hbb rfl
      · exact hdisjCS _ h2 ht
      · exact hdisjCS _ h1 ht
      · exact hbb rfl
    · cases b1 <;> cases b2
      · exact hbb rfl
      · exact hdisjCS _ h1 hf
      · exact hdisjCS _ h2 hf
      · exact hbb rfl
  -- Note: cls j ∉ C (since cls j ∈ S)
  have hcls_not_C : GVert.cls j ∉ C := fun h => hdisjCS _ h hcls_in_S
  -- Case split: does C contain any vertex of H_j (which must be aux j k b)?
  by_cases hCHj : ∃ k b, GVert.aux j k b ∈ C
  · -- Case 2 of Tao-Yang-Zang: aux j k b ∈ C
    rcases hCHj with ⟨k, b, hauxC⟩
    have hkZ : varInClause cs[j] k = false := (mem_graphVerts_iff cs _).mp (hCV _ hauxC)
    -- Show aux j k (!b) ∈ S!
    -- Wait: since aux j k b ∉ S, if lit k b ∈ S then aux j k (!b) ∈ S!
    -- What if lit k (!b) ∈ S? Then aux j k b ∈ S (contradicting aux j k b ∈ C and C ∩ S = ∅)!
    have hlit_kb_S : GVert.lit k b ∈ S := by
      rcases hS_lit_cov k with ht | hf
      · cases b
        · have h := haux_in_S k true hkZ ht
          exact (hdisjCS _ hauxC h).elim
        · exact ht
      · cases b
        · exact hf
        · have h := haux_in_S k false hkZ hf
          exact (hdisjCS _ hauxC h).elim
    have haux_neg_S : GVert.aux j k (!b) ∈ S := haux_in_S k b hkZ hlit_kb_S
    -- Show aux j k (!b) is adjacent to EVERY vertex x ∈ C!
    have hall_adj : ∀ x ∈ C, graphAdj cs (GVert.aux j k (!b)) x = true := by
      intro x hxC
      cases x with
      | cls j' =>
        have hjj' : j ≠ j' := fun h => hcls_not_C (h ▸ hxC)
        simp [graphAdj, hjj']
      | aux j' k' b' =>
        by_cases hjj' : j = j'
        · subst hjj'
          -- aux j k b and aux j k' b' are both in clique C
          by_cases heq : GVert.aux (n := n + 6) j k b = GVert.aux j k' b'
          · rcases GVert.aux.inj heq with ⟨_, rfl, rfl⟩
            simp [graphAdj]
          · have hcl := hCcl _ hauxC _ hxC heq
            simp only [graphAdj, ne_eq, not_true_eq_false, false_or, decide_eq_true_eq] at hcl
            rcases hcl with ⟨rfl, hbb'⟩
            have hbe : b' = !b := by
              cases b <;> cases b'
              · exact (hbb' rfl).elim
              · rfl
              · rfl
              · exact (hbb' rfl).elim
            subst hbe
            exact (hdisjCS _ hxC haux_neg_S).elim
        · simp [graphAdj, hjj']
      | lit i' b' =>
        -- lit i' b' ∈ C is adjacent to aux j k b ∈ C!
        have hcl := hCcl _ hxC _ hauxC (by simp)
        simp only [graphAdj, decide_eq_true_eq] at hcl
        rcases hcl with hlC | ⟨rfl, rfl⟩
        · simp only [graphAdj, decide_eq_true_eq]
          exact Or.inl hlC
        · -- lit k b ∈ C contradicts lit k b ∈ S!
          exact (hdisjCS _ hxC hlit_kb_S).elim
    have hinC := hCmax (GVert.aux j k (!b)) ((mem_graphVerts_iff cs _).mpr hkZ) hall_adj
    exact hdisjCS _ hinC haux_neg_S
  · -- Case 1 of Tao-Yang-Zang: C contains no vertex of H_j
    push_neg at hCHj
    -- Check if C contains a lit vertex
    by_cases hClit : ∃ i b, GVert.lit i b ∈ C
    · rcases hClit with ⟨i, b, hlitC⟩
      by_cases hiZ : varInClause cs[j] i = false
      · -- Choose v = aux j i b!
        have hvV : GVert.aux j i b ∈ V := (mem_graphVerts_iff cs _).mpr hiZ
        have hall_adj : ∀ x ∈ C, graphAdj cs (GVert.aux j i b) x = true := by
          intro x hxC
          cases x with
          | cls j' =>
            have hjj' : j ≠ j' := fun h => hcls_not_C (h ▸ hxC)
            simp [graphAdj, hjj']
          | aux j' k' b' =>
            have hjj' : j ≠ j' := fun h => hCHj k' b' (h ▸ hxC)
            simp [graphAdj, hjj']
          | lit i' b' =>
            rcases hC_lit_uniq i b i' b' hlitC hxC with ⟨rfl, rfl⟩
            simp [graphAdj]
        have hinC := hCmax _ hvV hall_adj
        exact hCHj i b hinC
      · -- varInClause cs[j] i = true, so ⟨i, b⟩ ∈ cs[j] or ⟨i, !b⟩ ∈ cs[j]
        -- Note ⟨i, !b⟩ cannot be in cs[j], because if ⟨i, !b⟩ ∈ cs[j] then lit i (!b) ∉ S,
        -- hence lit i b ∈ S, contradicting lit i b ∈ C!
        have hib_in : ⟨i, b⟩ ∈ cs[j] := by
          unfold varInClause at hiZ
          simp only [decide_eq_false_iff_not, not_or, not_and, not_not] at hiZ
          have hpair : ⟨i, true⟩ ∈ cs[j] ∨ ⟨i, false⟩ ∈ cs[j] := by
            by_contra h; push_neg at h; exact h.2 (hiZ h.1)
          cases b
          · rcases hpair with ht | hf
            · have hnotS := hno_pos_lit i true ht
              rcases hS_lit_cov i with hS1 | hS2
              · exact (hnotS hS1).elim
              · exact (hdisjCS _ hlitC hS2).elim
            · exact hf
          · rcases hpair with ht | hf
            · exact ht
            · have hnotS := hno_pos_lit i false hf
              rcases hS_lit_cov i with hS1 | hS2
              · exact (hdisjCS _ hlitC hS1).elim
              · exact (hnotS hS2).elim
        -- Pick ANY k with varInClause cs[j] k = false (exists since n + 6 ≥ 6 and cs[j].card = 3!)
        have hex_k : ∃ k : Fin (n + 6), varInClause cs[j] k = false := by
          let used : Finset (Fin (n + 6)) := cs[j].image Lit.var
          have hcard_u : used.card ≤ 3 :=
            Finset.card_image_le.trans (le_of_eq (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).1)
          have hlt : used.card < (Finset.univ : Finset (Fin (n + 6))).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          refine ⟨k, ?_⟩
          unfold varInClause
          simp only [decide_eq_false_iff_not, not_or]
          exact ⟨fun h => hk_not (Finset.mem_image.mpr ⟨⟨k, true⟩, h, rfl⟩),
                 fun h => hk_not (Finset.mem_image.mpr ⟨⟨k, false⟩, h, rfl⟩)⟩
        rcases hex_k with ⟨k, hkZ⟩
        have hvV : GVert.aux j k true ∈ V := (mem_graphVerts_iff cs _).mpr hkZ
        have hall_adj : ∀ x ∈ C, graphAdj cs (GVert.aux j k true) x = true := by
          intro x hxC
          cases x with
          | cls j' =>
            have hjj' : j ≠ j' := fun h => hcls_not_C (h ▸ hxC)
            simp [graphAdj, hjj']
          | aux j' k' b' =>
            have hjj' : j ≠ j' := fun h => hCHj k' b' (h ▸ hxC)
            simp [graphAdj, hjj']
          | lit i' b' =>
            rcases hC_lit_uniq i b i' b' hlitC hxC with ⟨rfl, rfl⟩
            simp only [graphAdj, decide_eq_true_eq]
            exact Or.inl hib_in
        have hinC := hCmax _ hvV hall_adj
        exact hCHj k true hinC
    · -- C contains no lit vertex and no H_j vertex
      push_neg at hClit
      have hex_k : ∃ k : Fin (n + 6), varInClause cs[j] k = false := by
        let used : Finset (Fin (n + 6)) := cs[j].image Lit.var
        have hcard_u : used.card ≤ 3 :=
          Finset.card_image_le.trans (le_of_eq (normClauses_valid n φ cs[j] (List.getElem_mem j.2)).1)
        have hlt : used.card < (Finset.univ : Finset (Fin (n + 6))).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨k, ?_⟩
        unfold varInClause
        simp only [decide_eq_false_iff_not, not_or]
        exact ⟨fun h => hk_not (Finset.mem_image.mpr ⟨⟨k, true⟩, h, rfl⟩),
               fun h => hk_not (Finset.mem_image.mpr ⟨⟨k, false⟩, h, rfl⟩)⟩
      rcases hex_k with ⟨k, hkZ⟩
      have hvV : GVert.aux j k true ∈ V := (mem_graphVerts_iff cs _).mpr hkZ
      have hall_adj : ∀ x ∈ C, graphAdj cs (GVert.aux j k true) x = true := by
        intro x hxC
        cases x with
        | cls j' =>
          have hjj' : j ≠ j' := fun h => hcls_not_C (h ▸ hxC)
          simp [graphAdj, hjj']
        | aux j' k' b' =>
          have hjj' : j ≠ j' := fun h => hCHj k' b' (h ▸ hxC)
          simp [graphAdj, hjj']
        | lit i' b' => exact (hClit i' b' hxC).elim
      have hinC := hCmax _ hvV hall_adj
      exact hCHj k true hinC

lemma part2_iff (n : ℕ) (φ : Formula n) :
    ¬ Satisfiable φ ↔
      ∀ A : Finset (Fin (reduceN n φ)),
        A ∈ reduceFamily n φ ↔ IsMinNonempty (reduceFamily n φ) A := by
  classical
  let cs := normClauses n φ
  let V := graphVerts (n + 6) cs
  let M := reduceFamily n φ
  have hM_ne : ∀ A ∈ M, A.Nonempty := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨v, hv, rfl⟩
    exact vSet_nonempty n φ v (List.mem_toFinset.mp hv)
  have hM_anti : ∀ A ∈ M, ∀ B ∈ M, A ⊆ B → A = B := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨w, hw, rfl⟩
    rw [vSet_subset_eq n φ v w (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hw) hAB]
  rw [minNonempty_self_iff M hM_ne hM_anti, normClauses_equisat n φ]
  constructor
  · intro hunsat S hSM hSdisj hSmax
    -- Pull S back to a Finset of vertices U ⊆ V.toFinset
    let U : Finset (GVert (n + 6) cs.length) := V.toFinset.filter fun v => vSet n φ v ∈ S
    have hU_eq : U.image (vSet n φ) = S := by
      ext A
      simp only [Finset.mem_image, U, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hvS⟩, rfl⟩; exact hvS
      · intro hAS
        rcases Finset.mem_image.mp (hSM hAS) with ⟨v, hvV, rfl⟩
        exact ⟨v, ⟨hvV, hAS⟩, rfl⟩
    have hU_stable : IsMaxStable n φ U := by
      refine ⟨?_, ?_, ?_⟩
      · intro v hvU
        exact List.mem_toFinset.mp (Finset.mem_filter.mp hvU).1
      · intro v hvU w hwU
        by_cases hvw : v = w
        · subst hvw; exact graphAdj_irrefl cs v
        · have hvV := List.mem_toFinset.mp (Finset.mem_filter.mp hvU).1
          have hwV := List.mem_toFinset.mp (Finset.mem_filter.mp hwU).1
          have hne_set : vSet n φ v ≠ vSet n φ w := fun h =>
            hvw (vSet_subset_eq n φ v w hvV hwV (h ▸ Finset.Subset.refl _))
          have hd := hSdisj (Finset.mem_filter.mp hvU).2 (Finset.mem_filter.mp hwU).2 hne_set
          exact ((vSet_disjoint_iff n φ v w hvV hwV).mp hd).2
      · intro u huV huNotU
        have huM : vSet n φ u ∈ M := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr huV)
        obtain ⟨A, hAS, hnotd⟩ := hSmax (vSet n φ u) huM
        rcases Finset.mem_image.mp (hSM hAS) with ⟨v, hvV, rfl⟩
        have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hvV, hAS⟩
        have huv : u ≠ v := fun h => huNotU (h ▸ hvU)
        have hadj : graphAdj cs u v = true := by
          by_contra h
          have hf : graphAdj cs u v = false := by
            cases hx : graphAdj cs u v
            · rfl
            · exact (h hx).elim
          exact hnotd ((vSet_disjoint_iff n φ v u (List.mem_toFinset.mp hvV) huV).mpr
            ⟨huv.symm, by rw [graphAdj_symm]; exact hf⟩)
        exact ⟨v, hvU, hadj⟩
    -- Prove U must contain a non-literal vertex (otherwise U gives a satisfying assignment!)
    have hnonlit : ∃ v ∈ U, ∀ i b, v ≠ GVert.lit i b := by
      by_contra hall_lit
      push_neg at hall_lit
      -- Every variable i has at least one of lit i true / lit i false in U
      have hcov : ∀ i : Fin (n + 6), GVert.lit i true ∈ U ∨ GVert.lit i false ∈ U := by
        intro i
        by_contra hne
        push_neg at hne
        obtain ⟨v, hvU, hadj⟩ := hU_stable.2.2 _ ((mem_graphVerts_iff cs _).mpr trivial) hne.1
        rcases hall_lit v hvU with ⟨i', b', rfl⟩
        simp only [graphAdj, decide_eq_true_eq] at hadj
        rcases hadj with ⟨rfl, hb'⟩
        cases b'
        · exact hne.2 hvU
        · exact hb' rfl
      let a : Fin (n + 6) → Bool := fun i => decide (GVert.lit i true ∈ U)
      apply hunsat
      refine ⟨a, ?_⟩
      intro C hC
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      have hcls_notU : GVert.cls ⟨j, hj⟩ ∉ U := fun h => by
        rcases hall_lit _ h with ⟨i, b, heq⟩; cases heq
      obtain ⟨v, hvU, hadj⟩ := hU_stable.2.2 _ ((mem_graphVerts_iff cs _).mpr trivial) hcls_notU
      rcases hall_lit v hvU with ⟨i, b, rfl⟩
      simp only [graphAdj, decide_eq_true_eq] at hadj
      refine ⟨⟨i, b⟩, hadj, ?_⟩
      unfold evalLit a
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
        intro htrue
        have h := hU_stable.2.1 _ htrue _ hvU
        simp [graphAdj] at h
      · simp only [↓reduceIte, decide_eq_true_eq]
        exact hvU
    -- By Claim 12, U intersects every clique in reduceCliques n φ!
    ext p
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    have hK := reduceCliques_all_max_cliques n φ _ (List.getElem_mem p.2)
    obtain ⟨v, hvK, hvU⟩ := claim12 n φ U hU_stable hnonlit _ hK.1 hK.2.1 hK.2.2
    refine ⟨vSet n φ v, (Finset.mem_filter.mp hvU).2, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK⟩
  · -- Contrapositive: if normClauses n φ is satisfiable, exhibit a non-covering maximal disjoint S!
    intro hmax hsat
    rcases hsat with ⟨a, ha⟩
    let U : Finset (GVert (n + 6) cs.length) := Finset.univ.image fun i => GVert.lit i (a i)
    let S : Finset (Finset (Fin (reduceN n φ))) := U.image (vSet n φ)
    have hUV : ∀ v ∈ U, v ∈ V := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (mem_graphVerts_iff cs _).mpr trivial
    have hSM : S ⊆ M := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨v, hvU, rfl⟩
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hUV v hvU))
    have hSdisj : (S : Set (Finset (Fin (reduceN n φ)))).PairwiseDisjoint id := by
      intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨v, hvU, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨w, hwU, rfl⟩
      have hvw : v ≠ w := fun h => hAB (congrArg (vSet n φ) h)
      refine (vSet_disjoint_iff n φ v w (hUV v hvU) (hUV w hwU)).mpr ⟨hvw, ?_⟩
      rcases Finset.mem_image.mp hvU with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hwU with ⟨i', _, rfl⟩
      simp only [graphAdj, decide_eq_false_iff_not, not_and]
      rintro rfl
      exact (hvw rfl).elim
    have hSmax : ∀ B ∈ M, ∃ A ∈ S, ¬ Disjoint A B := by
      intro B hBM
      rcases Finset.mem_image.mp hBM with ⟨u, huV, rfl⟩
      have huV' := List.mem_toFinset.mp huV
      -- Find v ∈ U that equals u or is adjacent to u
      have hex : ∃ v ∈ U, v = u ∨ graphAdj cs v u = true := by
        cases u with
        | lit i b =>
          refine ⟨GVert.lit i (a i), Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
          by_cases hb : a i = b
          · exact Or.inl (by rw [hb])
          · exact Or.inr (by simp [graphAdj, hb])
        | cls j =>
          obtain ⟨l, hlC, hlt⟩ := ha cs[j] (List.getElem_mem j.2)
          have hpos : a l.var = l.pos := by
            unfold evalLit at hlt
            cases hp : l.pos <;> simp [hp] at hlt ⊢ <;> exact hlt
          refine ⟨GVert.lit l.var (a l.var), Finset.mem_image_of_mem _ (Finset.mem_univ l.var), Or.inr ?_⟩
          simp only [graphAdj, hpos, decide_eq_true_eq]
          exact hlC
        | aux j k b =>
          obtain ⟨l, hlC, hlt⟩ := ha cs[j] (List.getElem_mem j.2)
          have hpos : a l.var = l.pos := by
            unfold evalLit at hlt
            cases hp : l.pos <;> simp [hp] at hlt ⊢ <;> exact hlt
          refine ⟨GVert.lit l.var (a l.var), Finset.mem_image_of_mem _ (Finset.mem_univ l.var), Or.inr ?_⟩
          simp only [graphAdj, hpos, decide_eq_true_eq]
          exact Or.inl hlC
      rcases hex with ⟨v, hvU, hvu⟩
      refine ⟨vSet n φ v, Finset.mem_image_of_mem _ hvU, ?_⟩
      intro hd
      have h := (vSet_disjoint_iff n φ v u (hUV v hvU) huV').mp hd
      rcases hvu with rfl | hadj
      · exact h.1 rfl
      · rw [h.2] at hadj; cases hadj
    have hSuniv := hmax S hSM hSdisj hSmax
    -- Index 0 of reduceCliques n φ is K0 = map GVert.cls (finRange cs.length), containing no lit!
    have hposN : 0 < reduceN n φ := by
      unfold reduceN reduceCliques
      simp
    have h0mem : (⟨0, hposN⟩ : Fin (reduceN n φ)) ∈ S.biUnion id := by
      rw [hSuniv]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp h0mem with ⟨A, hAS, h0A⟩
    rcases Finset.mem_image.mp hAS with ⟨v, hvU, rfl⟩
    rcases Finset.mem_image.mp hvU with ⟨i, _, rfl⟩
    have hvK0 : GVert.lit i (a i) ∈ (reduceCliques n φ)[0]'hposN := (Finset.mem_filter.mp h0A).2
    simp [reduceCliques] at hvK0

end CISReduction

end OMA.P_mo_405305_c3

theorem OMA.solution : type_of% @OMA.S_mo_405305_c3.main := by
  refine ⟨OMA.P_mo_405305_c3.part1, ?_⟩
  intro n φ
  have hsz := OMA.P_mo_405305_c3.reduceSize_bounds n φ
  exact ⟨hsz.1, hsz.2, OMA.P_mo_405305_c3.part2_iff n φ⟩
