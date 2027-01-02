import OMAStatements.S_mo_471139_c3

/-!
Proof of the shifted recursive formula for OEIS A329369 (`mo-471139-c3`).

Outline:
1. For any `m` and any `S : Finset (Fin m)`, the number of permutations `σ` of `Fin m` whose
   excedance set `excSet σ = {z | z < σ z}` is contained in `S` equals
   `∏ i : Fin m, (1 + (S.filter (· < i)).card)`.
2. By inclusion-exclusion, the count of permutations with exact excedance set `E` is `Phi m E 1`,
   where `Phi m E y = ∑ S ⊆ E, (-1)^(E.card - S.card) * ∏ i < m, (y + (S.filter (· < i)).card)`.
3. Prepending a `0`-bit multiplies `Phi` by `y`; prepending a `1`-bit applies
   `f ↦ y * (f (y + 1) - f y)`. Consequently, prepending `s` ones and `g` zeros above a
   `w`-bit suffix `v < 2^w` evaluates `a (v + (2^s - 1) * 2^(w + g))` as
   `(Delta1^[s - 1] (Delta (fun z => z^g * h z))) 1` where `h y = Phi (w + 1) (bitSet w v) y`.
4. Evaluating `H r` on point-mass basis functions yields `(-1)^r * (-1)^a * a! * S2 (r + 1) (a + 1)`
   (Stirling numbers of the second kind). An induction on `s` using the defining recurrence of `W`
   and Pascal absorption gives `∑ r ≤ k, (-1)^r * S2 (r + 1) (a + 1) * W (s - r) (k - r) (r + 1)
   = (-1)^k * (s - a).choose (s - k) * S2 (s + 1) (a + 1)`.
5. Substituting this into `recStep` cancels the factorials and reduces the outer double sum to the
   binomial inversion identity, yielding `(a + 1)^r * H s (δ (a + 1)) 1` on each basis vector.
6. Uniqueness of any sequence `b` satisfying the base values and `recStep` follows by strong
   induction on `n`.
-/

namespace OMA.P_mo_471139_c3

open Finset OMA.S_mo_471139_c3

/-! Part 1: Counting permutations by excedance subset and inclusion-exclusion -/

def excSet {m : ℕ} (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun z => z < σ z

def subPerms (m : ℕ) (S : Finset (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun σ => excSet σ ⊆ S

def eqPerms (m : ℕ) (E : Finset (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun σ => excSet σ = E

lemma mem_excSet {m : ℕ} {σ : Equiv.Perm (Fin m)} {z : Fin m} :
    z ∈ excSet σ ↔ z < σ z := by
  simp [excSet]

lemma last_not_mem_excSet {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Fin.last m ∉ excSet σ := by
  rw [mem_excSet]
  exact not_lt.mpr (Fin.le_last _)

lemma subPerms_erase_last {m : ℕ} (S : Finset (Fin (m + 1))) :
    subPerms (m + 1) (S.erase (Fin.last m)) = subPerms (m + 1) S := by
  ext σ
  simp only [subPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.trans (Finset.erase_subset _ _)
  · intro h z hz
    refine Finset.mem_erase.mpr ⟨?_, h hz⟩
    rintro rfl
    exact last_not_mem_excSet σ hz

/-- Restrict a permutation of `Fin (m + 1)` fixing `Fin.last m` to `Fin m`. -/
def restrictLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hfix : σ (Fin.last m) = Fin.last m) :
    Equiv.Perm (Fin m) where
  toFun z := ⟨(σ z.castSucc).val, by
    have hne : σ z.castSucc ≠ Fin.last m := by
      intro h
      have := σ.injective (h.trans hfix.symm)
      exact Fin.castSucc_ne_last z this
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ z.castSucc).isLt) (fun heq => hne (Fin.ext heq))⟩
  invFun z := ⟨(σ.symm z.castSucc).val, by
    have hfix' : σ.symm (Fin.last m) = Fin.last m := by
      apply σ.injective
      rw [σ.apply_symm_apply, hfix]
    have hne : σ.symm z.castSucc ≠ Fin.last m := by
      intro h
      have := σ.symm.injective (h.trans hfix'.symm)
      exact Fin.castSucc_ne_last z this
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ.symm z.castSucc).isLt) (fun heq => hne (Fin.ext heq))⟩
  left_inv z := by
    apply Fin.ext
    have h1 : (⟨(σ z.castSucc).val, by
      have hne : σ z.castSucc ≠ Fin.last m := by
        intro h
        have := σ.injective (h.trans hfix.symm)
        exact Fin.castSucc_ne_last z this
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ z.castSucc).isLt) (fun heq => hne (Fin.ext heq))⟩ :
      Fin m).castSucc = σ z.castSucc := by
      apply Fin.ext; rfl
    simp [h1]
  right_inv z := by
    apply Fin.ext
    have hfix' : σ.symm (Fin.last m) = Fin.last m := by
      apply σ.injective
      rw [σ.apply_symm_apply, hfix]
    have h1 : (⟨(σ.symm z.castSucc).val, by
      have hne : σ.symm z.castSucc ≠ Fin.last m := by
        intro h
        have := σ.symm.injective (h.trans hfix'.symm)
        exact Fin.castSucc_ne_last z this
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ.symm z.castSucc).isLt) (fun heq => hne (Fin.ext heq))⟩ :
      Fin m).castSucc = σ.symm z.castSucc := by
      apply Fin.ext; rfl
    simp [h1]

/-- Extend a permutation of `Fin m` to `Fin (m + 1)` fixing `Fin.last m`. -/
def extendLast {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun z := Fin.lastCases (Fin.last m) (fun i => (τ i).castSucc) z
  invFun z := Fin.lastCases (Fin.last m) (fun i => (τ.symm i).castSucc) z
  left_inv z := by
    refine Fin.lastCases ?_ ?_ z
    · simp
    · intro i; simp
  right_inv z := by
    refine Fin.lastCases ?_ ?_ z
    · simp
    · intro i; simp

lemma extendLast_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendLast τ (Fin.last m) = Fin.last m := by
  simp [extendLast]

lemma extendLast_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    extendLast τ i.castSucc = (τ i).castSucc := by
  simp [extendLast]

lemma restrictLast_castSucc {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hfix : σ (Fin.last m) = Fin.last m) (i : Fin m) :
    (restrictLast σ hfix i).castSucc = σ i.castSucc := by
  apply Fin.ext
  rfl

lemma extendLast_restrictLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hfix : σ (Fin.last m) = Fin.last m) :
    extendLast (restrictLast σ hfix) = σ := by
  ext z
  refine Fin.lastCases ?_ ?_ z
  · rw [extendLast_last, hfix]
  · intro i
    rw [extendLast_castSucc, restrictLast_castSucc]

lemma restrictLast_extendLast {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    restrictLast (extendLast τ) (extendLast_last τ) = τ := by
  ext i
  have h := restrictLast_castSucc (extendLast τ) (extendLast_last τ) i
  rw [extendLast_castSucc] at h
  exact congrArg Fin.val (Fin.castSucc_injective m h)

lemma card_subPerms_fiber {m : ℕ} (T : Finset (Fin (m + 1))) (hT : Fin.last m ∉ T)
    (x : Fin (m + 1)) (hx : x ∈ insert (Fin.last m) T) :
    ((subPerms (m + 1) T).filter fun σ => σ x = Fin.last m).card =
      (subPerms m (Finset.univ.filter fun z : Fin m => z.castSucc ∈ T)).card := by
  set S' : Finset (Fin m) := Finset.univ.filter fun z : Fin m => z.castSucc ∈ T
  refine Finset.card_bij
    (fun σ hσ => restrictLast (σ * Equiv.swap x (Fin.last m)) (by
      have h1 := (Finset.mem_filter.mp hσ).2
      simp [Equiv.Perm.mul_apply, h1]))
    ?_ ?_ ?_
  · intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσsub, hσx⟩
    have hsub : excSet σ ⊆ T := (Finset.mem_filter.mp hσsub).2
    simp only [subPerms, Finset.mem_filter, Finset.mem_univ, true_and]
    intro z hz
    rw [mem_excSet] at hz
    have hval : (restrictLast (σ * Equiv.swap x (Fin.last m)) (by simp [Equiv.Perm.mul_apply, hσx]) z).castSucc =
        (σ * Equiv.swap x (Fin.last m)) z.castSucc :=
      restrictLast_castSucc _ _ z
    have hlt : z.castSucc < (σ * Equiv.swap x (Fin.last m)) z.castSucc := by
      rw [← hval]
      exact Fin.castSucc_lt_castSucc_iff.mpr hz
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hzx : z.castSucc = x
    · rw [hzx]
      rcases Finset.mem_insert.mp hx with hxl | hxT
      · exfalso
        exact Fin.castSucc_ne_last z (hzx.trans hxl)
      · exact hxT
    · have hswap : Equiv.swap x (Fin.last m) z.castSucc = z.castSucc :=
        Equiv.swap_apply_of_ne_of_ne hzx (Fin.castSucc_ne_last z)
      rw [Equiv.Perm.mul_apply, hswap] at hlt
      exact hsub (mem_excSet.mpr hlt)
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have h1 := (Finset.mem_filter.mp hσ₁).2
    have h2 := (Finset.mem_filter.mp hσ₂).2
    have hfix1 : (σ₁ * Equiv.swap x (Fin.last m)) (Fin.last m) = Fin.last m := by
      simp [Equiv.Perm.mul_apply, h1]
    have hfix2 : (σ₂ * Equiv.swap x (Fin.last m)) (Fin.last m) = Fin.last m := by
      simp [Equiv.Perm.mul_apply, h2]
    have hext := congrArg extendLast heq
    rw [extendLast_restrictLast _ hfix1, extendLast_restrictLast _ hfix2] at hext
    exact mul_right_cancel hext
  · intro τ hτ
    have hτsub : excSet τ ⊆ S' := (Finset.mem_filter.mp hτ).2
    refine ⟨extendLast τ * Equiv.swap x (Fin.last m), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [subPerms, Finset.mem_filter, Finset.mem_univ, true_and]
        intro z hz
        rw [mem_excSet] at hz
        by_cases hzl : z = Fin.last m
        · subst hzl
          exact absurd hz (not_lt.mpr (Fin.le_last _))
        · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hzl
          by_cases hix : i.castSucc = x
          · rw [hix]
            rcases Finset.mem_insert.mp hx with hxl | hxT
            · exfalso
              exact Fin.castSucc_ne_last i (hix.trans hxl)
            · exact hxT
          · have hswap : Equiv.swap x (Fin.last m) i.castSucc = i.castSucc :=
              Equiv.swap_apply_of_ne_of_ne hix (Fin.castSucc_ne_last i)
            rw [Equiv.Perm.mul_apply, hswap, extendLast_castSucc] at hz
            have hi : i ∈ excSet τ := mem_excSet.mpr (Fin.castSucc_lt_castSucc_iff.mp hz)
            exact (Finset.mem_filter.mp (hτsub hi)).2
      · simp [Equiv.Perm.mul_apply, extendLast_last]
    · have hmul : (extendLast τ * Equiv.swap x (Fin.last m)) * Equiv.swap x (Fin.last m) = extendLast τ := by
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      ext i
      change (((extendLast τ * Equiv.swap x (Fin.last m)) * Equiv.swap x (Fin.last m)) i.castSucc).val =
        (τ i).val
      rw [hmul, extendLast_castSucc]
      rfl

lemma card_subPerms (m : ℕ) (S : Finset (Fin m)) :
    (subPerms m S).card = ∏ i : Fin m, (1 + (S.filter fun j => j < i).card) := by
  induction m with
  | zero =>
    have hcard : (subPerms 0 S).card = 1 := by
      have : subPerms 0 S = {1} := by
        ext σ
        simp only [subPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · intro _ z; exact Fin.elim0 z
      rw [this, Finset.card_singleton]
    simp [hcard]
  | succ m ih =>
    set T := S.erase (Fin.last m) with hT_def
    have hT_last : Fin.last m ∉ T := Finset.notMem_erase _ _
    set S' : Finset (Fin m) := Finset.univ.filter fun z : Fin m => z.castSucc ∈ T
    rw [← subPerms_erase_last S]
    have hpart : (subPerms (m + 1) T).card =
        ∑ x ∈ insert (Fin.last m) T, ((subPerms (m + 1) T).filter fun σ => σ x = Fin.last m).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hσ
          refine ⟨σ.symm (Fin.last m), ?_, hσ, σ.apply_symm_apply _⟩
          by_cases h : σ.symm (Fin.last m) = Fin.last m
          · exact Finset.mem_insert.mpr (Or.inl h)
          · apply Finset.mem_insert.mpr
            right
            have hsub : excSet σ ⊆ T := (Finset.mem_filter.mp hσ).2
            apply hsub
            rw [mem_excSet, σ.apply_symm_apply]
            exact lt_of_le_of_ne (Fin.le_last _) h
        · rintro ⟨_, _, hσ, _⟩
          exact hσ
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hxy (σ.injective ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
    rw [hpart]
    have hfib : ∀ x ∈ insert (Fin.last m) T,
        ((subPerms (m + 1) T).filter fun σ => σ x = Fin.last m).card = (subPerms m S').card :=
      fun x hx => card_subPerms_fiber T hT_last x hx
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      Finset.card_insert_of_notMem hT_last, ih S', Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl ?_
      intro i _
      congr 1
      refine Finset.card_bij (fun j _ => j.castSucc) ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjS', hji⟩
        have hjT : j.castSucc ∈ T := (Finset.mem_filter.mp hjS').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hjT, Fin.castSucc_lt_castSucc_iff.mpr hji⟩
      · intro j₁ _ j₂ _ h
        exact Fin.castSucc_injective m h
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbS, hbi⟩
        have hne : b ≠ Fin.last m := ne_of_lt (lt_trans hbi (Fin.castSucc_lt_last i))
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hne, hbS⟩⟩,
          Fin.castSucc_lt_castSucc_iff.mp hbi⟩, rfl⟩
    · rw [add_comm]
      congr 1
      have : S.filter (fun j => j < Fin.last m) = T := by
        ext j
        simp only [Finset.mem_filter, T, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨ne_of_lt h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, lt_of_le_of_ne (Fin.le_last j) h1⟩
      rw [this]

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ T ∈ D.powerset, (-1 : ℤ) ^ (D.card - T.card) = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro A hA B hB hab
        have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
        have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
        have := congrArg (fun u => u.erase x) hab
        simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this)]
      have hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
      have h1 : ∑ T ∈ s.powerset, (-1 : ℤ) ^ ((insert x s).card - T.card) =
          - ∑ T ∈ s.powerset, (-1 : ℤ) ^ (s.card - T.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro T hT
        have hle : T.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [hcard, show s.card + 1 - T.card = (s.card - T.card) + 1 by omega, pow_succ]
        ring
      have h2 : ∑ T ∈ s.powerset, (-1 : ℤ) ^ ((insert x s).card - (insert x T).card) =
          ∑ T ∈ s.powerset, (-1 : ℤ) ^ (s.card - T.card) := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
        rw [hcard, Finset.card_insert_of_notMem hxT, Nat.add_sub_add_right]
      rw [h1, h2, neg_add_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self x T))

lemma mobius_powerset {α : Type*} [DecidableEq α] (f : Finset α → ℤ) (E : Finset α) :
    ∑ S ∈ E.powerset, (-1 : ℤ) ^ (E.card - S.card) * (∑ U ∈ S.powerset, f U) = f E := by
  have h1 : ∀ S ∈ E.powerset,
      (-1 : ℤ) ^ (E.card - S.card) * (∑ U ∈ S.powerset, f U) =
        ∑ U ∈ E.powerset, if U ⊆ S then (-1 : ℤ) ^ (E.card - S.card) * f U else 0 := by
    intro S hS
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext U
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ U ∈ E.powerset,
      (∑ S ∈ E.powerset, if U ⊆ S then (-1 : ℤ) ^ (E.card - S.card) * f U else 0) =
        if U = E then f U else 0 := by
    intro U hU
    have hUE : U ⊆ E := Finset.mem_powerset.mp hU
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : ∑ S ∈ E.powerset.filter (fun S => U ⊆ S), (-1 : ℤ) ^ (E.card - S.card) =
        ∑ T ∈ (E \ U).powerset, (-1 : ℤ) ^ ((E \ U).card - T.card) := by
      refine Finset.sum_bij (fun S _ => S \ U) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) (Subset.refl _)
      · intro S₁ hS₁ S₂ hS₂ heq
        have hU1 : U ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have hU2 : U ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.sdiff_union_of_subset hU1, ← Finset.sdiff_union_of_subset hU2, heq]
      · intro T hT
        have hTEU : T ⊆ E \ U := Finset.mem_powerset.mp hT
        have hdisj : Disjoint T U := Disjoint.mono_left hTEU Finset.sdiff_disjoint
        refine ⟨T ∪ U, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hTEU.trans Finset.sdiff_subset) hUE), Finset.subset_union_right⟩
        · exact Finset.union_sdiff_cancel_right hdisj
      · intro S hS
        have hUS : U ⊆ S := (Finset.mem_filter.mp hS).2
        rw [Finset.card_sdiff, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hUE, Finset.inter_eq_left.mpr hUS]
        have hcard1 : U.card ≤ S.card := Finset.card_le_card hUS
        have hcard2 : S.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
        congr 1
        omega
    rw [hbij, sum_powerset_neg_one_pow]
    by_cases hEq : U = E
    · subst hEq; simp
    · have hne : E \ U ≠ ∅ := by
        intro hemp
        exact hEq (Finset.Subset.antisymm hUE (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [hEq, hne]
  rw [Finset.sum_congr rfl h2]
  simp

lemma card_subPerms_eq_sum_eqPerms (m : ℕ) (S : Finset (Fin m)) :
    ((subPerms m S).card : ℤ) = ∑ E ∈ S.powerset, ((eqPerms m E).card : ℤ) := by
  norm_cast
  rw [← Finset.card_biUnion]
  · congr 1
    ext σ
    simp [subPerms, eqPerms]
  · intro E₁ _ E₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

lemma card_eqPerms (m : ℕ) (E : Finset (Fin m)) :
    ((eqPerms m E).card : ℤ) =
      ∑ S ∈ E.powerset, (-1 : ℤ) ^ (E.card - S.card) *
        ∏ i : Fin m, (1 + ((S.filter fun j => j < i).card : ℤ)) := by
  have h := mobius_powerset (fun U => ((eqPerms m U).card : ℤ)) E
  rw [← h]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [← card_subPerms_eq_sum_eqPerms, card_subPerms]
  push_cast
  rfl

/-! Part 2: The polynomial function `Phi`, bit-sets, and prepending bits -/

def Phi (m : ℕ) (E : Finset ℕ) (y : ℤ) : ℤ :=
  ∑ S ∈ E.powerset, (-1 : ℤ) ^ (E.card - S.card) *
    ∏ i ∈ Finset.range m, (y + ((S.filter (· < i)).card : ℤ))

def bitSet (w n : ℕ) : Finset ℕ :=
  (Finset.range w).filter fun i => n.testBit (w - 1 - i)

lemma bitSet_subset_range (w n : ℕ) : bitSet w n ⊆ Finset.range w :=
  Finset.filter_subset _ _

lemma a_eq_Phi (n : ℕ) :
    (a n : ℤ) = Phi (n.size + 1) (bitSet n.size n) 1 := by
  set E_fin : Finset (Fin (n.size + 1)) :=
    Finset.univ.filter fun z : Fin (n.size + 1) => z.val ∈ bitSet n.size n
  have hexc : excPerms n = eqPerms (n.size + 1) E_fin := by
    ext σ
    unfold excPerms eqPerms
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, excSet]
    constructor
    · intro h
      ext z
      simp only [E_fin, Finset.mem_filter, Finset.mem_univ, true_and, bitSet, Finset.mem_range]
      have hmem : z.val + 1 ∈ (Finset.univ.filter fun z : Fin (n.size + 1) => z < σ z).image (fun z => z.val + 1) ↔
          z < σ z := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, hEq⟩
          have : w = z := Fin.ext (Nat.succ.inj hEq)
          rwa [← this]
        · intro hz
          exact ⟨z, hz, rfl⟩
      rw [← hmem, h]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨i, ⟨⟨hi1, him⟩, hbit⟩, hEq⟩
        have hzlt : z.val < n.size := by omega
        have hi_eq : i - 1 = n.size - 1 - z.val := by omega
        exact ⟨hzlt, by rwa [← hi_eq]⟩
      · rintro ⟨hzlt, hbit⟩
        refine ⟨n.size - z.val, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rwa [show n.size - z.val - 1 = n.size - 1 - z.val by omega]
    · intro h
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzE : z ∈ E_fin := by rw [← h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        have hzB := (Finset.mem_filter.mp hzE).2
        rcases Finset.mem_filter.mp hzB with ⟨hzlt, hbit⟩
        rw [Finset.mem_range] at hzlt
        refine ⟨n.size - z.val, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rwa [show n.size - z.val - 1 = n.size - 1 - z.val by omega]
      · rintro ⟨i, ⟨⟨hi1, him⟩, hbit⟩, rfl⟩
        have hlt : n.size - i < n.size + 1 := by omega
        refine ⟨⟨n.size - i, hlt⟩, ?_, by dsimp only; omega⟩
        have hmem : (⟨n.size - i, hlt⟩ : Fin (n.size + 1)) ∈ E_fin := by
          simp only [E_fin, Finset.mem_filter, Finset.mem_univ, true_and, bitSet, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rwa [show n.size - 1 - (n.size - i) = i - 1 by omega]
        rw [← h] at hmem
        exact (Finset.mem_filter.mp hmem).2
  have ha : a n = (eqPerms (n.size + 1) E_fin).card := by
    unfold a
    rw [hexc]
  rw [ha, card_eqPerms]
  unfold Phi
  have himg : E_fin.image Fin.val = bitSet n.size n := by
    ext x
    simp only [Finset.mem_image, E_fin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx
      have hxlt : x < n.size := Finset.mem_range.mp (bitSet_subset_range n.size n hx)
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← himg]
  refine Finset.sum_bij (fun S _ => S.image Fin.val) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    exact Finset.image_subset_image hS
  · intro S₁ _ S₂ _ hEq
    exact Finset.image_injective Fin.val_injective hEq
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨E_fin.filter (fun z => z.val ∈ T), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨_, hzT⟩, rfl⟩; exact hzT
    · intro hxT
      rcases Finset.mem_image.mp (hT hxT) with ⟨z, hzE, rfl⟩
      exact ⟨z, ⟨hzE, hxT⟩, rfl⟩
  · intro S _
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_image_of_injective _ Fin.val_injective]
    congr 1
    simp only [Fin.lt_def]
    rw [Fin.prod_univ_eq_prod_range (fun i => (1 : ℤ) + ((S.filter fun j => j.val < i).card : ℤ))]
    refine Finset.prod_congr rfl ?_
    intro i _
    congr 2
    have : (S.image Fin.val).filter (· < i) = (S.filter fun j => j.val < i).image Fin.val := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hji⟩; exact ⟨j, ⟨hj, hji⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hji⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, hji⟩
    rw [this, Finset.card_image_of_injective _ Fin.val_injective]

lemma card_filter_image_succ (S : Finset ℕ) (k : ℕ) :
    ((S.image (· + 1)).filter (· < k + 1)).card = (S.filter (· < k)).card := by
  have : (S.image (· + 1)).filter (· < k + 1) = (S.filter (· < k)).image (· + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hlt⟩; exact ⟨a, ⟨ha, Nat.lt_of_succ_lt_succ hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, Nat.succ_lt_succ hlt⟩
  rw [this, Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]

lemma card_filter_insert_zero_image_succ (S : Finset ℕ) (k : ℕ) :
    ((insert 0 (S.image (· + 1))).filter (· < k + 1)).card = (S.filter (· < k)).card + 1 := by
  have h0 : 0 ∉ S.image (· + 1) := by
    simp
  rw [Finset.filter_insert, if_pos (Nat.succ_pos k), Finset.card_insert_of_notMem,
    card_filter_image_succ]
  intro h
  exact h0 (Finset.mem_filter.mp h).1

lemma Phi_prepend_zero (m : ℕ) (E : Finset ℕ) (y : ℤ) :
    Phi (m + 1) (E.image (· + 1)) y = y * Phi m E y := by
  unfold Phi
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun S _ => S.image (· + 1)) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    exact Finset.image_subset_image hS
  · intro S₁ _ S₂ _ hEq
    exact Finset.image_injective (fun _ _ h => Nat.succ.inj h) hEq
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨E.filter (fun a => a + 1 ∈ T), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, haT⟩, rfl⟩; exact haT
    · intro hxT
      rcases Finset.mem_image.mp (hT hxT) with ⟨a, haE, rfl⟩
      exact ⟨a, ⟨haE, hxT⟩, rfl⟩
  · intro S _
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h),
      Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h),
      Finset.prod_range_succ']
    have h0 : ((S.image (· + 1)).filter (· < 0)).card = 0 := by simp
    rw [h0, Nat.cast_zero, add_zero]
    have hprod : ∏ k ∈ Finset.range m, (y + (((S.image (· + 1)).filter (· < k + 1)).card : ℤ)) =
        ∏ k ∈ Finset.range m, (y + ((S.filter (· < k)).card : ℤ)) := by
      refine Finset.prod_congr rfl ?_
      intro k _
      rw [card_filter_image_succ]
    rw [hprod]
    ring

lemma Phi_prepend_one (m : ℕ) (E : Finset ℕ) (y : ℤ) :
    Phi (m + 1) (insert 0 (E.image (· + 1))) y = y * (Phi m E (y + 1) - Phi m E y) := by
  have h0 : 0 ∉ E.image (· + 1) := by simp
  have hcard : (insert 0 (E.image (· + 1))).card = E.card + 1 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
  unfold Phi
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (by
      intro A hA B hB hEq
      have h0A : 0 ∉ A := fun h => h0 (Finset.mem_powerset.mp hA h)
      have h0B : 0 ∉ B := fun h => h0 (Finset.mem_powerset.mp hB h)
      have := congrArg (fun u => u.erase 0) hEq
      simpa [Finset.erase_insert h0A, Finset.erase_insert h0B] using this)]
    have hpart1 :
        ∑ S ∈ (E.image (· + 1)).powerset,
          (-1 : ℤ) ^ ((insert 0 (E.image (· + 1))).card - S.card) *
            ∏ i ∈ Finset.range (m + 1), (y + ((S.filter (· < i)).card : ℤ)) =
        - (y * Phi m E y) := by
      rw [← Phi_prepend_zero]
      unfold Phi
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro S hS
      have hle : S.card ≤ (E.image (· + 1)).card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hcardE : (E.image (· + 1)).card = E.card :=
        Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
      rw [hcard, ← hcardE, show (E.image (· + 1)).card + 1 - S.card = ((E.image (· + 1)).card - S.card) + 1 by omega,
        pow_succ]
      ring
    have hpart2 :
        ∑ S ∈ (E.image (· + 1)).powerset,
          (-1 : ℤ) ^ ((insert 0 (E.image (· + 1))).card - (insert 0 S).card) *
            ∏ i ∈ Finset.range (m + 1), (y + (((insert 0 S).filter (· < i)).card : ℤ)) =
        y * Phi m E (y + 1) := by
      unfold Phi
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun S _ => S.image (· + 1)) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset] at hS ⊢
        exact Finset.image_subset_image hS
      · intro S₁ _ S₂ _ hEq
        exact Finset.image_injective (fun _ _ h => Nat.succ.inj h) hEq
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨E.filter (fun a => a + 1 ∈ T), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, haT⟩, rfl⟩; exact haT
        · intro hxT
          rcases Finset.mem_image.mp (hT hxT) with ⟨a, haE, rfl⟩
          exact ⟨a, ⟨haE, hxT⟩, rfl⟩
      · intro S _
        have h0S : 0 ∉ S.image (· + 1) := by simp
        rw [hcard, Finset.card_insert_of_notMem h0S,
          Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h),
          Nat.add_sub_add_right, Finset.prod_range_succ']
        have h0f : ((insert 0 (S.image (· + 1))).filter (· < 0)).card = 0 := by simp
        rw [h0f, Nat.cast_zero, add_zero]
        have hprod :
            ∏ k ∈ Finset.range m, (y + (((insert 0 (S.image (· + 1))).filter (· < k + 1)).card : ℤ)) =
              ∏ k ∈ Finset.range m, ((y + 1) + ((S.filter (· < k)).card : ℤ)) := by
          refine Finset.prod_congr rfl ?_
          intro k _
          rw [card_filter_insert_zero_image_succ]
          push_cast
          ring
        rw [hprod]
        ring
    rw [hpart1, hpart2]
    unfold Phi
    ring
  · rw [Finset.disjoint_left]
    intro U hU1 hU2
    rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
    exact h0 (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self 0 T))

lemma testBit_add_two_pow {v w j : ℕ} (hv : v < 2 ^ w) :
    (v + 2 ^ w).testBit j = if j = w then true else v.testBit j := by
  induction j generalizing v w with
  | zero =>
    cases w with
    | zero =>
      have hv0 : v = 0 := by omega
      subst hv0
      simp
    | succ w' =>
      have hmod : (v + 2 ^ (w' + 1)) % 2 = v % 2 := by
        rw [pow_succ]
        omega
      simp only [Nat.testBit_zero, Nat.zero_ne_add_one, ↓reduceIte, hmod]
  | succ j' ih =>
    cases w with
    | zero =>
      have hv0 : v = 0 := by omega
      subst hv0
      simp [Nat.testBit_succ]
    | succ w' =>
      have hdiv : (v + 2 ^ (w' + 1)) / 2 = v / 2 + 2 ^ w' := by
        rw [pow_succ]
        omega
      have hv' : v / 2 < 2 ^ w' := by
        rw [pow_succ] at hv
        omega
      rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, ih hv']
      simp

lemma bitSet_succ_of_lt {w v : ℕ} (hv : v < 2 ^ w) :
    bitSet (w + 1) v = (bitSet w v).image (· + 1) := by
  ext x
  simp only [bitSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, hbit⟩
    cases x with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero] at hbit
      rw [Nat.testBit_lt_two_pow hv] at hbit
      exact absurd hbit (by decide)
    | succ k =>
      refine ⟨k, ⟨Nat.lt_of_succ_lt_succ hx, ?_⟩, rfl⟩
      rwa [show w - 1 - k = w + 1 - 1 - (k + 1) by omega]
  · rintro ⟨k, ⟨hk, hbit⟩, rfl⟩
    refine ⟨Nat.succ_lt_succ hk, ?_⟩
    rwa [show w + 1 - 1 - (k + 1) = w - 1 - k by omega]

lemma bitSet_succ_add_two_pow {w v : ℕ} (hv : v < 2 ^ w) :
    bitSet (w + 1) (v + 2 ^ w) = insert 0 ((bitSet w v).image (· + 1)) := by
  ext x
  simp only [bitSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hx, hbit⟩
    cases x with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      refine ⟨k, ⟨Nat.lt_of_succ_lt_succ hx, ?_⟩, rfl⟩
      rw [show w + 1 - 1 - (k + 1) = w - 1 - k by omega] at hbit
      rw [testBit_add_two_pow hv] at hbit
      have hne : w - 1 - k ≠ w := by omega
      simpa [hne] using hbit
  · rintro (rfl | ⟨k, ⟨hk, hbit⟩, rfl⟩)
    · refine ⟨Nat.succ_pos w, ?_⟩
      simp [testBit_add_two_pow hv]
    · refine ⟨Nat.succ_lt_succ hk, ?_⟩
      rw [show w + 1 - 1 - (k + 1) = w - 1 - k by omega, testBit_add_two_pow hv]
      have hne : w - 1 - k ≠ w := by omega
      simpa [hne] using hbit

lemma Phi_bitSet_eq_a {w v : ℕ} (hw : v.size ≤ w) :
    Phi (w + 1) (bitSet w v) 1 = (a v : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  induction d with
  | zero =>
    simpa using (a_eq_Phi v).symm
  | succ d ih =>
    have hlt : v < 2 ^ (v.size + d) :=
      lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    rw [show v.size + (d + 1) = (v.size + d) + 1 by omega, bitSet_succ_of_lt hlt,
      Phi_prepend_zero, one_mul, ih (Nat.le_add_right _ _)]

lemma Phi_bitSet_prepend_zeros {w v : ℕ} (hv : v < 2 ^ w) (g : ℕ) (y : ℤ) :
    Phi (w + g + 1) (bitSet (w + g) v) y = y ^ g * Phi (w + 1) (bitSet w v) y := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hlt : v < 2 ^ (w + g) :=
      lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    rw [show w + (g + 1) = (w + g) + 1 by omega, bitSet_succ_of_lt hlt,
      Phi_prepend_zero, ih, pow_succ']
    ring

/-! Part 3: Difference operators `Delta`, `Delta1`, `H`, `G`, and Stirling basis -/

def Delta (f : ℤ → ℤ) (y : ℤ) : ℤ := f (y + 1) - f y

def Delta1 (f : ℤ → ℤ) (y : ℤ) : ℤ := (y + 1) * f (y + 1) - y * f y

def H : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, h => h
  | r + 1, h => Delta1^[r] (Delta h)

def G (s g : ℕ) (h : ℤ → ℤ) (y : ℤ) : ℤ :=
  H s (fun z => z ^ g * h z) y

lemma Phi_bitSet_prepend_ones_zeros {w v : ℕ} (hv : v < 2 ^ w) (s g : ℕ) (hs : 0 < s) (y : ℤ) :
    Phi (w + g + s + 1) (bitSet (w + g + s) (v + (2 ^ s - 1) * 2 ^ (w + g))) y =
      y * G s g (fun z => Phi (w + 1) (bitSet w v) z) y := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  clear hs
  induction s' generalizing y with
  | zero =>
    have hlt : v < 2 ^ (w + g) :=
      lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    have h1 : v + (2 ^ 1 - 1) * 2 ^ (w + g) = v + 2 ^ (w + g) := by ring
    rw [h1, bitSet_succ_add_two_pow hlt, Phi_prepend_one]
    simp only [G, H, Function.iterate_zero, id_eq, Delta]
    rw [Phi_bitSet_prepend_zeros hv g (y + 1), Phi_bitSet_prepend_zeros hv g y]
  | succ s' ih =>
    have hlt_prev : v + (2 ^ (s' + 1) - 1) * 2 ^ (w + g) < 2 ^ (w + g + (s' + 1)) := by
      have h1 : 1 ≤ 2 ^ (s' + 1) := Nat.one_le_two_pow
      have h2 : (2 ^ (s' + 1) - 1) * 2 ^ (w + g) + 2 ^ (w + g) = 2 ^ (w + g + (s' + 1)) := by
        rw [← add_one_mul, Nat.sub_add_cancel h1, mul_comm, ← pow_add]
      have hv' : v < 2 ^ (w + g) :=
        lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
      omega
    have hstep : v + (2 ^ (s' + 2) - 1) * 2 ^ (w + g) =
        (v + (2 ^ (s' + 1) - 1) * 2 ^ (w + g)) + 2 ^ (w + g + (s' + 1)) := by
      have h1 : 1 ≤ 2 ^ (s' + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (s' + 2) = 2 ^ (s' + 1) + 2 ^ (s' + 1) := by
        rw [pow_succ, mul_two]
      have h3 : (2 ^ (s' + 2) - 1) * 2 ^ (w + g) =
          (2 ^ (s' + 1) - 1) * 2 ^ (w + g) + 2 ^ (s' + 1) * 2 ^ (w + g) := by
        rw [← add_mul]
        congr 1
        omega
      rw [h3, show 2 ^ (s' + 1) * 2 ^ (w + g) = 2 ^ (w + g + (s' + 1)) by rw [mul_comm, ← pow_add]]
      omega
    rw [show w + g + (s' + 2) = (w + g + (s' + 1)) + 1 by omega, hstep,
      bitSet_succ_add_two_pow hlt_prev, Phi_prepend_one]
    have hih1 := ih (y + 1)
    have hih0 := ih y
    rw [hih1, hih0]
    simp only [G, H, Function.iterate_succ_apply', Delta1]

lemma a_prepend_ones_zeros {w v : ℕ} (hv : v < 2 ^ w) (s g : ℕ) (hs : 0 < s) :
    (a (v + (2 ^ s - 1) * 2 ^ (w + g)) : ℤ) =
      G s g (fun z => Phi (w + 1) (bitSet w v) z) 1 := by
  have hlt : v + (2 ^ s - 1) * 2 ^ (w + g) < 2 ^ (w + g + s) := by
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have h2 : (2 ^ s - 1) * 2 ^ (w + g) + 2 ^ (w + g) = 2 ^ (w + g + s) := by
      rw [← add_one_mul, Nat.sub_add_cancel h1, mul_comm, ← pow_add]
    have hv' : v < 2 ^ (w + g) :=
      lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    omega
  have hsize : (v + (2 ^ s - 1) * 2 ^ (w + g)).size ≤ w + g + s := Nat.size_le.mpr hlt
  rw [← Phi_bitSet_eq_a hsize, Phi_bitSet_prepend_ones_zeros hv s g hs 1, one_mul]

lemma a_mersenne (k : ℕ) : a (2 ^ k - 1) = 1 := by
  cases k with
  | zero =>
    have h : (a 0 : ℤ) = 1 := by
      rw [a_eq_Phi]
      simp [Phi, bitSet]
    exact_mod_cast h
  | succ k' =>
    have hv : (0 : ℕ) < 2 ^ 0 := by norm_num
    have h := a_prepend_ones_zeros hv (k' + 1) 0 (Nat.succ_pos k')
    simp only [zero_add, pow_zero, mul_one, bitSet, Finset.range_zero, Finset.filter_empty] at h
    have hPhi : ∀ z : ℤ, Phi 1 ∅ z = z := fun z => by
      simp [Phi]
    have hDelta : Delta (fun z : ℤ => z ^ 0 * Phi 1 ∅ z) = fun _ => 1 := by
      funext z
      simp [Delta, hPhi]
    have hD1 : ∀ r : ℕ, Delta1^[r] (fun _ : ℤ => (1 : ℤ)) = fun _ => 1 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih]
        funext z
        simp [Delta1]
    have hG : G (k' + 1) 0 (fun z => Phi 1 ∅ z) 1 = 1 := by
      simp only [G, H, hDelta, hD1]
    rw [hG] at h
    exact_mod_cast h

/-! Part 4: Point-mass basis, Stirling numbers of the second kind, and `W` identity -/

def delta (c z : ℤ) : ℤ := if z = c then 1 else 0

def S2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S2 n (k + 1) + S2 n k

lemma S2_eq_zero_of_lt {n k : ℕ} (h : n < k) : S2 n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [S2]
      rw [ih (by omega), ih (by omega)]
      simp

lemma S2_succ_one (n : ℕ) : S2 (n + 1) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 * S2 (n + 1) 1 + S2 (n + 1) 0 = 1
    rw [ih]
    rfl

lemma Delta_add (f g : ℤ → ℤ) : Delta (fun z => f z + g z) = fun z => Delta f z + Delta g z := by
  funext z; simp [Delta]; ring

lemma Delta_const_mul (c : ℤ) (f : ℤ → ℤ) : Delta (fun z => c * f z) = fun z => c * Delta f z := by
  funext z; simp [Delta]; ring

lemma Delta_zero : Delta (fun _ => 0) = fun _ => 0 := by
  funext z; simp [Delta]

lemma Delta1_add (f g : ℤ → ℤ) : Delta1 (fun z => f z + g z) = fun z => Delta1 f z + Delta1 g z := by
  funext z; simp [Delta1]; ring

lemma Delta1_const_mul (c : ℤ) (f : ℤ → ℤ) :
    Delta1 (fun z => c * f z) = fun z => c * Delta1 f z := by
  funext z; simp [Delta1]; ring

lemma Delta1_zero : Delta1 (fun _ => 0) = fun _ => 0 := by
  funext z; simp [Delta1]

lemma Delta1_iter_add (r : ℕ) (f g : ℤ → ℤ) :
    Delta1^[r] (fun z => f z + g z) = fun z => Delta1^[r] f z + Delta1^[r] g z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Delta1_add]
    funext z
    simp [Function.iterate_succ_apply']

lemma Delta1_iter_const_mul (r : ℕ) (c : ℤ) (f : ℤ → ℤ) :
    Delta1^[r] (fun z => c * f z) = fun z => c * Delta1^[r] f z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Delta1_const_mul]
    funext z
    simp [Function.iterate_succ_apply']

lemma Delta1_iter_zero (r : ℕ) : Delta1^[r] (fun _ => 0) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Delta1_zero]

lemma Delta1_iter_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ℕ) (f : ι → ℤ → ℤ) (y : ℤ) :
    Delta1^[r] (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, Delta1^[r] (f i) y := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Delta1_iter_zero]
  | insert a s ha ih =>
    have hfun : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun, Delta1_iter_add]
    dsimp only
    rw [ih, Finset.sum_insert ha]

lemma H_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ℕ) (f : ι → ℤ → ℤ) (y : ℤ) :
    H r (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, H r (f i) y := by
  cases r with
  | zero => rfl
  | succ r' =>
    have hD : Delta (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, Delta (f i) z := by
      funext z
      simp [Delta, Finset.sum_sub_distrib]
    simp only [H, hD, Delta1_iter_sum]

lemma H_const_mul (r : ℕ) (c : ℤ) (f : ℤ → ℤ) (y : ℤ) :
    H r (fun z => c * f z) y = c * H r f y := by
  cases r with
  | zero => rfl
  | succ r' =>
    simp only [H, Delta_const_mul, Delta1_iter_const_mul]

lemma Delta1_iter_congr {r : ℕ} {f g : ℤ → ℤ} {y : ℤ}
    (hfg : ∀ z, y ≤ z → z ≤ y + r → f z = g z) :
    Delta1^[r] f y = Delta1^[r] g y := by
  induction r generalizing y with
  | zero =>
    exact hfg y (le_refl _) (by omega)
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [Delta1]
    have h1 := ih (y := y + 1) (fun z hz1 hz2 => hfg z (by omega) (by omega))
    have h2 := ih (y := y) (fun z hz1 hz2 => hfg z (by omega) (by omega))
    rw [h1, h2]

lemma H_congr {r : ℕ} {f g : ℤ → ℤ} {y : ℤ}
    (hfg : ∀ z, y ≤ z → z ≤ y + r → f z = g z) :
    H r f y = H r g y := by
  cases r with
  | zero => exact hfg y (le_refl _) (by omega)
  | succ r' =>
    simp only [H]
    refine Delta1_iter_congr ?_
    intro z hz1 hz2
    simp only [Delta]
    rw [hfg (z + 1) (by omega) (by omega), hfg z (by omega) (by omega)]

lemma Delta_delta (c : ℤ) :
    Delta (delta c) = fun z => delta (c - 1) z - delta c z := by
  funext z
  simp only [Delta, delta]
  by_cases h1 : z + 1 = c
  · have h2 : z = c - 1 := by omega
    have h3 : z ≠ c := by omega
    rw [if_pos h1, if_pos h2, if_neg h3]
  · have h2 : z ≠ c - 1 := by omega
    by_cases h3 : z = c
    · rw [if_neg h1, if_neg h2, if_pos h3]
    · rw [if_neg h1, if_neg h2, if_neg h3]

lemma Delta1_delta (c : ℤ) :
    Delta1 (delta c) = fun z => c * delta (c - 1) z + (-c) * delta c z := by
  funext z
  simp only [Delta1, delta]
  by_cases h1 : z + 1 = c
  · have h2 : z = c - 1 := by omega
    have h3 : z ≠ c := by omega
    rw [if_pos h1, if_pos h2, if_neg h3, h1]
    ring
  · have h2 : z ≠ c - 1 := by omega
    by_cases h3 : z = c
    · rw [if_neg h1, if_neg h2, if_pos h3, h3]
      ring
    · rw [if_neg h1, if_neg h2, if_neg h3]
      ring

lemma Delta1_iter_delta_zero (r : ℕ) : Delta1^[r] (delta 0) 1 = 0 := by
  cases r with
  | zero => simp [delta]
  | succ r' =>
    rw [Function.iterate_succ_apply, Delta1_delta]
    simp [Delta1_iter_zero]

lemma Delta1_iter_delta_nat (r a : ℕ) :
    Delta1^[r] (delta (a + 1 : ℕ)) 1 =
      (-1 : ℤ) ^ r * (-1 : ℤ) ^ a * ((a + 1).factorial : ℤ) * (S2 (r + 1) (a + 1) : ℤ) := by
  induction r generalizing a with
  | zero =>
    cases a with
    | zero => simp [delta, S2]
    | succ a' =>
      simp only [Function.iterate_zero, id_eq, delta, S2, mul_zero]
      split_ifs <;> omega
  | succ r ih =>
    rw [Function.iterate_succ_apply, Delta1_delta, Delta1_iter_add,
      Delta1_iter_const_mul, Delta1_iter_const_mul]
    dsimp only
    have hsub : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by omega
    rw [hsub]
    cases a with
    | zero =>
      rw [Nat.cast_zero, Delta1_iter_delta_zero, ih 0, Nat.zero_add,
        S2_succ_one (r + 1), S2_succ_one r]
      simp only [Nat.factorial_one, Nat.cast_one, mul_zero, zero_add, pow_zero, mul_one,
        pow_succ]
      ring
    | succ a' =>
      rw [ih a', ih (a' + 1)]
      have hfac : (((a' + 1 + 1).factorial : ℕ) : ℤ) = ((a' + 1 + 1 : ℕ) : ℤ) * ((a' + 1).factorial : ℤ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hS2 : (S2 (r + 1 + 1) (a' + 1 + 1) : ℤ) =
          ((a' + 1 + 1 : ℕ) : ℤ) * (S2 (r + 1) (a' + 1 + 1) : ℤ) + (S2 (r + 1) (a' + 1) : ℤ) := by
        change (((a' + 1 + 1) * S2 (r + 1) (a' + 1 + 1) + S2 (r + 1) (a' + 1) : ℕ) : ℤ) = _
        push_cast
        ring
      rw [hS2, hfac, pow_succ (-1 : ℤ) r, pow_succ (-1 : ℤ) a']
      push_cast
      ring

lemma H_delta (r a : ℕ) :
    H r (delta (a + 1 : ℕ)) 1 =
      (-1 : ℤ) ^ r * (-1 : ℤ) ^ a * (a.factorial : ℤ) * (S2 (r + 1) (a + 1) : ℤ) := by
  cases r with
  | zero =>
    cases a with
    | zero => simp [H, delta, S2]
    | succ a' =>
      simp only [H, delta, S2, mul_zero]
      split_ifs <;> omega
  | succ r' =>
    have hD : Delta1^[r' + 1] (delta (a + 1 : ℕ)) 1 =
        ((a + 1 : ℕ) : ℤ) * H (r' + 1) (delta (a + 1 : ℕ)) 1 := by
      rw [Function.iterate_succ_apply, Delta1_delta, Delta1_iter_add,
        Delta1_iter_const_mul, Delta1_iter_const_mul]
      simp only [H, Delta_delta]
      have hsub : (fun z => delta (((a + 1 : ℕ) : ℤ) - 1) z - delta (a + 1 : ℕ) z) =
          fun z => delta (((a + 1 : ℕ) : ℤ) - 1) z + (-1 : ℤ) * delta (a + 1 : ℕ) z := by
        funext z; ring
      rw [hsub, Delta1_iter_add, Delta1_iter_const_mul]
      ring
    have h1 := Delta1_iter_delta_nat (r' + 1) a
    rw [hD] at h1
    have hfac : (((a + 1).factorial : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) * (a.factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac] at h1
    have hne : ((a + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linarith

lemma G_delta (s g a : ℕ) :
    G s g (delta (a + 1 : ℕ)) 1 = ((a + 1 : ℕ) : ℤ) ^ g * H s (delta (a + 1 : ℕ)) 1 := by
  unfold G
  have hfun : (fun z : ℤ => z ^ g * delta (a + 1 : ℕ) z) =
      fun z => ((a + 1 : ℕ) : ℤ) ^ g * delta (a + 1 : ℕ) z := by
    funext z
    simp only [delta]
    split_ifs with hz
    · subst hz; rfl
    · simp
  rw [hfun, H_const_mul]

lemma H_expand (s r : ℕ) (hrs : r ≤ s) (h : ℤ → ℤ) :
    H r h 1 = ∑ a ∈ Finset.range (s + 1), h (a + 1 : ℕ) * H r (delta (a + 1 : ℕ)) 1 := by
  have hcongr : H r h 1 =
      H r (fun z => ∑ a ∈ Finset.range (s + 1), h (a + 1 : ℕ) * delta (a + 1 : ℕ) z) 1 := by
    refine H_congr ?_
    intro z hz1 hz2
    have hznat : ∃ a : ℕ, a < s + 1 ∧ z = ((a + 1 : ℕ) : ℤ) := by
      refine ⟨(z - 1).toNat, ?_, ?_⟩
      · omega
      · omega
    rcases hznat with ⟨a, ha, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp [delta]
    · intro b _ hba
      simp [delta, Ne.symm hba]
    · intro hna
      exact absurd (Finset.mem_range.mpr ha) hna
  rw [hcongr, H_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  exact H_const_mul r _ _ 1

lemma G_expand (s g : ℕ) (h : ℤ → ℤ) :
    G s g h 1 =
      ∑ a ∈ Finset.range (s + 1), h (a + 1 : ℕ) * ((a + 1 : ℕ) : ℤ) ^ g * H s (delta (a + 1 : ℕ)) 1 := by
  unfold G
  rw [H_expand s s (le_refl s) (fun z => z ^ g * h z)]
  refine Finset.sum_congr rfl ?_
  intro a _
  ring

/-! Part 5: Properties of `W` and the Stirling-`W` identity -/

lemma W_eq_zero_of_lt {n k m : ℕ} (h : n < k) : W n k m = 0 := by
  cases m with
  | zero => simp [W]
  | succ m' =>
    cases n with
    | zero =>
      cases k with
      | zero => omega
      | succ k' => simp [W]
    | succ n' =>
      rw [W.eq_def]
      dsimp only
      have hnot : ¬ k ≤ n' + 1 := by omega
      simp [hnot]

lemma W_diag_eq_zero {n m : ℕ} (hn : 0 < n) : W n n m = 0 := by
  induction hsum : n + m using Nat.strongRecOn generalizing n m with
  | ind d ih =>
    cases m with
    | zero => simp [W]
    | succ m' =>
      cases n with
      | zero => omega
      | succ n' =>
        rw [W]
        simp only [le_refl, ↓reduceIte, Nat.sub_self, zero_mul, add_zero]
        rw [W_eq_zero_of_lt (Nat.lt_succ_self n'), mul_zero, zero_add]
        exact ih (n' + 1 + m') (by omega) (Nat.succ_pos n') rfl

lemma W_zero_one (n : ℕ) : W n 0 1 = 1 := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    rw [W]
    simp [W, ih]

lemma choose_absorb_int (A B : ℕ) (hB : 0 < B) :
    ((A : ℤ) - (B : ℤ) + 1) * (A.choose (B - 1) : ℤ) = (B : ℤ) * (A.choose B : ℤ) := by
  by_cases hle : B ≤ A
  · have h := Nat.choose_succ_right_eq A (B - 1)
    rw [Nat.sub_add_cancel hB] at h
    have hz : ((A.choose B * B : ℕ) : ℤ) = ((A.choose (B - 1) * (A - (B - 1)) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast at hz
    have hsub : ((A - (B - 1) : ℕ) : ℤ) = (A : ℤ) - (B : ℤ) + 1 := by omega
    rw [hsub] at hz
    linarith
  · have hgt : A < B := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    by_cases heq : B = A + 1
    · subst heq; push_cast; ring
    · have hgt2 : A < B - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt2, Nat.cast_zero, mul_zero]

lemma choose_pascal_int (A B : ℕ) (hB : 0 < B) :
    ((A.choose (B - 1) : ℤ) + (A.choose B : ℤ)) = ((A + 1).choose B : ℤ) := by
  obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB)
  simp only [Nat.choose_succ_succ]
  push_cast
  ring

lemma sum_S2_W (s k a : ℕ) (hks : k ≤ s) :
    ∑ r ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s - r) (k - r) (r + 1) : ℤ) =
    (-1 : ℤ) ^ k * ((s - a).choose (s - k) : ℤ) * (S2 (s + 1) (a + 1) : ℤ) := by
  induction s generalizing k a with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    simp [W]
  | succ s' ih =>
    by_cases hkeq : k = s' + 1
    · subst hkeq
      rw [Finset.sum_range_succ]
      have hprev : ∑ r ∈ Finset.range (s' + 1),
          (-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' + 1 - r) (s' + 1 - r) (r + 1) : ℤ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro r hr
        rw [Finset.mem_range] at hr
        rw [W_diag_eq_zero (by omega)]
        simp
      rw [hprev, zero_add, Nat.sub_self, Nat.choose_zero_right]
      simp [W]
    · have hk_le : k ≤ s' := by omega
      cases k with
      | zero =>
        rw [Nat.zero_add, Finset.sum_range_one]
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.zero_add, W_zero_one, Nat.cast_one, mul_one]
        cases a with
        | zero =>
          rw [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.zero_add,
            S2_succ_one (s' + 1)]
          rfl
        | succ a' =>
          have hlt : s' + 1 - (a' + 1) < s' + 1 := by omega
          rw [Nat.choose_eq_zero_of_lt hlt]
          simp [S2]
      | succ k' =>
        have hk'_le : k' ≤ s' := by omega
        have hexpand : ∀ r ∈ Finset.range (k' + 2),
            (-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' + 1 - r) (k' + 1 - r) (r + 1) : ℤ) =
              ((k' + 2 : ℤ) * ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' - r) (k' + 1 - r) (r + 1) : ℤ))) +
              (if r < k' + 1 then
                ((s' - k' : ℕ) : ℤ) * ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' - r) (k' - r) (r + 1) : ℤ))
              else 0) +
              ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' + 1 - r) (k' + 1 - r) r : ℤ)) := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hs_sub : s' + 1 - r = (s' - r) + 1 := by omega
          rw [hs_sub, W.eq_def]
          dsimp only
          have hle : k' + 1 - r ≤ s' - r + 1 := by omega
          rw [if_pos hle]
          by_cases hrl : r < k' + 1
          · have hk_sub : k' + 1 - r = (k' - r) + 1 := by omega
            have hcoef1 : ((k' + 1 - r) + r + 1 : ℕ) = k' + 2 := by omega
            have hcoef2 : (s' - r) - (k' - r) = s' - k' := by omega
            rw [if_pos hrl, hk_sub]
            dsimp only
            rw [← hk_sub, hcoef1, hcoef2, ← hs_sub]
            push_cast
            ring
          · have hr_eq : r = k' + 1 := by omega
            rw [if_neg hrl, hr_eq, Nat.sub_self]
            dsimp only
            rw [zero_add, add_zero]
            push_cast
            ring
        rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hT1 :
            ∑ r ∈ Finset.range (k' + 2),
              (k' + 2 : ℤ) * ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' - r) (k' + 1 - r) (r + 1) : ℤ)) =
            (k' + 2 : ℤ) * ((-1 : ℤ) ^ (k' + 1) * ((s' - a).choose (s' - (k' + 1)) : ℤ) * (S2 (s' + 1) (a + 1) : ℤ)) := by
          rw [← Finset.mul_sum, ih (k' + 1) a hk_le]
        have hT2 :
            ∑ r ∈ Finset.range (k' + 2),
              (if r < k' + 1 then
                ((s' - k' : ℕ) : ℤ) * ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' - r) (k' - r) (r + 1) : ℤ))
              else 0) =
            ((s' - k' : ℕ) : ℤ) * ((-1 : ℤ) ^ k' * ((s' - a).choose (s' - k') : ℤ) * (S2 (s' + 1) (a + 1) : ℤ)) := by
          rw [Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
          have hcongr : ∀ r ∈ Finset.range (k' + 1),
              (if r < k' + 1 then
                ((s' - k' : ℕ) : ℤ) * ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' - r) (k' - r) (r + 1) : ℤ))
              else 0) =
              ((s' - k' : ℕ) : ℤ) * ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' - r) (k' - r) (r + 1) : ℤ)) := by
            intro r hr
            rw [if_pos (Finset.mem_range.mp hr)]
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih k' a hk'_le]
        have hT3 :
            ∑ r ∈ Finset.range (k' + 2),
              (-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' + 1 - r) (k' + 1 - r) r : ℤ) =
            -(((a + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ k' * ((s' - a).choose (s' - k') : ℤ) * (S2 (s' + 1) (a + 1) : ℤ))) -
              (match a with
               | 0 => 0
               | a' + 1 => (-1 : ℤ) ^ k' * ((s' - a').choose (s' - k') : ℤ) * (S2 (s' + 1) (a' + 1) : ℤ)) := by
          rw [Finset.sum_range_succ']
          simp only [W, Nat.cast_zero, mul_zero, add_zero]
          have hshift : ∀ r ∈ Finset.range (k' + 1),
              (-1 : ℤ) ^ (r + 1) * (S2 (r + 2) (a + 1) : ℤ) *
                (W (s' + 1 - (r + 1)) (k' + 1 - (r + 1)) (r + 1) : ℤ) =
              -(((a + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ r * (S2 (r + 1) (a + 1) : ℤ) * (W (s' - r) (k' - r) (r + 1) : ℤ))) -
              ((-1 : ℤ) ^ r * (S2 (r + 1) a : ℤ) * (W (s' - r) (k' - r) (r + 1) : ℤ)) := by
            intro r _
            rw [Nat.add_sub_add_right, Nat.add_sub_add_right]
            have hS : (S2 (r + 2) (a + 1) : ℤ) =
                ((a + 1 : ℕ) : ℤ) * (S2 (r + 1) (a + 1) : ℤ) + (S2 (r + 1) a : ℤ) := by
              simp only [S2]; push_cast; ring
            rw [hS, pow_succ]
            ring
          rw [Finset.sum_congr rfl hshift, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum, ih k' a hk'_le]
          cases a with
          | zero =>
            simp [S2]
          | succ a' =>
            rw [ih k' a' hk'_le]
        rw [hT1, hT2, hT3]
        by_cases has : s' < a
        · have hS1 : S2 (s' + 1) (a + 1) = 0 := S2_eq_zero_of_lt (by omega)
          have hch1 : (s' + 1 - a).choose (s' + 1 - (k' + 1)) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          rw [hS1, hch1]
          cases a with
          | zero => omega
          | succ a' =>
            dsimp only
            have hch2 : (s' - a').choose (s' - k') = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            rw [hch2]
            simp
        · have ha_le : a ≤ s' := by omega
          set A := s' - a
          set B := s' - k'
          have hB_pos : 0 < B := by omega
          have hB_eq : s' - k' = B := rfl
          have hB1 : s' - (k' + 1) = B - 1 := by omega
          have hA1 : s' + 1 - a = A + 1 := by omega
          have hB2 : s' + 1 - (k' + 1) = B := by omega
          have habs := choose_absorb_int A B hB_pos
          have hpas := choose_pascal_int A B hB_pos
          have hS_step : (S2 (s' + 1 + 1) (a + 1) : ℤ) =
              ((a + 1 : ℕ) : ℤ) * (S2 (s' + 1) (a + 1) : ℤ) + (S2 (s' + 1) a : ℤ) := by
            simp only [S2]; push_cast; ring
          have hcoef : (k' : ℤ) + 2 = ((a + 1 : ℕ) : ℤ) + ((A : ℤ) - (B : ℤ) + 1) := by omega
          cases a with
          | zero =>
            dsimp only
            rw [hB_eq, hB1, hA1, hB2, hS_step, pow_succ (-1 : ℤ) k', hcoef]
            have hS0 : S2 (s' + 1) 0 = 0 := rfl
            rw [hS0, Nat.cast_zero, add_zero, sub_zero]
            linear_combination
              -((-1 : ℤ) ^ k' * (S2 (s' + 1) (0 + 1) : ℤ)) * habs -
              (((0 + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ k' * (S2 (s' + 1) (0 + 1) : ℤ)) * hpas
          | succ a' =>
            dsimp only
            have hA' : s' - a' = A + 1 := by omega
            rw [hB_eq, hB1, hA1, hB2, hA', hS_step, pow_succ (-1 : ℤ) k', hcoef]
            linear_combination
              -((-1 : ℤ) ^ k' * (S2 (s' + 1) (a' + 2) : ℤ)) * habs -
              (((a' + 2 : ℕ) : ℤ) * (-1 : ℤ) ^ k' * (S2 (s' + 1) (a' + 2) : ℤ)) * hpas

/-! Part 6: Binomial inversion and the universal operator identity -/

lemma alternating_sum_choose (M : ℕ) :
    ∑ t ∈ Finset.range (M + 1), (-1 : ℤ) ^ t * (M.choose t : ℤ) = if M = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℤ) (1 : ℤ) M
  simp only [neg_add_cancel, one_pow, mul_one] at h
  rw [← h]
  cases M with
  | zero => simp
  | succ M' =>
    rw [zero_pow (Nat.succ_ne_zero M')]
    simp

lemma choose_mul_choose {N i d : ℕ} (hdi : d ≤ i) :
    N.choose i * i.choose d = N.choose d * (N - d).choose (i - d) := by
  by_cases hiN : i ≤ N
  · have hpos : 0 < d.factorial * (i - d).factorial * (N - i).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 : N.choose i * i.factorial * (N - i).factorial = N.factorial :=
      Nat.choose_mul_factorial_mul_factorial hiN
    have h2 : i.choose d * d.factorial * (i - d).factorial = i.factorial :=
      Nat.choose_mul_factorial_mul_factorial hdi
    have h3 : N.choose d * d.factorial * (N - d).factorial = N.factorial :=
      Nat.choose_mul_factorial_mul_factorial (le_trans hdi hiN)
    have h4 : (N - d).choose (i - d) * (i - d).factorial * ((N - d) - (i - d)).factorial = (N - d).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [show (N - d) - (i - d) = N - i by omega] at h4
    calc
      N.choose i * i.choose d * (d.factorial * (i - d).factorial * (N - i).factorial)
        = N.choose i * (i.choose d * d.factorial * (i - d).factorial) * (N - i).factorial := by ring
      _ = N.choose i * i.factorial * (N - i).factorial := by rw [h2]
      _ = N.factorial := h1
      _ = N.choose d * d.factorial * (N - d).factorial := h3.symm
      _ = N.choose d * d.factorial * ((N - d).choose (i - d) * (i - d).factorial * (N - i).factorial) := by rw [h4]
      _ = N.choose d * (N - d).choose (i - d) * (d.factorial * (i - d).factorial * (N - i).factorial) := by ring
  · have hgt : N < i := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
    by_cases hdN : d ≤ N
    · have hgt2 : N - d < i - d := by omega
      rw [Nat.choose_eq_zero_of_lt hgt2, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

lemma binomial_inversion (s r a : ℕ) (has : a ≤ s) :
    ∑ i ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ i * ((s - a).choose i : ℤ) *
        (∑ d ∈ Finset.range (i + 1), ((s - d + 1 : ℕ) : ℤ) ^ r * (i.choose d : ℤ) * (-1 : ℤ) ^ d) =
    ((a + 1 : ℕ) : ℤ) ^ r := by
  set N := s - a
  have h1 : ∀ i ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ i * (N.choose i : ℤ) *
        (∑ d ∈ Finset.range (i + 1), ((s - d + 1 : ℕ) : ℤ) ^ r * (i.choose d : ℤ) * (-1 : ℤ) ^ d) =
      ∑ d ∈ Finset.range (s + 1),
        if d ≤ i then
          ((s - d + 1 : ℕ) : ℤ) ^ r * (-1 : ℤ) ^ d * ((-1 : ℤ) ^ i * (N.choose i : ℤ) * (i.choose d : ℤ))
        else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (s + 1)).filter (· ≤ i) = Finset.range (i + 1) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl ?_
    intro d _
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ d ∈ Finset.range (s + 1),
      (∑ i ∈ Finset.range (s + 1),
        if d ≤ i then
          ((s - d + 1 : ℕ) : ℤ) ^ r * (-1 : ℤ) ^ d * ((-1 : ℤ) ^ i * (N.choose i : ℤ) * (i.choose d : ℤ))
        else 0) =
      if d = N then ((s - d + 1 : ℕ) : ℤ) ^ r else 0 := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    by_cases hdN : d ≤ N
    · have hinner :
          ∑ i ∈ (Finset.range (s + 1)).filter (d ≤ ·),
            (-1 : ℤ) ^ i * (N.choose i : ℤ) * (i.choose d : ℤ) =
          (-1 : ℤ) ^ d * (N.choose d : ℤ) *
            ∑ t ∈ Finset.range (N - d + 1), (-1 : ℤ) ^ t * ((N - d).choose t : ℤ) := by
        rw [Finset.mul_sum]
        have hsub :
            ∑ i ∈ (Finset.range (s + 1)).filter (d ≤ ·),
              (-1 : ℤ) ^ i * (N.choose i : ℤ) * (i.choose d : ℤ) =
            ∑ i ∈ (Finset.range (N + 1)).filter (d ≤ ·),
              (-1 : ℤ) ^ i * (N.choose i : ℤ) * (i.choose d : ℤ) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            omega
          · intro i hi hnot
            simp only [Finset.mem_filter, Finset.mem_range] at hi hnot
            have hgt : N < i := by omega
            rw [Nat.choose_eq_zero_of_lt hgt]
            simp
        rw [hsub]
        refine Finset.sum_bij (fun i _ => i - d) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · intro i₁ hi₁ i₂ hi₂ hEq
          simp only [Finset.mem_filter] at hi₁ hi₂
          omega
        · intro t ht
          rw [Finset.mem_range] at ht
          refine ⟨t + d, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · intro i hi
          have hdi : d ≤ i := (Finset.mem_filter.mp hi).2
          have hcm : (N.choose i : ℤ) * (i.choose d : ℤ) =
              (N.choose d : ℤ) * ((N - d).choose (i - d) : ℤ) := by
            exact_mod_cast choose_mul_choose hdi
          have hpow : (-1 : ℤ) ^ i = (-1 : ℤ) ^ d * (-1 : ℤ) ^ (i - d) := by
            rw [← pow_add, Nat.add_sub_of_le hdi]
          calc
            (-1 : ℤ) ^ i * (N.choose i : ℤ) * (i.choose d : ℤ)
              = (-1 : ℤ) ^ i * ((N.choose i : ℤ) * (i.choose d : ℤ)) := by ring
            _ = (-1 : ℤ) ^ d * (-1 : ℤ) ^ (i - d) * ((N.choose d : ℤ) * ((N - d).choose (i - d) : ℤ)) := by
                rw [hpow, hcm]
            _ = (-1 : ℤ) ^ d * (N.choose d : ℤ) * ((-1 : ℤ) ^ (i - d) * ((N - d).choose (i - d) : ℤ)) := by ring
      rw [hinner, alternating_sum_choose]
      by_cases hEq : d = N
      · subst hEq
        have hsq : (-1 : ℤ) ^ N * (-1 : ℤ) ^ N = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        simp only [Nat.sub_self, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
        calc
          ((s - N + 1 : ℕ) : ℤ) ^ r * (-1 : ℤ) ^ N * (-1 : ℤ) ^ N
            = ((s - N + 1 : ℕ) : ℤ) ^ r * ((-1 : ℤ) ^ N * (-1 : ℤ) ^ N) := by ring
          _ = ((s - N + 1 : ℕ) : ℤ) ^ r := by rw [hsq, mul_one]
      · have hne : N - d ≠ 0 := by omega
        simp [hEq, hne]
    · have hzero : ∑ i ∈ (Finset.range (s + 1)).filter (d ≤ ·),
          (-1 : ℤ) ^ i * (N.choose i : ℤ) * (i.choose d : ℤ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hdi : d ≤ i := (Finset.mem_filter.mp hi).2
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      have hne : d ≠ N := by omega
      rw [hzero, mul_zero, if_neg hne]
  rw [Finset.sum_congr rfl h2]
  have hNmem : N ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq' _ _ (fun d => ((s - d + 1 : ℕ) : ℤ) ^ r), if_pos hNmem]
  have : s - N + 1 = a + 1 := by omega
  rw [this]

lemma universal_operator_identity (s r : ℕ) (h : ℤ → ℤ) :
    ∑ i ∈ Finset.range (s + 1),
      (∑ j ∈ Finset.range (s - i + 1),
        H j h 1 * (W (s - j) (s - i - j) (j + 1) : ℤ)) *
      (∑ d ∈ Finset.range (i + 1), ((s - d + 1 : ℕ) : ℤ) ^ r * (i.choose d : ℤ) * (-1 : ℤ) ^ d) =
    G s r h 1 := by
  have hinner : ∀ i ∈ Finset.range (s + 1),
      ∑ j ∈ Finset.range (s - i + 1), H j h 1 * (W (s - j) (s - i - j) (j + 1) : ℤ) =
      ∑ a ∈ Finset.range (s + 1),
        h (a + 1 : ℕ) * H s (delta (a + 1 : ℕ)) 1 * ((-1 : ℤ) ^ i * ((s - a).choose i : ℤ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hexp : ∀ j ∈ Finset.range (s - i + 1),
        H j h 1 * (W (s - j) (s - i - j) (j + 1) : ℤ) =
        ∑ a ∈ Finset.range (s + 1),
          h (a + 1 : ℕ) * H j (delta (a + 1 : ℕ)) 1 * (W (s - j) (s - i - j) (j + 1) : ℤ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [H_expand s j (by omega) h, Finset.sum_mul]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    have hfact : ∀ j ∈ Finset.range (s - i + 1),
        h (a + 1 : ℕ) * H j (delta (a + 1 : ℕ)) 1 * (W (s - j) (s - i - j) (j + 1) : ℤ) =
        (h (a + 1 : ℕ) * (-1 : ℤ) ^ a * (a.factorial : ℤ)) *
          ((-1 : ℤ) ^ j * (S2 (j + 1) (a + 1) : ℤ) * (W (s - j) (s - i - j) (j + 1) : ℤ)) := by
      intro j _
      rw [H_delta]
      ring
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, sum_S2_W s (s - i) a (by omega)]
    rw [H_delta, show s - (s - i) = i by omega]
    have hsign : (-1 : ℤ) ^ (s - i) = (-1 : ℤ) ^ s * (-1 : ℤ) ^ i := by
      have hsq : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hadd : (-1 : ℤ) ^ s = (-1 : ℤ) ^ (s - i) * (-1 : ℤ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc
        (-1 : ℤ) ^ (s - i) = (-1 : ℤ) ^ (s - i) * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) := by rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (s - i) * (-1 : ℤ) ^ i) * (-1 : ℤ) ^ i := by ring
        _ = (-1 : ℤ) ^ s * (-1 : ℤ) ^ i := by rw [hadd]
    rw [hsign]
    ring
  have hswap : ∀ i ∈ Finset.range (s + 1),
      (∑ j ∈ Finset.range (s - i + 1),
        H j h 1 * (W (s - j) (s - i - j) (j + 1) : ℤ)) *
      (∑ d ∈ Finset.range (i + 1), ((s - d + 1 : ℕ) : ℤ) ^ r * (i.choose d : ℤ) * (-1 : ℤ) ^ d) =
      ∑ a ∈ Finset.range (s + 1),
        (h (a + 1 : ℕ) * H s (delta (a + 1 : ℕ)) 1) *
          ((-1 : ℤ) ^ i * ((s - a).choose i : ℤ) *
            (∑ d ∈ Finset.range (i + 1), ((s - d + 1 : ℕ) : ℤ) ^ r * (i.choose d : ℤ) * (-1 : ℤ) ^ d)) := by
    intro i hi
    rw [hinner i hi, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a _
    ring
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm, G_expand]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [Finset.mem_range] at ha
  rw [← Finset.mul_sum, binomial_inversion s r a (by omega)]
  ring

/-! Part 7: Binary decomposition (`leadOnes`, `remBits`, `firstZeroRun`) and main theorem -/

lemma not_mersenne_iff {n : ℕ} :
    (∀ k : ℕ, n ≠ 2 ^ k - 1) ↔ n ≠ 2 ^ n.size - 1 := by
  constructor
  · intro h; exact h n.size
  · intro h k hk
    subst hk
    have hsize : (2 ^ k - 1).size = k := by
      cases k with
      | zero => simp
      | succ k' =>
        have hlt : 2 ^ (k' + 1) - 1 < 2 ^ (k' + 1) := by
          have : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_two_pow
          omega
        have hge : 2 ^ k' ≤ 2 ^ (k' + 1) - 1 := by
          have h1 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ']
          have h2 : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          omega
        have h1 : (2 ^ (k' + 1) - 1).size ≤ k' + 1 := Nat.size_le.mpr hlt
        have h2 : ¬ (2 ^ (k' + 1) - 1).size ≤ k' := by
          intro hle
          have := Nat.size_le.mp hle
          omega
        omega
    rw [hsize] at h
    exact h rfl

lemma decomp_not_mersenne {n : ℕ} (hn : n ≠ 2 ^ n.size - 1) :
    0 < leadOnes n ∧
    0 < firstZeroRun n ∧
    remBits n + (2 ^ leadOnes n - 1) * 2 ^ ((remBits n).size + firstZeroRun n) = n ∧
    ∀ j ≤ leadOnes n, remBits n + (2 ^ j - 1) * 2 ^ (remBits n).size < n := by
  have hn_lt : n < 2 ^ n.size := Nat.lt_size_self n
  have hpos_n : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn
    · exact h
  have hsize_pos : 0 < n.size := Nat.size_pos.mpr hpos_n
  have hge_half : 2 ^ (n.size - 1) ≤ n := by
    by_contra hlt
    push Not at hlt
    have := Nat.size_le.mpr hlt
    omega
  set A := 2 ^ n.size - 1 - n with hA_def
  have hA_pos : 0 < A := by omega
  have hA_lt_half : A < 2 ^ (n.size - 1) := by
    have h2 : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsize_pos, pow_succ']
    omega
  have hA_size_pos : 0 < A.size := Nat.size_pos.mpr hA_pos
  have hA_size_le : A.size ≤ n.size - 1 := Nat.size_le.mpr hA_lt_half
  have hA_lt : A < 2 ^ A.size := Nat.lt_size_self A
  have hA_ge : 2 ^ (A.size - 1) ≤ A := by
    by_contra hlt
    push Not at hlt
    have := Nat.size_le.mpr hlt
    omega
  have hs_def : leadOnes n = n.size - A.size := rfl
  have hs_pos : 0 < leadOnes n := by omega
  have hrem_exp : n.size - leadOnes n = A.size := by omega
  have hpow_mul : (2 ^ leadOnes n - 1) * 2 ^ A.size = 2 ^ n.size - 2 ^ A.size := by
    have h1 : 1 ≤ 2 ^ leadOnes n := Nat.one_le_two_pow
    have h2 : 2 ^ leadOnes n * 2 ^ A.size = 2 ^ n.size := by
      rw [← pow_add, show leadOnes n + A.size = n.size by omega]
    calc
      (2 ^ leadOnes n - 1) * 2 ^ A.size = 2 ^ leadOnes n * 2 ^ A.size - 1 * 2 ^ A.size :=
        Nat.sub_mul _ _ _
      _ = 2 ^ n.size - 2 ^ A.size := by rw [h2, one_mul]
  have hrem_eq : remBits n = 2 ^ A.size - 1 - A := by
    unfold remBits
    rw [hrem_exp, hpow_mul]
    have : 2 ^ A.size ≤ 2 ^ n.size := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht_lt : remBits n < 2 ^ (A.size - 1) := by
    have h2 : 2 ^ A.size = 2 * 2 ^ (A.size - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hA_size_pos, pow_succ']
    omega
  have ht_size_lt : (remBits n).size < A.size := by
    have := Nat.size_le.mpr ht_lt
    omega
  have hr_def : firstZeroRun n = A.size - (remBits n).size := by
    unfold firstZeroRun
    omega
  have hr_pos : 0 < firstZeroRun n := by omega
  have hexp_eq : (remBits n).size + firstZeroRun n = A.size := by omega
  have hdecomp : remBits n + (2 ^ leadOnes n - 1) * 2 ^ A.size = n := by
    have : 2 ^ A.size ≤ 2 ^ n.size := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hs_pos, hr_pos, by rwa [hexp_eq], ?_⟩
  intro j hj
  have hpow_t_lt : 2 ^ (remBits n).size < 2 ^ A.size :=
    Nat.pow_lt_pow_right (by norm_num) ht_size_lt
  have hpow_j_le : 2 ^ j - 1 ≤ 2 ^ leadOnes n - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hj) 1
  have h1_le_s : 1 ≤ 2 ^ leadOnes n - 1 := by
    have : 2 ≤ 2 ^ leadOnes n := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ leadOnes n := Nat.pow_le_pow_right (by norm_num) hs_pos
    omega
  have hmul_lt : (2 ^ j - 1) * 2 ^ (remBits n).size < (2 ^ leadOnes n - 1) * 2 ^ A.size :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hpow_j_le) (Nat.mul_lt_mul_of_pos_left hpow_t_lt h1_le_s)
  omega

lemma shifted_satisfies_recStep {m q n : ℕ} (hq : q < 2 ^ m) (hn : ∀ k : ℕ, n ≠ 2 ^ k - 1) :
    (a (2 ^ m * n + q) : ℚ) = recStep (fun u => (a (2 ^ m * u + q) : ℚ)) n := by
  have hn' : n ≠ 2 ^ n.size - 1 := not_mersenne_iff.mp hn
  obtain ⟨hs_pos, hr_pos, hdecomp, _⟩ := decomp_not_mersenne hn'
  set s := leadOnes n
  set t := remBits n
  set r := firstZeroRun n
  set w := m + t.size
  set v := 2 ^ m * t + q
  have hv_lt : v < 2 ^ w := by
    have ht_lt : t < 2 ^ t.size := Nat.lt_size_self t
    have h1 : 2 ^ m * t + 2 ^ m ≤ 2 ^ m * 2 ^ t.size := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left _ ht_lt
    rw [← pow_add] at h1
    change 2 ^ m * t + q < 2 ^ (m + t.size)
    omega
  set h : ℤ → ℤ := fun z => Phi (w + 1) (bitSet w v) z
  have h_eval_lhs : (a (2 ^ m * n + q) : ℤ) = G s r h 1 := by
    have harg : 2 ^ m * n + q = v + (2 ^ s - 1) * 2 ^ (w + r) := by
      calc
        2 ^ m * n + q = 2 ^ m * (t + (2 ^ s - 1) * 2 ^ (t.size + r)) + q := by rw [hdecomp]
        _ = (2 ^ m * t + q) + (2 ^ s - 1) * (2 ^ m * 2 ^ (t.size + r)) := by ring
        _ = v + (2 ^ s - 1) * 2 ^ (w + r) := by rw [← pow_add, show m + (t.size + r) = w + r by omega]
    rw [harg]
    exact a_prepend_ones_zeros hv_lt s r hs_pos
  have h_eval_j : ∀ j : ℕ, (a (2 ^ m * (t + (2 ^ j - 1) * 2 ^ t.size) + q) : ℤ) = H j h 1 := by
    intro j
    cases j with
    | zero =>
      simp only [pow_zero, Nat.sub_self, zero_mul, add_zero, H]
      have hv_size : v.size ≤ w := Nat.size_le.mpr hv_lt
      exact (Phi_bitSet_eq_a hv_size).symm
    | succ j' =>
      have harg : 2 ^ m * (t + (2 ^ (j' + 1) - 1) * 2 ^ t.size) + q =
          v + (2 ^ (j' + 1) - 1) * 2 ^ (w + 0) := by
        calc
          2 ^ m * (t + (2 ^ (j' + 1) - 1) * 2 ^ t.size) + q
            = (2 ^ m * t + q) + (2 ^ (j' + 1) - 1) * (2 ^ m * 2 ^ t.size) := by ring
          _ = v + (2 ^ (j' + 1) - 1) * 2 ^ (w + 0) := by rw [← pow_add, add_zero]
      rw [harg, a_prepend_ones_zeros hv_lt (j' + 1) 0 (Nat.succ_pos j')]
      simp only [G, pow_zero, one_mul]
      rfl
  unfold recStep
  simp only [show leadOnes n = s from rfl, show remBits n = t from rfl, show firstZeroRun n = r from rfl]
  have hterm : ∀ i ∈ Finset.range (s + 1),
      (∑ j ∈ Finset.range (s - i + 1),
        (a (2 ^ m * (t + (2 ^ j - 1) * 2 ^ t.size) + q) : ℚ) * (L s (s - i) j : ℚ)) / (i.factorial : ℚ) *
      (∑ d ∈ Finset.range (i + 1), ((s - d + 1 : ℕ) : ℚ) ^ r * (i.choose d : ℚ) * (-1 : ℚ) ^ d) =
      (((∑ j ∈ Finset.range (s - i + 1),
          H j h 1 * (W (s - j) (s - i - j) (j + 1) : ℤ)) *
        (∑ d ∈ Finset.range (i + 1), ((s - d + 1 : ℕ) : ℤ) ^ r * (i.choose d : ℤ) * (-1 : ℤ) ^ d) : ℤ) : ℚ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hfac_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hsub : s - (s - i) = i := by omega
    have hnum :
        ∑ j ∈ Finset.range (s - i + 1),
          (a (2 ^ m * (t + (2 ^ j - 1) * 2 ^ t.size) + q) : ℚ) * (L s (s - i) j : ℚ) =
        (i.factorial : ℚ) *
          ((∑ j ∈ Finset.range (s - i + 1),
            H j h 1 * (W (s - j) (s - i - j) (j + 1) : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj : (a (2 ^ m * (t + (2 ^ j - 1) * 2 ^ t.size) + q) : ℚ) = (H j h 1 : ℚ) := by
        exact_mod_cast h_eval_j j
      rw [hj, L, hsub]
      push_cast
      ring
    rw [hnum, mul_div_cancel_left₀ _ hfac_ne]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, ← Int.cast_sum, universal_operator_identity s r h]
  exact_mod_cast h_eval_lhs

lemma unique_of_recStep {m q : ℕ} (hq : q < 2 ^ m) (b : ℕ → ℚ)
    (hbase : ∀ k : ℕ, b (2 ^ k - 1) = (a (2 ^ m * (2 ^ k - 1) + q) : ℚ))
    (hrec : ∀ n : ℕ, (∀ k : ℕ, n ≠ 2 ^ k - 1) → b n = recStep b n) :
    ∀ n : ℕ, b n = (a (2 ^ m * n + q) : ℚ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmer : ∃ k : ℕ, n = 2 ^ k - 1
    · rcases hmer with ⟨k, rfl⟩
      exact hbase k
    · have hnot : ∀ k : ℕ, n ≠ 2 ^ k - 1 := by
        intro k hk; exact hmer ⟨k, hk⟩
      have hn' : n ≠ 2 ^ n.size - 1 := not_mersenne_iff.mp hnot
      obtain ⟨_, _, _, hlt⟩ := decomp_not_mersenne hn'
      rw [hrec n hnot, shifted_satisfies_recStep hq hnot]
      unfold recStep
      refine Finset.sum_congr rfl ?_
      intro i hi
      congr 2
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hi hj
      rw [ih _ (hlt j (by omega))]

end OMA.P_mo_471139_c3

theorem OMA.solution : type_of% @OMA.S_mo_471139_c3.main := by
  refine ⟨OMA.P_mo_471139_c3.a_mersenne, ?_⟩
  intro m q hq
  exact ⟨fun _ hn => OMA.P_mo_471139_c3.shifted_satisfies_recStep hq hn,
    fun b hbase hrec => OMA.P_mo_471139_c3.unique_of_recStep hq b hbase hrec⟩
