import OMAStatements.S_mo_194963_c3

/-!
Proof of `OMA.S_mo_194963_c3.main`:
1. At order `n = 8`:
   - Every `8 x 8` Latin square `L` satisfies `sig L 2 <= 392`, because for each of the `28`
     unordered pairs `{a, b}` of distinct symbols, the derangement `pi = (colOf b)^(-1) * (colOf a)`
     has at most `4` orbits, yielding at most `2^4 - 2 = 14` rank-2 cuts with symbol set `{a, b}`.
   - The elementary abelian group `Z_2^3` achieves `sig L_Z23 2 = 392`, hence maximizes `c_2`.
   - Any `8 x 8` Latin square `L` with `sig L 2 = 392` forces every orbit of every `pi` to have
     size `2`, giving the quadrangle property; normalizing row and column `0` yields an elementary
     abelian 2-group of order `8`, hence `L` is isotopic to `L_Z23` and `sig L 3 = sig L_Z23 3`.
   - By translation/automorphism symmetry and a verified branch-and-bound counter,
     `sig L_Z23 3 = 2016` while `sig L_Z4Z2 3 = 1632 < 2016`. Thus no `8 x 8` Latin square
     simultaneously maximizes `c_2` and minimizes `c_3`, while both extrema exist.
2. At order `n = 9`:
   - Since `sum_{g in Z/9} g = 0`, any rank-8 cut in `Z/9` would force its repeated symbol to
     equal its omitted symbol, contradiction. Hence `sig L_Z9 8 = 0`, so `L_Z9` minimizes `c_8`.
   - By translation symmetry and a verified backtracking counter for canonical transversals,
     `sig L_Z9 9 = 9 * 225 = 2025 < 2241 = 9 * 249 = sig L_Z33 9`, so `L_Z9` does not
     maximize `c_9`.
-/

namespace OMA.P_mo_194963_c3

open OMA.S_mo_194963_c3

/-! Section 1: Basic Latin square and signature lemmas -/

noncomputable def rowEquiv {n : ℕ} (L : LatinSquare n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.entry i) (L.row_bijective i)

noncomputable def colEquiv {n : ℕ} (L : LatinSquare n) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => L.entry i j) (L.col_bijective j)

lemma rowEquiv_apply {n : ℕ} (L : LatinSquare n) (i j : Fin n) :
    rowEquiv L i j = L.entry i j := rfl

lemma colEquiv_apply {n : ℕ} (L : LatinSquare n) (i j : Fin n) :
    colEquiv L j i = L.entry i j := rfl

lemma entry_rowEquiv_symm {n : ℕ} (L : LatinSquare n) (i a : Fin n) :
    L.entry i ((rowEquiv L i).symm a) = a :=
  (rowEquiv L i).apply_symm_apply a

lemma entry_colEquiv_symm {n : ℕ} (L : LatinSquare n) (j a : Fin n) :
    L.entry ((colEquiv L j).symm a) j = a :=
  (colEquiv L j).apply_symm_apply a

noncomputable def colOf {n : ℕ} (L : LatinSquare n) (a : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => (rowEquiv L i).symm a) <| by
    refine Finite.injective_iff_bijective.mp ?_
    intro i₁ i₂ h
    dsimp only at h
    have h1 : L.entry i₁ ((rowEquiv L i₁).symm a) = L.entry i₂ ((rowEquiv L i₁).symm a) := by
      rw [entry_rowEquiv_symm, h, entry_rowEquiv_symm]
    exact (L.col_bijective _).1 h1

lemma entry_colOf {n : ℕ} (L : LatinSquare n) (a i : Fin n) :
    L.entry i (colOf L a i) = a :=
  entry_rowEquiv_symm L i a

lemma colOf_eq_iff {n : ℕ} (L : LatinSquare n) (a i j : Fin n) :
    colOf L a i = j ↔ L.entry i j = a := by
  constructor
  · intro h; rw [← h, entry_colOf]
  · intro h
    apply (L.row_bijective i).1
    rw [entry_colOf, h]

lemma colOf_ne_of_ne {n : ℕ} (L : LatinSquare n) {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    colOf L a i ≠ colOf L b i := by
  intro h
  have := congrArg (L.entry i) h
  rw [entry_colOf, entry_colOf] at this
  exact hab this

lemma sig_isotopic {n : ℕ} (L M : LatinSquare n) (r c s : Equiv.Perm (Fin n))
    (h : ∀ i j, s (L.entry i j) = M.entry (r i) (c j)) (k : ℕ) :
    sig L k = sig M k := by
  unfold sig
  refine Finset.card_bij (fun σ _ => c * σ * r.symm) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have himg : (Finset.univ.image fun i => M.entry i ((c * σ * r.symm) i)) =
        (Finset.univ.image fun i => L.entry i (σ i)).image s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨L.entry (r.symm i) (σ (r.symm i)), ⟨r.symm i, rfl⟩, ?_⟩
        rw [h, r.apply_symm_apply]
      · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
        refine ⟨r j, ?_⟩
        rw [r.symm_apply_apply, h]
    rw [himg, Finset.card_image_of_injective _ s.injective, hσ]
  · intro σ₁ _ σ₂ _ hEq
    have h1 := congrArg (fun τ => c.symm * τ * r) hEq
    simpa [mul_assoc] using h1
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨c.symm * τ * r, ?_, by apply Equiv.ext; intro x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have himg : (Finset.univ.image fun i => M.entry i (τ i)) =
        (Finset.univ.image fun i => L.entry i ((c.symm * τ * r) i)).image s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨L.entry (r.symm i) (c.symm (τ i)), ⟨r.symm i, ?_⟩, ?_⟩
        · rw [r.apply_symm_apply]
        · rw [h, r.apply_symm_apply, c.apply_symm_apply]
      · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
        refine ⟨r j, ?_⟩
        rw [h, c.apply_symm_apply]
    rw [himg, Finset.card_image_of_injective _ s.injective] at hτ
    exact hτ

lemma exists_minimizesSig {n : ℕ} (k : ℕ) (hL : Nonempty (LatinSquare n)) :
    ∃ L : LatinSquare n, MinimizesSig n k L := by
  classical
  obtain ⟨L₀⟩ := hL
  have hex : ∃ m, ∃ L : LatinSquare n, sig L k = m := ⟨sig L₀ k, L₀, rfl⟩
  obtain ⟨L, hL⟩ := Nat.find_spec hex
  exact ⟨L, fun M => by rw [hL]; exact Nat.find_min' hex ⟨M, rfl⟩⟩

/-! Section 2: Orbits of derangements, upper bound on `c_2`, and `n = 8` rigidity -/

def sameOrb {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  ∃ k : ℕ, (π ^ k) i = j

lemma sameOrb_refl {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : sameOrb π i i :=
  ⟨0, rfl⟩

lemma sameOrb_step {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : sameOrb π i (π i) :=
  ⟨1, by simp⟩

lemma sameOrb_trans {n : ℕ} {π : Equiv.Perm (Fin n)} {i j k : Fin n}
    (h1 : sameOrb π i j) (h2 : sameOrb π j k) : sameOrb π i k := by
  rcases h1 with ⟨m₁, rfl⟩
  rcases h2 with ⟨m₂, rfl⟩
  refine ⟨m₂ + m₁, ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply]

lemma sameOrb_symm {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : sameOrb π i j) : sameOrb π j i := by
  rcases h with ⟨k, rfl⟩
  have hm : 0 < orderOf π := orderOf_pos π
  have hpow : π ^ orderOf π = 1 := pow_orderOf_eq_one π
  let m := orderOf π
  let r := k % m
  have hr : r < m := Nat.mod_lt k hm
  refine ⟨m - r, ?_⟩
  have hkr : (π ^ k) i = (π ^ r) i := by
    have hdiv : k = m * (k / m) + r := (Nat.div_add_mod k m).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]
  rw [hkr, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hr), hpow]
  rfl

noncomputable def orb {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => sameOrb π i j)

lemma mem_orb {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ orb π i ↔ sameOrb π i j := by
  classical
  simp [orb]

lemma orb_eq_of_sameOrb {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : sameOrb π i j) : orb π i = orb π j := by
  ext x
  rw [mem_orb, mem_orb]
  exact ⟨fun hx => sameOrb_trans (sameOrb_symm h) hx, fun hx => sameOrb_trans h hx⟩

lemma orb_disjoint_of_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : orb π i ≠ orb π j) : Disjoint (orb π i) (orb π j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_orb] at hxi hxj
  exact h (orb_eq_of_sameOrb (sameOrb_trans hxi (sameOrb_symm hxj)))

lemma card_orb_ge_two {n : ℕ} {π : Equiv.Perm (Fin n)} (hder : ∀ i, π i ≠ i) (i : Fin n) :
    2 ≤ (orb π i).card := by
  have hsub : ({i, π i} : Finset (Fin n)) ⊆ orb π i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_orb]
    rcases hx with hx | hx
    · rw [hx]; exact sameOrb_refl π i
    · rw [hx]; exact sameOrb_step π i
  have h2 : ({i, π i} : Finset (Fin n)).card = 2 := Finset.card_pair (hder i).symm
  exact h2 ▸ Finset.card_le_card hsub

lemma sum_card_orbs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ O ∈ (Finset.univ.image (orb π)), O.card = n := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.image (orb π)) : Set (Finset (Fin n))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hO₁ hO₂
    rcases hO₁ with ⟨i₁, rfl⟩
    rcases hO₂ with ⟨i₂, rfl⟩
    exact orb_disjoint_of_ne hne
  have hunion : (Finset.univ.image (orb π)).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨orb π x, ⟨x, rfl⟩, (mem_orb π x x).mpr (sameOrb_refl π x)⟩
  have hcb := Finset.card_biUnion hdisj
  simp only [id_eq, hunion, Finset.card_univ, Fintype.card_fin] at hcb
  exact hcb.symm

lemma card_orbs_le {n : ℕ} {π : Equiv.Perm (Fin n)} (hder : ∀ i, π i ≠ i) :
    (Finset.univ.image (orb π)).card ≤ n / 2 := by
  have hsum := sum_card_orbs π
  have hge : 2 * (Finset.univ.image (orb π)).card ≤
      ∑ O ∈ (Finset.univ.image (orb π)), O.card := by
    calc 2 * (Finset.univ.image (orb π)).card
        = ∑ _O ∈ (Finset.univ.image (orb π)), 2 := by simp [mul_comm]
      _ ≤ ∑ O ∈ (Finset.univ.image (orb π)), O.card := by
          refine Finset.sum_le_sum ?_
          intro O hO
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hO
          rcases hO with ⟨i, rfl⟩
          exact card_orb_ge_two hder i
  omega

lemma pi_invol_of_card_orbs_four {π : Equiv.Perm (Fin 8)} (hder : ∀ i, π i ≠ i)
    (hcard : (Finset.univ.image (orb π)).card = 4) : ∀ i, π (π i) = i := by
  set Orbs := Finset.univ.image (orb π)
  have hsum : ∑ O ∈ Orbs, O.card = 8 := sum_card_orbs π
  have hge : ∀ O ∈ Orbs, 2 ≤ O.card := by
    intro O hO
    simp only [Orbs, Finset.mem_image, Finset.mem_univ, true_and] at hO
    rcases hO with ⟨i, rfl⟩
    exact card_orb_ge_two hder i
  have heq2 : ∀ O ∈ Orbs, O.card = 2 := by
    have hsum2 : ∑ O ∈ Orbs, 2 = ∑ O ∈ Orbs, O.card := by
      rw [Finset.sum_const, smul_eq_mul, hcard, hsum]
    exact fun O hO => ((Finset.sum_eq_sum_iff_of_le hge).mp hsum2 O hO).symm
  intro i
  have hOi : (orb π i).card = 2 := heq2 (orb π i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hsub : ({i, π i} : Finset (Fin 8)) ⊆ orb π i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_orb]
    rcases hx with hx | hx
    · rw [hx]; exact sameOrb_refl π i
    · rw [hx]; exact sameOrb_step π i
  have heq : ({i, π i} : Finset (Fin 8)) = orb π i := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hOi, Finset.card_pair (hder i).symm]
  have hmem : π (π i) ∈ ({i, π i} : Finset (Fin 8)) := by
    rw [heq, mem_orb]
    exact ⟨2, by simp [pow_two]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact h
  · exact absurd (π.injective h) (hder i)

lemma card_rank2_pair_le {n : ℕ} (hn : 0 < n) (L : LatinSquare n) {a b : Fin n} (hab : a ≠ b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      (Finset.univ.image fun i => L.entry i (σ i)) = {a, b}).card ≤
    2 ^ (Finset.univ.image (orb ((colOf L b).symm * colOf L a))).card - 2 := by
  classical
  set α := colOf L a
  set β := colOf L b
  set π := β.symm * α
  have hβα : ∀ i, β (π i) = α i := fun i => by
    simp [π, Equiv.Perm.mul_apply]
  have hder : ∀ i, π i ≠ i := by
    intro i hi
    have := congrArg β hi
    rw [hβα] at this
    exact colOf_ne_of_ne L hab i this
  set S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    (Finset.univ.image fun i => L.entry i (σ i)) = {a, b}
  set Orbs := Finset.univ.image (orb π)
  have hαβ : ∀ σ ∈ S, ∀ i, σ i = α i ∨ σ i = β i := by
    intro σ hσ i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmem : L.entry i (σ i) ∈ ({a, b} : Finset (Fin n)) := by
      rw [← hσ]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · left; exact ((colOf_eq_iff L a i (σ i)).mpr h).symm
    · right; exact ((colOf_eq_iff L b i (σ i)).mpr h).symm
  have hconst_step : ∀ σ ∈ S, ∀ i, σ i = α i ↔ σ (π i) = α (π i) := by
    intro σ hσ i
    constructor
    · intro hi
      rcases hαβ σ hσ (π i) with h | h
      · exact h
      · rw [hβα] at h
        exact absurd (σ.injective (h.trans hi.symm)) (hder i)
    · intro hpi
      let j := σ.symm (α i)
      have hj : σ j = α i := σ.apply_symm_apply (α i)
      rcases hαβ σ hσ j with h | h
      · have hji : j = i := α.injective (h.symm.trans hj)
        calc σ i = σ j := by rw [hji]
          _ = α i := hj
      · have hji : j = π i := β.injective (by rw [← h, hj, hβα])
        have hbad : σ (π i) = β (π i) :=
          calc σ (π i) = σ j := by rw [hji]
            _ = α i := hj
            _ = β (π i) := (hβα i).symm
        rw [hpi] at hbad
        exact absurd hbad (colOf_ne_of_ne L hab (π i))
  have hconst_orb : ∀ σ ∈ S, ∀ i j, sameOrb π i j → (σ i = α i ↔ σ j = α j) := by
    intro σ hσ i j ⟨k, hk⟩
    subst hk
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hconst_step σ hσ ((π ^ m) i))
  let f : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) :=
    fun σ => Orbs.filter (fun O => ∀ i ∈ O, σ i = α i)
  have hf_mem : ∀ σ ∈ S, f σ ∈ (Orbs.powerset.erase ∅).erase Orbs := by
    intro σ hσ
    have hσ' : (Finset.univ.image fun i => L.entry i (σ i)) = {a, b} :=
      (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset]
    refine ⟨?_, ?_, Finset.filter_subset _ _⟩
    · intro hEq
      have hb : b ∈ Finset.univ.image (fun i => L.entry i (σ i)) := by
        rw [hσ']; simp
      rcases Finset.mem_image.mp hb with ⟨i, _, hi⟩
      have hσi : σ i = β i := ((colOf_eq_iff L b i (σ i)).mpr hi).symm
      have hOi : orb π i ∈ Orbs := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [← hEq] at hOi
      have hαi := (Finset.mem_filter.mp hOi).2 i ((mem_orb π i i).mpr (sameOrb_refl π i))
      exact colOf_ne_of_ne L hab i (hαi.symm.trans hσi)
    · intro hEq
      have ha : a ∈ Finset.univ.image (fun i => L.entry i (σ i)) := by
        rw [hσ']; simp
      rcases Finset.mem_image.mp ha with ⟨i, _, hi⟩
      have hσi : σ i = α i := ((colOf_eq_iff L a i (σ i)).mpr hi).symm
      have hOi : orb π i ∈ f σ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
        intro j hj
        rw [mem_orb] at hj
        exact (hconst_orb σ hσ i j hj).mp hσi
      rw [hEq] at hOi
      exact Finset.notMem_empty _ hOi
  have hf_inj : Set.InjOn f S := by
    intro σ₁ hσ₁ σ₂ hσ₂ hEq
    ext i
    have hiff : σ₁ i = α i ↔ σ₂ i = α i := by
      have h1 : σ₁ i = α i ↔ orb π i ∈ f σ₁ := by
        rw [Finset.mem_filter]
        constructor
        · intro hi
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
          intro j hj; exact (hconst_orb σ₁ hσ₁ i j ((mem_orb π i j).mp hj)).mp hi
        · intro h; exact h.2 i ((mem_orb π i i).mpr (sameOrb_refl π i))
      have h2 : σ₂ i = α i ↔ orb π i ∈ f σ₂ := by
        rw [Finset.mem_filter]
        constructor
        · intro hi
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
          intro j hj; exact (hconst_orb σ₂ hσ₂ i j ((mem_orb π i j).mp hj)).mp hi
        · intro h; exact h.2 i ((mem_orb π i i).mpr (sameOrb_refl π i))
      rw [h1, hEq, ← h2]
    rcases hαβ σ₁ hσ₁ i with h1 | h1
    · rw [h1, hiff.mp h1]
    · have h1' : σ₁ i ≠ α i := by rw [h1]; exact (colOf_ne_of_ne L hab i).symm
      have h2' : σ₂ i ≠ α i := fun h => h1' (hiff.mpr h)
      rcases hαβ σ₂ hσ₂ i with h2 | h2
      · exact absurd h2 h2'
      · rw [h1, h2]
  have hle : S.card ≤ ((Orbs.powerset.erase ∅).erase Orbs).card :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hne : Orbs.Nonempty := ⟨orb π ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hne_empty : Orbs ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  have hcard_target : ((Orbs.powerset.erase ∅).erase Orbs).card = 2 ^ Orbs.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_empty, Finset.mem_powerset_self Orbs⟩),
      Finset.card_erase_of_mem (Finset.empty_mem_powerset Orbs), Finset.card_powerset]
    omega
  omega

lemma sig_two_eq_sum_pairs {n : ℕ} (L : LatinSquare n) :
    sig L 2 = ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (Finset.univ.image fun i => L.entry i (σ i)) = P).card := by
  unfold sig
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) => Finset.univ.image fun i => L.entry i (σ i))
    (t := Finset.powersetCard 2 (Finset.univ : Finset (Fin n)))]
  · refine Finset.sum_congr rfl ?_
    intro P hP
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact (Finset.mem_powersetCard.mp hP).2
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσ⟩

lemma sig_two_le_392 (L : LatinSquare 8) : sig L 2 ≤ 392 := by
  rw [sig_two_eq_sum_pairs]
  calc ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
          (Finset.univ.image fun i => L.entry i (σ i)) = P).card
      ≤ ∑ _P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)), 14 := by
        refine Finset.sum_le_sum ?_
        intro P hP
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
        have h1 := card_rank2_pair_le (by omega) L hab
        have hder : ∀ i, ((colOf L b).symm * colOf L a) i ≠ i := by
          intro i hi
          have := congrArg (colOf L b) hi
          simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at this
          exact colOf_ne_of_ne L hab i this
        have h2 := card_orbs_le hder
        have h3 : 2 ^ (Finset.univ.image (orb ((colOf L b).symm * colOf L a))).card ≤ 2 ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
    _ = 392 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
        decide

lemma quadrangle_of_sig_two_eq_392 (L : LatinSquare 8) (h392 : sig L 2 = 392) :
    ∀ i₁ i₂ j₁ j₂ : Fin 8, L.entry i₁ j₁ = L.entry i₂ j₂ → L.entry i₁ j₂ = L.entry i₂ j₁ := by
  have hall14 : ∀ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
        (Finset.univ.image fun i => L.entry i (σ i)) = P).card = 14 := by
    have hle : ∀ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
          (Finset.univ.image fun i => L.entry i (σ i)) = P).card ≤ 14 := by
      intro P hP
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
      have h1 := card_rank2_pair_le (by omega) L hab
      have hder : ∀ i, ((colOf L b).symm * colOf L a) i ≠ i := by
        intro i hi
        have := congrArg (colOf L b) hi
        simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at this
        exact colOf_ne_of_ne L hab i this
      have h2 := card_orbs_le hder
      have h3 : 2 ^ (Finset.univ.image (orb ((colOf L b).symm * colOf L a))).card ≤ 2 ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsum : ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
          (Finset.univ.image fun i => L.entry i (σ i)) = P).card =
        ∑ _P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)), 14 := by
      rw [← sig_two_eq_sum_pairs, h392, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      decide
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  intro i₁ i₂ j₁ j₂ hEq
  by_cases hj : j₁ = j₂
  · subst hj
    have hi : i₁ = i₂ := (L.col_bijective j₁).1 hEq
    subst hi; rfl
  · set a := L.entry i₁ j₁
    set b := L.entry i₁ j₂
    have hab : a ≠ b := fun h => hj ((L.row_bijective i₁).1 h)
    have hP : ({a, b} : Finset (Fin 8)) ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
    have h14 := hall14 {a, b} hP
    have hle := card_rank2_pair_le (by omega) L hab
    set α := colOf L a
    set β := colOf L b
    set π := β.symm * α
    have hder : ∀ i, π i ≠ i := by
      intro i hi
      have := congrArg β hi
      simp only [π, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at this
      exact colOf_ne_of_ne L hab i this
    have hcard_le : (Finset.univ.image (orb π)).card ≤ 4 := card_orbs_le hder
    have hcard_eq : (Finset.univ.image (orb π)).card = 4 := by
      by_contra hne
      have hlt : (Finset.univ.image (orb π)).card ≤ 3 := by omega
      have hpow : 2 ^ (Finset.univ.image (orb π)).card ≤ 2 ^ 3 :=
        Nat.pow_le_pow_right (by omega) hlt
      omega
    have hinvol := pi_invol_of_card_orbs_four hder hcard_eq
    have hα1 : α i₁ = j₁ := (colOf_eq_iff L a i₁ j₁).mpr rfl
    have hβ1 : β i₁ = j₂ := (colOf_eq_iff L b i₁ j₂).mpr rfl
    have hα2 : α i₂ = j₂ := (colOf_eq_iff L a i₂ j₂).mpr hEq.symm
    have hβα : ∀ i, β (π i) = α i := fun i => by simp [π, Equiv.Perm.mul_apply]
    have hαπ1 : α (π i₁) = j₂ := by
      have := hβα (π i₁)
      rw [hinvol i₁] at this
      rw [← this, hβ1]
    have hi2 : i₂ = π i₁ := α.injective (hα2.trans hαπ1.symm)
    have hβ2 : β i₂ = j₁ := by rw [hi2, hβα, hα1]
    exact ((colOf_eq_iff L b i₂ j₁).mp hβ2).symm

/-! Section 3: Explicit groups of order 8 and uniqueness of `sig L 2 = 392` -/

def addZ23 (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val) % 8, by omega⟩

def L_Z23 : LatinSquare 8 where
  entry := addZ23
  row_bijective := fun i => Finite.injective_iff_bijective.mp (by
    intro j₁ j₂ h
    exact (by decide : ∀ i j₁ j₂ : Fin 8, addZ23 i j₁ = addZ23 i j₂ → j₁ = j₂) i j₁ j₂ h)
  col_bijective := fun j => Finite.injective_iff_bijective.mp (by
    intro i₁ i₂ h
    exact (by decide : ∀ j i₁ i₂ : Fin 8, addZ23 i₁ j = addZ23 i₂ j → i₁ = i₂) j i₁ i₂ h)

def addZ4Z2 (a b : Fin 8) : Fin 8 :=
  ⟨((a.val / 2 + b.val / 2) % 4) * 2 + (a.val % 2 + b.val % 2) % 2, by omega⟩

def subZ4Z2 (a b : Fin 8) : Fin 8 :=
  ⟨((a.val / 2 + 4 - b.val / 2) % 4) * 2 + (a.val % 2 + b.val % 2) % 2, by omega⟩

def L_Z4Z2 : LatinSquare 8 where
  entry := addZ4Z2
  row_bijective := fun i => Finite.injective_iff_bijective.mp (by
    intro j₁ j₂ h
    exact (by decide : ∀ i j₁ j₂ : Fin 8, addZ4Z2 i j₁ = addZ4Z2 i j₂ → j₁ = j₂) i j₁ j₂ h)
  col_bijective := fun j => Finite.injective_iff_bijective.mp (by
    intro i₁ i₂ h
    exact (by decide : ∀ j i₁ i₂ : Fin 8, addZ4Z2 i₁ j = addZ4Z2 i₂ j → i₁ = i₂) j i₁ i₂ h)

lemma sig_Z23_two : sig L_Z23 2 = 392 := by
  classical
  rw [sig_two_eq_sum_pairs]
  have h14 : ∀ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
        (Finset.univ.image fun i => L_Z23.entry i (σ i)) = P).card = 14 := by
    intro P hP
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    set α := colOf L_Z23 a
    set β := colOf L_Z23 b
    set π := β.symm * α
    have hα_val : ∀ i, α i = addZ23 a i := fun i => by
      rw [colOf_eq_iff]
      exact (by decide : ∀ a i : Fin 8, addZ23 i (addZ23 a i) = a) a i
    have hβ_val : ∀ i, β i = addZ23 b i := fun i => by
      rw [colOf_eq_iff]
      exact (by decide : ∀ b i : Fin 8, addZ23 i (addZ23 b i) = b) b i
    have hπ_val : ∀ i, π i = addZ23 i (addZ23 a b) := fun i => by
      apply β.injective
      rw [show β (π i) = α i by simp [π, Equiv.Perm.mul_apply], hα_val, hβ_val]
      exact (by decide : ∀ a b i : Fin 8, addZ23 a i = addZ23 b (addZ23 i (addZ23 a b))) a b i
    have hinvol : ∀ i, π (π i) = i := fun i => by
      rw [hπ_val, hπ_val]
      exact (by decide : ∀ a b i : Fin 8,
        addZ23 (addZ23 i (addZ23 a b)) (addZ23 a b) = i) a b i
    have hder : ∀ i, π i ≠ i := by
      intro i hi
      rw [hπ_val] at hi
      exact hab ((by decide : ∀ a b i : Fin 8, addZ23 i (addZ23 a b) = i → a = b) a b i hi)
    have horb_pair : ∀ i, orb π i = {i, π i} := by
      intro i
      ext j
      rw [mem_orb, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have hpow : ∀ m : ℕ, (π ^ m) i = if m % 2 = 0 then i else π i := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            by_cases hm : m % 2 = 0
            · have hm1 : (m + 1) % 2 ≠ 0 := by omega
              simp [hm, hm1]
            · have hm1 : (m + 1) % 2 = 0 := by omega
              simp [hm, hm1, hinvol]
        rw [hpow]
        split_ifs <;> simp
      · rintro (hj | hj)
        · rw [hj]; exact sameOrb_refl π i
        · rw [hj]; exact sameOrb_step π i
    set Orbs := Finset.univ.image (orb π)
    have hcard_orbs : Orbs.card = 4 := by
      have hsum : ∑ O ∈ Orbs, O.card = 8 := sum_card_orbs π
      have hall2 : ∀ O ∈ Orbs, O.card = 2 := by
        intro O hO
        rcases Finset.mem_image.mp hO with ⟨i, _, rfl⟩
        rw [horb_pair, Finset.card_pair (hder i).symm]
      have h2 : ∑ O ∈ Orbs, O.card = 2 * Orbs.card := by
        calc ∑ O ∈ Orbs, O.card = ∑ _O ∈ Orbs, 2 := Finset.sum_congr rfl hall2
          _ = 2 * Orbs.card := by simp [mul_comm]
      omega
    have hle := card_rank2_pair_le (by omega) L_Z23 hab
    rw [show (Finset.univ.image (orb ((colOf L_Z23 b).symm * colOf L_Z23 a))).card = 4 from
      hcard_orbs] at hle
    have hge : 14 ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
        (Finset.univ.image fun i => L_Z23.entry i (σ i)) = {a, b}).card := by
      set T := (Orbs.powerset.erase ∅).erase Orbs
      have hTcard : T.card = 14 := by
        have hne : Orbs ≠ ∅ := by
          intro h
          rw [h] at hcard_orbs
          simp at hcard_orbs
        dsimp only [T]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset_self Orbs⟩),
          Finset.card_erase_of_mem (Finset.empty_mem_powerset Orbs), Finset.card_powerset,
          hcard_orbs]
        rfl
      rw [← hTcard]
      let mkPerm : Finset (Finset (Fin 8)) → Equiv.Perm (Fin 8) := fun A =>
        Equiv.ofBijective (fun i => if orb π i ∈ A then α i else β i) <| by
          refine Finite.injective_iff_bijective.mp ?_
          intro i j hij
          dsimp only at hij
          have hαπ : ∀ x, α (π x) = β x := fun x => by
            have := show β (π (π x)) = α (π x) by simp [π, Equiv.Perm.mul_apply]
            rw [hinvol x] at this
            exact this.symm
          split_ifs at hij with hi hj hj
          · exact α.injective hij
          · have : i = π j := α.injective (by rw [hij, hαπ])
            subst this
            rw [← orb_eq_of_sameOrb (sameOrb_step π j)] at hi
            exact absurd hi hj
          · have : π i = j := α.injective (by rw [hαπ, hij])
            subst this
            rw [← orb_eq_of_sameOrb (sameOrb_step π i)] at hj
            exact absurd hj hi
          · exact β.injective hij
      refine Finset.card_le_card_of_injOn mkPerm ?_ ?_
      · intro A hA
        simp only [Finset.mem_coe, T, Finset.mem_erase, Finset.mem_powerset] at hA
        rcases hA with ⟨hAne, hAempty, hAsub⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          change L_Z23.entry i (if orb π i ∈ A then α i else β i) = a ∨
            L_Z23.entry i (if orb π i ∈ A then α i else β i) = b
          split_ifs
          · left; exact entry_colOf L_Z23 a i
          · right; exact entry_colOf L_Z23 b i
        · rintro (hx | hx)
          · rw [hx]
            obtain ⟨O, hOA⟩ := Finset.nonempty_iff_ne_empty.mpr hAempty
            rcases Finset.mem_image.mp (hAsub hOA) with ⟨i, _, rfl⟩
            refine ⟨i, ?_⟩
            change L_Z23.entry i (if orb π i ∈ A then α i else β i) = a
            rw [if_pos hOA, entry_colOf]
          · rw [hx]
            have hss : A ⊂ Orbs := Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, hAne⟩
            obtain ⟨O, hOOrbs, hOnA⟩ := Finset.exists_of_ssubset hss
            rcases Finset.mem_image.mp hOOrbs with ⟨i, _, rfl⟩
            refine ⟨i, ?_⟩
            change L_Z23.entry i (if orb π i ∈ A then α i else β i) = b
            rw [if_neg hOnA, entry_colOf]
      · intro A₁ hA₁ A₂ hA₂ hEq
        simp only [Finset.mem_coe, T, Finset.mem_erase, Finset.mem_powerset] at hA₁ hA₂
        ext O
        constructor
        · intro hO
          rcases Finset.mem_image.mp (hA₁.2.2 hO) with ⟨i, _, rfl⟩
          have hi := congrArg (fun σ : Equiv.Perm (Fin 8) => σ i) hEq
          change (if orb π i ∈ A₁ then α i else β i) = (if orb π i ∈ A₂ then α i else β i) at hi
          rw [if_pos hO] at hi
          by_contra h2
          rw [if_neg h2] at hi
          exact colOf_ne_of_ne L_Z23 hab i hi
        · intro hO
          rcases Finset.mem_image.mp (hA₂.2.2 hO) with ⟨i, _, rfl⟩
          have hi := congrArg (fun σ : Equiv.Perm (Fin 8) => σ i) hEq
          change (if orb π i ∈ A₁ then α i else β i) = (if orb π i ∈ A₂ then α i else β i) at hi
          rw [if_pos hO] at hi
          by_contra h1
          rw [if_neg h1] at hi
          exact colOf_ne_of_ne L_Z23 hab i hi.symm
    omega
  calc ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
          (Finset.univ.image fun i => L_Z23.entry i (σ i)) = P).card
      = ∑ _P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)), 14 :=
        Finset.sum_congr rfl h14
    _ = 392 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
        decide

lemma isotopic_Z23_of_sig_two_eq_392 (L : LatinSquare 8) (h392 : sig L 2 = 392) :
    ∀ k, sig L k = sig L_Z23 k := by
  have hquad := quadrangle_of_sig_two_eq_392 L h392
  let r₀ := (colEquiv L 0).symm
  let c₀ := (rowEquiv L 0).symm
  let M : LatinSquare 8 :=
    { entry := fun i j => L.entry (r₀ i) (c₀ j)
      row_bijective := fun i => (L.row_bijective (r₀ i)).comp c₀.bijective
      col_bijective := fun j => (L.col_bijective (c₀ j)).comp r₀.bijective }
  have hLM : ∀ k, sig L k = sig M k := fun k =>
    sig_isotopic L M (colEquiv L 0) (rowEquiv L 0) 1 (fun i j => by
      simp [M, r₀, c₀]) k
  let e : Fin 8 := L.entry 0 0
  have he_left : ∀ j, M.entry e j = j := fun j => by
    have hr : r₀ e = 0 := by
      apply (colEquiv L 0).injective
      simp [r₀, colEquiv_apply, e]
    change L.entry (r₀ e) (c₀ j) = j
    rw [hr]
    exact entry_rowEquiv_symm L 0 j
  have he_right : ∀ i, M.entry i e = i := fun i => by
    have hc : c₀ e = 0 := by
      apply (rowEquiv L 0).injective
      simp [c₀, rowEquiv_apply, e]
    change L.entry (r₀ i) (c₀ e) = i
    rw [hc]
    exact entry_colEquiv_symm L 0 i
  have hMquad : ∀ i₁ i₂ j₁ j₂, M.entry i₁ j₁ = M.entry i₂ j₂ → M.entry i₁ j₂ = M.entry i₂ j₁ :=
    fun i₁ i₂ j₁ j₂ h => hquad (r₀ i₁) (r₀ i₂) (c₀ j₁) (c₀ j₂) h
  have hself : ∀ x, M.entry x x = e := fun x => by
    have h1 : M.entry e x = M.entry x e := by rw [he_left, he_right]
    exact (hMquad e x x e h1).symm.trans (he_left e)
  have hcomm : ∀ x y, M.entry x y = M.entry y x := fun x y =>
    hMquad x y x y (by rw [hself, hself])
  have hcancel : ∀ x y, M.entry (M.entry x y) y = x := fun x y => by
    have h1 : M.entry x y = M.entry (M.entry x y) e := (he_right _).symm
    exact (hMquad x (M.entry x y) y e h1).symm.trans (he_right x)
  have hswap : ∀ x y z, M.entry (M.entry x y) z = M.entry (M.entry x z) y := fun x y z =>
    hMquad (M.entry x y) (M.entry x z) y z (by rw [hcancel, hcancel])
  have hassoc : ∀ x y z, M.entry (M.entry x y) z = M.entry x (M.entry y z) := fun x y z => by
    calc M.entry (M.entry x y) z
        = M.entry (M.entry x z) y := hswap x y z
      _ = M.entry y (M.entry x z) := hcomm _ _
      _ = M.entry y (M.entry z x) := by rw [hcomm x z]
      _ = M.entry (M.entry z x) y := hcomm _ _
      _ = M.entry (M.entry z y) x := hswap z x y
      _ = M.entry (M.entry y z) x := by rw [hcomm z y]
      _ = M.entry x (M.entry y z) := hcomm _ _
  have hv1 : ∃ v₁ : Fin 8, v₁ ≠ e := by
    have hlt : ({e} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by simp
    obtain ⟨v₁, _, hv1⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v₁, by simpa using hv1⟩
  rcases hv1 with ⟨v₁, hv1⟩
  have hv2 : ∃ v₂ : Fin 8, v₂ ∉ ({e, v₁} : Finset (Fin 8)) := by
    have hle : ({e, v₁} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    have hlt : ({e, v₁} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨v₂, _, hv2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v₂, hv2⟩
  rcases hv2 with ⟨v₂, hv2⟩
  have hv3 : ∃ v₃ : Fin 8, v₃ ∉ ({e, v₁, v₂, M.entry v₁ v₂} : Finset (Fin 8)) := by
    have hle : ({e, v₁, v₂, M.entry v₁ v₂} : Finset (Fin 8)).card ≤ 4 := by
      calc ({e, v₁, v₂, M.entry v₁ v₂} : Finset (Fin 8)).card
          ≤ ({v₁, v₂, M.entry v₁ v₂} : Finset (Fin 8)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({v₂, M.entry v₁ v₂} : Finset (Fin 8)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
    have hlt : ({e, v₁, v₂, M.entry v₁ v₂} : Finset (Fin 8)).card <
        (Finset.univ : Finset (Fin 8)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨v₃, _, hv3⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v₃, hv3⟩
  rcases hv3 with ⟨v₃, hv3⟩
  let sel : ℕ → Fin 8 → Fin 8 := fun b v => if b = 1 then v else e
  let φ : Fin 8 → Fin 8 := fun x =>
    M.entry (sel (x.val / 4) v₃)
      (M.entry (sel ((x.val / 2) % 2) v₂) (sel (x.val % 2) v₁))
  have hsel : ∀ (a b : ℕ) (v : Fin 8), a < 2 → b < 2 →
      M.entry (sel a v) (sel b v) = sel ((a ^^^ b) % 2) v := by
    intro a b v ha hb
    interval_cases a <;> interval_cases b <;> simp [sel, he_left, he_right, hself]
  have hbit0 : ∀ x y : Fin 8, (addZ23 x y).val % 2 = (x.val % 2 ^^^ y.val % 2) % 2 := by decide
  have hbit1 : ∀ x y : Fin 8,
      ((addZ23 x y).val / 2) % 2 = (((x.val / 2) % 2) ^^^ ((y.val / 2) % 2)) % 2 := by decide
  have hbit2 : ∀ x y : Fin 8,
      (addZ23 x y).val / 4 = ((x.val / 4) ^^^ (y.val / 4)) % 2 := by decide
  have hhom : ∀ x y : Fin 8, φ (addZ23 x y) = M.entry (φ x) (φ y) := by
    intro x y
    dsimp only [φ]
    rw [hbit0, hbit1, hbit2]
    rw [← hsel (x.val / 4) (y.val / 4) v₃ (by omega) (by omega),
      ← hsel ((x.val / 2) % 2) ((y.val / 2) % 2) v₂ (by omega) (by omega),
      ← hsel (x.val % 2) (y.val % 2) v₁ (by omega) (by omega)]
    set a3 := sel (x.val / 4) v₃
    set b3 := sel (y.val / 4) v₃
    set a2 := sel ((x.val / 2) % 2) v₂
    set b2 := sel ((y.val / 2) % 2) v₂
    set a1 := sel (x.val % 2) v₁
    set b1 := sel (y.val % 2) v₁
    have hpair : ∀ u₁ u₂ w₁ w₂ : Fin 8,
        M.entry (M.entry u₁ w₁) (M.entry u₂ w₂) = M.entry (M.entry u₁ u₂) (M.entry w₁ w₂) := by
      intro u₁ u₂ w₁ w₂
      rw [hassoc, ← hassoc w₁ u₂ w₂, hcomm w₁ u₂, hassoc u₂ w₁ w₂, ← hassoc]
    rw [← hpair a2 b2 a1 b1, ← hpair a3 b3 (M.entry a2 a1) (M.entry b2 b1)]
  have hker : ∀ z : Fin 8, φ z = e → z = 0 := by
    intro z hz
    have hmeq : ∀ x y : Fin 8, M.entry x y = e → x = y := by
      intro x y h
      calc x = M.entry (M.entry x y) y := (hcancel x y).symm
        _ = M.entry e y := by rw [h]
        _ = y := he_left y
    have h2_lt : z.val / 4 < 2 := by omega
    have h1_lt : (z.val / 2) % 2 < 2 := by omega
    have h0_lt : z.val % 2 < 2 := by omega
    have hb2 : z.val / 4 = 0 := by
      by_contra hne
      have h1 : z.val / 4 = 1 := by omega
      dsimp only [φ] at hz
      rw [h1] at hz
      have hv3_eq : v₃ = M.entry (sel ((z.val / 2) % 2) v₂) (sel (z.val % 2) v₁) :=
        hmeq _ _ (by simpa [sel] using hz)
      have hmem : v₃ ∈ ({e, v₁, v₂, M.entry v₁ v₂} : Finset (Fin 8)) := by
        rw [hv3_eq]
        interval_cases h_1 : (z.val / 2) % 2 <;> interval_cases h_0 : z.val % 2 <;>
          simp [sel, he_left, he_right, hcomm]
      exact hv3 hmem
    have hsel0 : ∀ v, sel 0 v = e := fun _ => rfl
    have hsel1 : ∀ v, sel 1 v = v := fun _ => rfl
    have hb1 : (z.val / 2) % 2 = 0 := by
      by_contra hne
      have h1 : (z.val / 2) % 2 = 1 := by omega
      dsimp only [φ] at hz
      rw [hb2, h1, hsel0, hsel1, he_left] at hz
      have hv2_eq : v₂ = sel (z.val % 2) v₁ := hmeq _ _ hz
      have hmem : v₂ ∈ ({e, v₁} : Finset (Fin 8)) := by
        rw [hv2_eq]
        interval_cases h_0 : z.val % 2 <;> simp [sel]
      exact hv2 hmem
    have hb0 : z.val % 2 = 0 := by
      by_contra hne
      have h1 : z.val % 2 = 1 := by omega
      dsimp only [φ] at hz
      rw [hb2, hb1, h1, hsel0, hsel0, hsel1, he_left, he_left] at hz
      exact hv1 hz
    ext
    change z.val = 0
    omega
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h0 : φ (addZ23 x y) = e := by rw [hhom, hxy, hself]
    have hz : addZ23 x y = 0 := hker _ h0
    exact (by decide : ∀ x y : Fin 8, addZ23 x y = 0 → x = y) x y hz
  let eφ : Equiv.Perm (Fin 8) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
  intro k
  rw [hLM k]
  exact (sig_isotopic L_Z23 M eφ eφ eφ (fun x y => hhom x y) k).symm

/-! Section 4: Verified DFS for rank-3 cuts of `L_Z23` and `L_Z4Z2` -/

def dfsTriple (sub : Fin 8 → Fin 8 → Fin 8) (t0 t1 t2 : Fin 8) :
    List (Fin 8) → List (Fin 8) → Bool → Bool → Bool → ℕ
  | [], _, h0, h1, h2 => if h0 && h1 && h2 then 1 else 0
  | r :: rs, used, h0, h1, h2 =>
    let s0 := sub t0 r
    let s1 := sub t1 r
    let s2 := sub t2 r
    let c0 := if s0 ∈ used then 0 else dfsTriple sub t0 t1 t2 rs (s0 :: used) true h1 h2
    let c1 := if s1 ∈ used then 0 else dfsTriple sub t0 t1 t2 rs (s1 :: used) h0 true h2
    let c2 := if s2 ∈ used then 0 else dfsTriple sub t0 t1 t2 rs (s2 :: used) h0 h1 true
    c0 + c1 + c2

noncomputable def validTriple (sub : Fin 8 → Fin 8 → Fin 8) (t0 t1 t2 : Fin 8)
    (rs used : List (Fin 8)) (h0 h1 h2 : Bool) : Finset (Fin 8 → Fin 8) := by
  classical
  exact Finset.univ.filter fun f =>
    (∀ r, r ∉ rs → f r = 0) ∧
    (∀ r ∈ rs, f r = sub t0 r ∨ f r = sub t1 r ∨ f r = sub t2 r) ∧
    (∀ r ∈ rs, f r ∉ used) ∧
    (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, f r₁ = f r₂ → r₁ = r₂) ∧
    (h0 = true ∨ ∃ r ∈ rs, f r = sub t0 r) ∧
    (h1 = true ∨ ∃ r ∈ rs, f r = sub t1 r) ∧
    (h2 = true ∨ ∃ r ∈ rs, f r = sub t2 r)

lemma card_filter_eq_zero_fun (n : ℕ) [NeZero n] :
    (Finset.univ.filter fun f : Fin n → Fin n => ∀ r, f r = 0).card = 1 := by
  have h : (Finset.univ.filter fun f : Fin n → Fin n => ∀ r, f r = 0) = {fun _ => 0} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hf => funext hf, fun hf r => congrFun hf r⟩
  rw [h, Finset.card_singleton]

lemma dfsTriple_eq_card (sub : Fin 8 → Fin 8 → Fin 8)
    (hsub_inj : ∀ r t₁ t₂, sub t₁ r = sub t₂ r → t₁ = t₂)
    {t0 t1 t2 : Fin 8} (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (rs : List (Fin 8)) (hnd : rs.Nodup) :
    ∀ (used : List (Fin 8)) (h0 h1 h2 : Bool),
      dfsTriple sub t0 t1 t2 rs used h0 h1 h2 = (validTriple sub t0 t1 t2 rs used h0 h1 h2).card := by
  classical
  induction rs with
  | nil =>
    intro used h0 h1 h2
    unfold dfsTriple validTriple
    cases h0 <;> cases h1 <;> cases h2 <;>
      simp [card_filter_eq_zero_fun]
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr, hrs⟩
    intro used h0 h1 h2
    unfold dfsTriple
    set s0 := sub t0 r
    set s1 := sub t1 r
    set s2 := sub t2 r
    have hs01 : s0 ≠ s1 := fun h => h01 (hsub_inj r t0 t1 h)
    have hs02 : s0 ≠ s2 := fun h => h02 (hsub_inj r t0 t2 h)
    have hs12 : s1 ≠ s2 := fun h => h12 (hsub_inj r t1 t2 h)
    set V := validTriple sub t0 t1 t2 (r :: rs) used h0 h1 h2
    set V0 := V.filter (fun f => f r = s0)
    set V1 := V.filter (fun f => f r = s1)
    set V2 := V.filter (fun f => f r = s2)
    have hV_eq : V = V0 ∪ (V1 ∪ V2) := by
      ext f
      simp only [V0, V1, V2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hf
        have hchoice := (Finset.mem_filter.mp hf).2.2.1 r (List.mem_cons_self ..)
        rcases hchoice with h | h | h
        · left; exact ⟨hf, h⟩
        · right; left; exact ⟨hf, h⟩
        · right; right; exact ⟨hf, h⟩
      · rintro (⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
    have hd12 : Disjoint V1 V2 := by
      rw [Finset.disjoint_left]
      intro f h1f h2f
      exact hs12 ((Finset.mem_filter.mp h1f).2.symm.trans (Finset.mem_filter.mp h2f).2)
    have hd012 : Disjoint V0 (V1 ∪ V2) := by
      rw [Finset.disjoint_left]
      intro f h0f h12f
      have hf0 := (Finset.mem_filter.mp h0f).2
      rcases Finset.mem_union.mp h12f with h1f | h2f
      · exact hs01 (hf0.symm.trans (Finset.mem_filter.mp h1f).2)
      · exact hs02 (hf0.symm.trans (Finset.mem_filter.mp h2f).2)
    have hcardV : V.card = V0.card + V1.card + V2.card := by
      rw [hV_eq, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd12, add_assoc]
    have hstep : ∀ (sk : Fin 8) (h0' h1' h2' : Bool)
        (h_or0 : h0' = true ↔ (h0 = true ∨ sk = s0))
        (h_or1 : h1' = true ↔ (h1 = true ∨ sk = s1))
        (h_or2 : h2' = true ↔ (h2 = true ∨ sk = s2))
        (hsk : sk = s0 ∨ sk = s1 ∨ sk = s2),
        (V.filter (fun f => f r = sk)).card =
          if sk ∈ used then 0 else dfsTriple sub t0 t1 t2 rs (sk :: used) h0' h1' h2' := by
      intro sk h0' h1' h2' h_or0 h_or1 h_or2 hsk
      split_ifs with hmem
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro f hf
        have hfr := (Finset.mem_filter.mp hf).2
        have hnu := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.1 r
          (List.mem_cons_self ..)
        rw [hfr] at hnu
        exact hnu hmem
      · rw [ih hrs (sk :: used) h0' h1' h2']
        refine Finset.card_bij (fun f _ => Function.update f r 0) ?_ ?_ ?_
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfV, hfr⟩
          rcases (Finset.mem_filter.mp hfV).2 with
            ⟨hzero, hch, hnu, hinj, hh0, hh1, hh2⟩
          simp only [validTriple, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            by_cases hxr : x = r
            · subst hxr; simp
            · rw [Function.update_of_ne hxr]
              exact hzero x (by simp [hxr, hx])
          · intro x hx
            have hxr : x ≠ r := fun h => hr (h ▸ hx)
            rw [Function.update_of_ne hxr]
            exact hch x (List.mem_cons_of_mem r hx)
          · intro x hx
            have hxr : x ≠ r := fun h => hr (h ▸ hx)
            rw [Function.update_of_ne hxr, List.mem_cons]
            push Not
            refine ⟨?_, hnu x (List.mem_cons_of_mem r hx)⟩
            intro hEq
            exact hxr (hinj x (List.mem_cons_of_mem r hx) r (List.mem_cons_self ..) (hEq.trans hfr.symm))
          · intro x₁ hx₁ x₂ hx₂ hEq
            have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx₁)
            have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx₂)
            rw [Function.update_of_ne hx1r, Function.update_of_ne hx2r] at hEq
            exact hinj x₁ (List.mem_cons_of_mem r hx₁) x₂ (List.mem_cons_of_mem r hx₂) hEq
          · rw [h_or0]
            rcases hh0 with h | ⟨x, hx, hfx⟩
            · left; left; exact h
            · rcases List.mem_cons.mp hx with rfl | hx'
              · left; right; exact hfr.symm.trans hfx
              · right; refine ⟨x, hx', ?_⟩
                rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx'))]; exact hfx
          · rw [h_or1]
            rcases hh1 with h | ⟨x, hx, hfx⟩
            · left; left; exact h
            · rcases List.mem_cons.mp hx with rfl | hx'
              · left; right; exact hfr.symm.trans hfx
              · right; refine ⟨x, hx', ?_⟩
                rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx'))]; exact hfx
          · rw [h_or2]
            rcases hh2 with h | ⟨x, hx, hfx⟩
            · left; left; exact h
            · rcases List.mem_cons.mp hx with rfl | hx'
              · left; right; exact hfr.symm.trans hfx
              · right; refine ⟨x, hx', ?_⟩
                rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx'))]; exact hfx
        · intro f₁ hf₁ f₂ hf₂ hEq
          funext x
          by_cases hxr : x = r
          · subst hxr
            exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
          · have := congrFun hEq x
            rwa [Function.update_of_ne hxr, Function.update_of_ne hxr] at this
        · intro g hg
          rcases (Finset.mem_filter.mp hg).2 with ⟨hzero, hch, hnu, hinj, hh0, hh1, hh2⟩
          refine ⟨Function.update g r sk, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨?_, by simp⟩
            simp only [V, validTriple, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              have hxr : x ≠ r := fun h => hx (h ▸ List.mem_cons_self ..)
              rw [Function.update_of_ne hxr]
              exact hzero x (fun h => hx (List.mem_cons_of_mem r h))
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [Function.update_self]; exact hsk
              · rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx'))]
                exact hch x hx'
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · simpa using hmem
              · rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx'))]
                exact fun h => hnu x hx' (List.mem_cons_of_mem sk h)
            · intro x₁ hx₁ x₂ hx₂ hEq
              rcases List.mem_cons.mp hx₁ with hx1_eq | hx1' <;>
              rcases List.mem_cons.mp hx₂ with hx2_eq | hx2'
              · exact hx1_eq.trans hx2_eq.symm
              · have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx2')
                rw [hx1_eq, Function.update_self, Function.update_of_ne hx2r] at hEq
                exact absurd (hEq ▸ List.mem_cons_self ..) (hnu x₂ hx2')
              · have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx1')
                rw [hx2_eq, Function.update_self, Function.update_of_ne hx1r] at hEq
                exact absurd (hEq.symm ▸ List.mem_cons_self ..) (hnu x₁ hx1')
              · have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx1')
                have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx2')
                rw [Function.update_of_ne hx1r, Function.update_of_ne hx2r] at hEq
                exact hinj x₁ hx1' x₂ hx2' hEq
            · rcases hh0 with h | ⟨x, hx, hgx⟩
              · rcases h_or0.mp h with h0t | hsk0
                · left; exact h0t
                · right; exact ⟨r, List.mem_cons_self .., by simp [hsk0, s0]⟩
              · right; refine ⟨x, List.mem_cons_of_mem r hx, ?_⟩
                rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx))]; exact hgx
            · rcases hh1 with h | ⟨x, hx, hgx⟩
              · rcases h_or1.mp h with h1t | hsk1
                · left; exact h1t
                · right; exact ⟨r, List.mem_cons_self .., by simp [hsk1, s1]⟩
              · right; refine ⟨x, List.mem_cons_of_mem r hx, ?_⟩
                rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx))]; exact hgx
            · rcases hh2 with h | ⟨x, hx, hgx⟩
              · rcases h_or2.mp h with h2t | hsk2
                · left; exact h2t
                · right; exact ⟨r, List.mem_cons_self .., by simp [hsk2, s2]⟩
              · right; refine ⟨x, List.mem_cons_of_mem r hx, ?_⟩
                rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx))]; exact hgx
          · funext x
            by_cases hxr : x = r
            · rw [hxr, Function.update_self, hzero r hr]
            · rw [Function.update_of_ne hxr, Function.update_of_ne hxr]
    have hV0 := hstep s0 true h1 h2 (by simp) (by simp [hs01]) (by simp [hs02]) (Or.inl rfl)
    have hV1 := hstep s1 h0 true h2 (by simp [hs01.symm]) (by simp) (by simp [hs12]) (Or.inr (Or.inl rfl))
    have hV2 := hstep s2 h0 h1 true (by simp [hs02.symm]) (by simp [hs12.symm]) (by simp) (Or.inr (Or.inr rfl))
    rw [hcardV, hV0, hV1, hV2]

lemma card_triple_eq_dfsTriple (add sub : Fin 8 → Fin 8 → Fin 8)
    (hadd_sub : ∀ r t, add r (sub t r) = t)
    (hsub_add : ∀ r c, sub (add r c) r = c)
    {t0 t1 t2 : Fin 8} (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
      (Finset.univ.image fun i => add i (σ i)) = {t0, t1, t2}).card =
    dfsTriple sub t0 t1 t2 (List.finRange 8) [] false false false := by
  classical
  have hsub_inj : ∀ r a b, sub a r = sub b r → a = b := fun r a b h => by
    have := congrArg (add r) h
    rwa [hadd_sub, hadd_sub] at this
  rw [dfsTriple_eq_card sub hsub_inj h01 h02 h12 (List.finRange 8) (List.nodup_finRange 8)]
  refine Finset.card_bij (fun σ _ => (σ : Fin 8 → Fin 8)) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [validTriple, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_finRange,
      not_true_eq_false, IsEmpty.forall_iff, List.not_mem_nil, not_false_eq_true,
      implies_true, Bool.false_eq_true, false_or, true_and, forall_const]
    refine ⟨?_, fun r₁ r₂ h => σ.injective h, ?_, ?_, ?_⟩
    · intro r
      have hmem : add r (σ r) ∈ ({t0, t1, t2} : Finset (Fin 8)) := by
        rw [← hσ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · left; rw [← h, hsub_add]
      · right; left; rw [← h, hsub_add]
      · right; right; rw [← h, hsub_add]
    · have hmem : t0 ∈ Finset.univ.image (fun i => add i (σ i)) := by rw [hσ]; simp
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      exact ⟨r, by rw [← hr, hsub_add]⟩
    · have hmem : t1 ∈ Finset.univ.image (fun i => add i (σ i)) := by rw [hσ]; simp
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      exact ⟨r, by rw [← hr, hsub_add]⟩
    · have hmem : t2 ∈ Finset.univ.image (fun i => add i (σ i)) := by rw [hσ]; simp
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      exact ⟨r, by rw [← hr, hsub_add]⟩
  · intro σ₁ _ σ₂ _ hEq
    exact Equiv.ext (congrFun hEq)
  · intro f hf
    simp only [validTriple, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_finRange,
      not_true_eq_false, IsEmpty.forall_iff, List.not_mem_nil, not_false_eq_true,
      implies_true, Bool.false_eq_true, false_or, true_and, forall_const] at hf
    rcases hf with ⟨hch, hinj, ⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      rcases hch r with h | h | h <;> simp [σ, h, hadd_sub]
    · rintro (rfl | rfl | rfl)
      · exact ⟨r0, by simp [σ, hr0, hadd_sub]⟩
      · exact ⟨r1, by simp [σ, hr1, hadd_sub]⟩
      · exact ⟨r2, by simp [σ, hr2, hadd_sub]⟩

lemma triple_double_count (L : LatinSquare 8) (add : Fin 8 → Fin 8 → Fin 8)
    (hL : L.entry = add)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero : ∀ a, add a 0 = a)
    (hadd_bij : ∀ g, Function.Bijective (fun x => add x g)) :
    3 * sig L 3 = 8 * ∑ P ∈ Finset.powersetCard 2 (Finset.univ.erase (0 : Fin 8)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
        (Finset.univ.image fun i => add i (σ i)) = insert 0 P).card := by
  classical
  let N : Finset (Fin 8) → ℕ := fun S =>
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
      (Finset.univ.image fun i => add i (σ i)) = S).card
  have hN_trans : ∀ (S : Finset (Fin 8)) (g : Fin 8), N (S.image (fun x => add x g)) = N S := by
    intro S g
    let tg : Equiv.Perm (Fin 8) := Equiv.ofBijective (fun x => add x g) (hadd_bij g)
    refine Finset.card_bij (fun σ _ => tg.symm * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have himg : (Finset.univ.image fun i => add i ((tg.symm * σ) i)).image tg =
          Finset.univ.image fun i => add i (σ i) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          refine ⟨i, ?_⟩
          change add i (σ i) = add (add i (tg.symm (σ i))) g
          rw [hassoc]
          exact congrArg (add i) (tg.apply_symm_apply (σ i)).symm
        · rintro ⟨i, rfl⟩
          refine ⟨add i (tg.symm (σ i)), ⟨i, rfl⟩, ?_⟩
          change add (add i (tg.symm (σ i))) g = add i (σ i)
          rw [hassoc]
          exact congrArg (add i) (tg.apply_symm_apply (σ i))
      have h1 : (Finset.univ.image fun i => add i ((tg.symm * σ) i)).image tg = S.image tg := by
        rw [himg, hσ]; rfl
      ext y
      constructor
      · intro hy
        have hmem : tg y ∈ S.image tg := h1 ▸ Finset.mem_image_of_mem tg hy
        rcases Finset.mem_image.mp hmem with ⟨z, hz, hzy⟩
        rwa [← tg.injective hzy]
      · intro hy
        have hmem : tg y ∈ (Finset.univ.image fun i => add i ((tg.symm * σ) i)).image tg :=
          h1.symm ▸ Finset.mem_image_of_mem tg hy
        rcases Finset.mem_image.mp hmem with ⟨z, hz, hzy⟩
        rwa [← tg.injective hzy]
    · intro σ₁ _ σ₂ _ hEq
      have := congrArg (fun τ => tg * τ) hEq
      simpa [mul_assoc] using this
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨tg * τ, ?_, by apply Equiv.ext; intro x; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hτ]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨add i (τ i), ⟨i, rfl⟩, hassoc i (τ i) g⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hassoc i (τ i) g).symm⟩
  have hsig3 : sig L 3 = ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)), N S := by
    unfold sig
    rw [hL]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin 8) => Finset.univ.image fun i => add i (σ i))
      (t := Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)))]
    · refine Finset.sum_congr rfl ?_
      intro S hS
      congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (Finset.mem_powersetCard.mp hS).2, h⟩⟩
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσ⟩
  have hdc : 3 * ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)), N S =
      ∑ a : Fin 8, ∑ S ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 8))).filter (a ∈ ·),
        N S := by
    calc 3 * ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)), N S
        = ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)), S.card * N S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_powersetCard.mp hS).2]
      _ = ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)), ∑ _a ∈ S, N S := by
          refine Finset.sum_congr rfl fun S _ => by simp
      _ = ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)),
            ∑ a : Fin 8, if a ∈ S then N S else 0 := by
          refine Finset.sum_congr rfl fun S _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ a : Fin 8, ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 8)),
            if a ∈ S then N S else 0 := Finset.sum_comm
      _ = ∑ a : Fin 8, ∑ S ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 8))).filter (a ∈ ·),
            N S := by
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
  rw [hsig3, hdc]
  have hfiber : ∀ a : Fin 8,
      ∑ S ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 8))).filter (a ∈ ·), N S =
      ∑ P ∈ Finset.powersetCard 2 (Finset.univ.erase (0 : Fin 8)), N (insert 0 P) := by
    intro a
    let ta : Equiv.Perm (Fin 8) := Equiv.ofBijective (fun x => add x a) (hadd_bij a)
    refine Finset.sum_bij (fun S _ => (S.image ta.symm).erase 0) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hS3, haS⟩
      rw [Finset.mem_powersetCard] at hS3 ⊢
      have h0mem : (0 : Fin 8) ∈ S.image ta.symm := by
        refine Finset.mem_image.mpr ⟨a, haS, ?_⟩
        apply ta.injective
        rw [ta.apply_symm_apply]
        change a = add 0 a
        rw [hcomm, hzero]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem h0mem, Finset.card_image_of_injective _ ta.symm.injective,
          hS3.2]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h01 : (0 : Fin 8) ∈ S₁.image ta.symm := by
        refine Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp hS₁).2, ?_⟩
        apply ta.injective; rw [ta.apply_symm_apply]; change a = add 0 a; rw [hcomm, hzero]
      have h02 : (0 : Fin 8) ∈ S₂.image ta.symm := by
        refine Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp hS₂).2, ?_⟩
        apply ta.injective; rw [ta.apply_symm_apply]; change a = add 0 a; rw [hcomm, hzero]
      have hEq' : S₁.image ta.symm = S₂.image ta.symm := by
        rw [← Finset.insert_erase h01, ← Finset.insert_erase h02, hEq]
      ext x
      have hx : ta.symm x ∈ S₁.image ta.symm ↔ ta.symm x ∈ S₂.image ta.symm := by rw [hEq']
      simpa [ta.symm.injective.eq_iff] using hx
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      have h0P : (0 : Fin 8) ∉ P := fun h => (Finset.mem_erase.mp (hP.1 h)).1 rfl
      refine ⟨(insert 0 P).image ta, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ ta.injective, Finset.card_insert_of_notMem h0P, hP.2]
        · refine Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 P, ?_⟩
          change add 0 a = a; rw [hcomm, hzero]
      · ext x
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨hx0, _, ⟨y, rfl | hyP, rfl⟩, hyx⟩
          · rw [ta.symm_apply_apply] at hyx; exact absurd hyx.symm hx0
          · rw [ta.symm_apply_apply] at hyx; rwa [← hyx]
        · intro hxP
          exact ⟨fun h => h0P (h ▸ hxP), ta x, ⟨x, Or.inr hxP, rfl⟩, ta.symm_apply_apply x⟩
    · intro S hS
      have h0mem : (0 : Fin 8) ∈ S.image ta.symm := by
        refine Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp hS).2, ?_⟩
        apply ta.injective; rw [ta.apply_symm_apply]; change a = add 0 a; rw [hcomm, hzero]
      rw [Finset.insert_erase h0mem]
      have hS_eq : S = (S.image ta.symm).image (fun x => add x a) := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · intro hx
          exact ⟨ta.symm x, ⟨x, hx, rfl⟩, ta.apply_symm_apply x⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          have : add (ta.symm y) a = y := ta.apply_symm_apply y
          rwa [this]
      conv_lhs => rw [hS_eq]
      exact hN_trans (S.image ta.symm) a
  simp_rw [hfiber]
  simp [N]

lemma N_affine_eq (add : Fin 8 → Fin 8 → Fin 8)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_bij : ∀ g, Function.Bijective (fun x => add x g))
    (φ : Equiv.Perm (Fin 8)) (hφ : ∀ a b, φ (add a b) = add (φ a) (φ b))
    (t : Fin 8) (S : Finset (Fin 8)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
      (Finset.univ.image fun i => add i (σ i)) = S.image (fun x => add (φ x) t)).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
      (Finset.univ.image fun i => add i (σ i)) = S).card := by
  classical
  let tt : Equiv.Perm (Fin 8) := Equiv.ofBijective (fun x => add x t) (hadd_bij t)
  let aff : Equiv.Perm (Fin 8) := φ.trans tt
  have haff : ∀ x, aff x = add (φ x) t := fun _ => rfl
  refine Finset.card_bij (fun σ _ => φ.symm * (tt.symm * σ) * φ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have himg : (Finset.univ.image fun i => add i ((φ.symm * (tt.symm * σ) * φ) i)).image aff =
        Finset.univ.image fun i => add i (σ i) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, haff]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨φ i, ?_⟩
        rw [hφ, φ.apply_symm_apply, hassoc]
        exact congrArg (add (φ i)) (tt.apply_symm_apply (σ (φ i))).symm
      · rintro ⟨j, rfl⟩
        refine ⟨add (φ.symm j) (φ.symm (tt.symm (σ j))), ⟨φ.symm j, by rw [φ.apply_symm_apply]⟩, ?_⟩
        rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply, hassoc]
        exact congrArg (add j) (tt.apply_symm_apply (σ j))
    have h1 : (Finset.univ.image fun i => add i ((φ.symm * (tt.symm * σ) * φ) i)).image aff =
        S.image aff := by
      rw [himg, hσ]; rfl
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp (h1 ▸ Finset.mem_image_of_mem aff hy) with ⟨z, hz, hzy⟩
      rwa [← aff.injective hzy]
    · intro hy
      rcases Finset.mem_image.mp (h1.symm ▸ Finset.mem_image_of_mem aff hy) with ⟨z, hz, hzy⟩
      rwa [← aff.injective hzy]
  · intro σ₁ _ σ₂ _ hEq
    have h1 := congrArg (fun τ => tt * (φ * τ * φ.symm)) hEq
    apply Equiv.ext
    intro x
    have hx := congrArg (fun τ : Equiv.Perm (Fin 8) => τ x) h1
    simpa [Equiv.Perm.mul_apply] using hx
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨tt * (φ * τ * φ.symm), ?_, by apply Equiv.ext; intro x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hτ]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨add (φ.symm i) (τ (φ.symm i)), ⟨φ.symm i, rfl⟩, ?_⟩
      change add (φ (add (φ.symm i) (τ (φ.symm i)))) t = add i (add (φ (τ (φ.symm i))) t)
      rw [hφ, φ.apply_symm_apply, hassoc]
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨φ j, ?_⟩
      rw [φ.symm_apply_apply]
      change add (φ j) (add (φ (τ j)) t) = add (φ (add j (τ j))) t
      rw [hφ, hassoc]

/-! Computing `sig L_Z23 3 = 2016` -/

def linZ23 (x y z k : Fin 8) : Fin 8 :=
  addZ23 (if k.val / 4 = 1 then z else 0)
    (addZ23 (if (k.val / 2) % 2 = 1 then y else 0) (if k.val % 2 = 1 then x else 0))

lemma exists_aut_Z23 : ∀ x y : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    ∃ z : Fin 8,
      (∀ a b : Fin 8, linZ23 x y z a = linZ23 x y z b → a = b) ∧
      (∀ a b : Fin 8, linZ23 x y z (addZ23 a b) = addZ23 (linZ23 x y z a) (linZ23 x y z b)) ∧
      linZ23 x y z 0 = 0 ∧ linZ23 x y z 1 = x ∧ linZ23 x y z 2 = y := by
  decide

lemma dfs_Z23_012 : dfsTriple addZ23 0 1 2 (List.finRange 8) [] false false false = 36 := by
  decide

lemma sig_Z23_three : sig L_Z23 3 = 2016 := by
  classical
  have hdc := triple_double_count L_Z23 addZ23 rfl
    (by decide) (by decide) (by decide)
    (fun g => Finite.injective_iff_bijective.mp (fun a b h =>
      (by decide : ∀ g a b : Fin 8, addZ23 a g = addZ23 b g → a = b) g a b h))
  have h36 : ∀ P ∈ Finset.powersetCard 2 (Finset.univ.erase (0 : Fin 8)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
        (Finset.univ.image fun i => addZ23 i (σ i)) = insert 0 P).card = 36 := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP.2
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (hP.1 (by simp))).1
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp (hP.1 (by simp))).1
    obtain ⟨z, hinj, hhom, h0, h1, h2⟩ := exists_aut_Z23 x y hx0 hy0 hxy
    let φ : Equiv.Perm (Fin 8) :=
      Equiv.ofBijective (linZ23 x y z) (Finite.injective_iff_bijective.mp hinj)
    have hEq : insert (0 : Fin 8) {x, y} =
        ({0, 1, 2} : Finset (Fin 8)).image (fun u => addZ23 (φ u) 0) := by
      ext u
      simp [φ, h0, h1, h2, show ∀ a : Fin 8, addZ23 a 0 = a by decide]
    rw [hEq, N_affine_eq addZ23 (by decide)
      (fun g => Finite.injective_iff_bijective.mp (fun a b h =>
        (by decide : ∀ g a b : Fin 8, addZ23 a g = addZ23 b g → a = b) g a b h))
      φ hhom 0 {0, 1, 2}]
    rw [card_triple_eq_dfsTriple addZ23 addZ23 (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact dfs_Z23_012
  rw [Finset.sum_congr rfl h36, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hdc
  have h21 : Nat.choose (8 - 1) 2 = 21 := by decide
  rw [h21] at hdc
  omega

/-! Computing `sig L_Z4Z2 3 = 1632` -/

def autZ4Z2 (k a : Fin 8) : Fin 8 :=
  let c1 := if k.val / 4 = 1 then 3 else 1
  let c2 := (k.val / 2) % 2
  let c3 := k.val % 2
  ⟨((c1 * (a.val / 2) + 2 * c2 * (a.val % 2)) % 4) * 2 +
    (c3 * (a.val / 2) + a.val % 2) % 2, by omega⟩

lemma autZ4Z2_spec : ∀ k : Fin 8,
    (∀ a b : Fin 8, autZ4Z2 k a = autZ4Z2 k b → a = b) ∧
    (∀ a b : Fin 8, autZ4Z2 k (addZ4Z2 a b) = addZ4Z2 (autZ4Z2 k a) (autZ4Z2 k b)) := by
  decide

def clsZ4Z2 (x y : Fin 8) : Fin 3 :=
  if (x.val = 1 ∨ x.val = 4 ∨ x.val = 5) ∧ (y.val = 1 ∨ y.val = 4 ∨ y.val = 5) then 0
  else if (x.val % 2 = 0 ∧ y.val % 2 = 0) ∨
          (x.val = 3 ∧ (y.val = 4 ∨ y.val = 7)) ∨ (x.val = 4 ∧ y.val = 7) ∨
          (y.val = 3 ∧ (x.val = 4 ∨ x.val = 7)) ∨ (y.val = 4 ∧ x.val = 7) then 1
  else 2

def rep0 (_c : Fin 3) : Fin 8 := 0
def rep1 (c : Fin 3) : Fin 8 := if c = 1 then 2 else 1
def rep2 (c : Fin 3) : Fin 8 := if c = 2 then 2 else 4
def repCount (c : Fin 3) : ℕ := if c = 0 then 36 else if c = 1 then 60 else 12

lemma exists_aff_Z4Z2 : ∀ x y : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    ∃ k t : Fin 8,
      let f := fun u => addZ4Z2 (autZ4Z2 k u) t
      let c := clsZ4Z2 x y
      (f (rep0 c) = 0 ∨ f (rep0 c) = x ∨ f (rep0 c) = y) ∧
      (f (rep1 c) = 0 ∨ f (rep1 c) = x ∨ f (rep1 c) = y) ∧
      (f (rep2 c) = 0 ∨ f (rep2 c) = x ∨ f (rep2 c) = y) := by
  decide

lemma clsZ4Z2_symm : ∀ x y : Fin 8, clsZ4Z2 x y = clsZ4Z2 y x := by decide

lemma dfs_Z4Z2_0 : dfsTriple subZ4Z2 0 1 4 (List.finRange 8) [] false false false = 36 := by
  decide

lemma dfs_Z4Z2_1 : dfsTriple subZ4Z2 0 2 4 (List.finRange 8) [] false false false = 60 := by
  decide

lemma dfs_Z4Z2_2 : dfsTriple subZ4Z2 0 1 2 (List.finRange 8) [] false false false = 12 := by
  decide

lemma sum_repCount_Z4Z2 :
    (∑ x : Fin 8, ∑ y : Fin 8,
      if x ≠ 0 ∧ y ≠ 0 ∧ x < y then repCount (clsZ4Z2 x y) else 0) = 612 := by
  decide

lemma rep_ne : ∀ c : Fin 3, rep0 c ≠ rep1 c ∧ rep0 c ≠ rep2 c ∧ rep1 c ≠ rep2 c := by
  decide

lemma card_rep_Z4Z2 (c : Fin 3) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
      (Finset.univ.image fun i => addZ4Z2 i (σ i)) = {rep0 c, rep1 c, rep2 c}).card =
    repCount c := by
  fin_cases c
  · dsimp only
    rw [show rep0 ⟨0, by omega⟩ = 0 from rfl, show rep1 ⟨0, by omega⟩ = 1 from rfl,
        show rep2 ⟨0, by omega⟩ = 4 from rfl, show repCount ⟨0, by omega⟩ = 36 from rfl,
        card_triple_eq_dfsTriple addZ4Z2 subZ4Z2 (by decide) (by decide)
          (by decide) (by decide) (by decide)]
    exact dfs_Z4Z2_0
  · dsimp only
    rw [show rep0 ⟨1, by omega⟩ = 0 from rfl, show rep1 ⟨1, by omega⟩ = 2 from rfl,
        show rep2 ⟨1, by omega⟩ = 4 from rfl, show repCount ⟨1, by omega⟩ = 60 from rfl,
        card_triple_eq_dfsTriple addZ4Z2 subZ4Z2 (by decide) (by decide)
          (by decide) (by decide) (by decide)]
    exact dfs_Z4Z2_1
  · dsimp only
    rw [show rep0 ⟨2, by omega⟩ = 0 from rfl, show rep1 ⟨2, by omega⟩ = 1 from rfl,
        show rep2 ⟨2, by omega⟩ = 2 from rfl, show repCount ⟨2, by omega⟩ = 12 from rfl,
        card_triple_eq_dfsTriple addZ4Z2 subZ4Z2 (by decide) (by decide)
          (by decide) (by decide) (by decide)]
    exact dfs_Z4Z2_2

lemma sig_Z4Z2_three : sig L_Z4Z2 3 = 1632 := by
  classical
  have hdc := triple_double_count L_Z4Z2 addZ4Z2 rfl
    (by decide) (by decide) (by decide)
    (fun g => Finite.injective_iff_bijective.mp (fun a b h =>
      (by decide : ∀ g a b : Fin 8, addZ4Z2 a g = addZ4Z2 b g → a = b) g a b h))
  have hpair_val : ∀ x y : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
        (Finset.univ.image fun i => addZ4Z2 i (σ i)) = {0, x, y}).card =
      repCount (clsZ4Z2 x y) := by
    intro x y hx0 hy0 hxy
    obtain ⟨k, t, h0, h1, h2⟩ := exists_aff_Z4Z2 x y hx0 hy0 hxy
    set c := clsZ4Z2 x y
    let φ : Equiv.Perm (Fin 8) :=
      Equiv.ofBijective (autZ4Z2 k) (Finite.injective_iff_bijective.mp (autZ4Z2_spec k).1)
    let f : Fin 8 → Fin 8 := fun u => addZ4Z2 (φ u) t
    have hf_inj : Function.Injective f := by
      intro u v huv
      exact φ.injective ((by decide : ∀ t a b : Fin 8, addZ4Z2 a t = addZ4Z2 b t → a = b) t _ _ huv)
    have hrep_ne := rep_ne c
    have hsub : ({rep0 c, rep1 c, rep2 c} : Finset (Fin 8)).image f ⊆ {0, x, y} := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    have hcard_l : (({rep0 c, rep1 c, rep2 c} : Finset (Fin 8)).image f).card = 3 := by
      rw [Finset.card_image_of_injective _ hf_inj,
        Finset.card_insert_of_notMem (by simp [hrep_ne.1, hrep_ne.2.1]),
        Finset.card_pair hrep_ne.2.2]
    have hcard_r : ({0, x, y} : Finset (Fin 8)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hy0.symm]), Finset.card_pair hxy]
    have hEq : ({0, x, y} : Finset (Fin 8)) =
        ({rep0 c, rep1 c, rep2 c} : Finset (Fin 8)).image (fun u => addZ4Z2 (φ u) t) :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_l, hcard_r])).symm
    rw [hEq, N_affine_eq addZ4Z2 (by decide)
      (fun g => Finite.injective_iff_bijective.mp (fun a b h =>
        (by decide : ∀ g a b : Fin 8, addZ4Z2 a g = addZ4Z2 b g → a = b) g a b h))
      φ (autZ4Z2_spec k).2 t {rep0 c, rep1 c, rep2 c}]
    exact card_rep_Z4Z2 c
  have hsum : ∑ P ∈ Finset.powersetCard 2 (Finset.univ.erase (0 : Fin 8)),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
        (Finset.univ.image fun i => addZ4Z2 i (σ i)) = insert 0 P).card = 612 := by
    let pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 =>
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 < p.2
    have hbij : ∑ P ∈ Finset.powersetCard 2 (Finset.univ.erase (0 : Fin 8)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) =>
          (Finset.univ.image fun i => addZ4Z2 i (σ i)) = insert 0 P).card =
        ∑ p ∈ pairs, repCount (clsZ4Z2 p.1 p.2) := by
      refine (Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin 8))) ?_ ?_ ?_ ?_).symm
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (ne_of_lt hp.2.2)⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hp.1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨hp.2.1, Finset.mem_univ _⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin 8)) := by rw [← hEq]; simp
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin 8)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; exact ne_of_lt hp₁.2.2 (h1.trans h2.symm)
        · exact Prod.ext h1 h2
        · exfalso; have := lt_trans (h1 ▸ hp₁.2.2) (h2 ▸ hp₂.2.2); exact lt_irrefl _ this
        · exfalso; exact ne_of_lt hp₁.2.2 (h1.trans h2.symm)
      · intro P hP
        rw [Finset.mem_powersetCard] at hP
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP.2
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp (hP.1 (by simp))).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp (hP.1 (by simp))).1
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [pairs, ha0, hb0, hlt], rfl⟩
        · exact ⟨(b, a), by simp [pairs, ha0, hb0, hgt], Finset.pair_comm b a⟩
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        exact (hpair_val p.1 p.2 hp.1 hp.2.1 (ne_of_lt hp.2.2)).symm
    rw [hbij]
    have hsum_eq : ∑ p ∈ pairs, repCount (clsZ4Z2 p.1 p.2) =
        ∑ x : Fin 8, ∑ y : Fin 8,
          if x ≠ 0 ∧ y ≠ 0 ∧ x < y then repCount (clsZ4Z2 x y) else 0 := by
      rw [Finset.sum_filter, Finset.sum_product]
    rw [hsum_eq]
    exact sum_repCount_Z4Z2
  rw [hsum] at hdc
  omega

/-! Section 5: Order 9 — `MinimizesSig 9 8 L_Z9` and `¬ MaximizesSig 9 9 L_Z9` -/

def addZ9 (a b : Fin 9) : Fin 9 := ⟨(a.val + b.val) % 9, by omega⟩
def subZ9 (a b : Fin 9) : Fin 9 := ⟨(a.val + 9 - b.val) % 9, by omega⟩

def L_Z9 : LatinSquare 9 where
  entry := addZ9
  row_bijective := fun i => Finite.injective_iff_bijective.mp (fun j₁ j₂ h =>
    (by decide : ∀ i j₁ j₂ : Fin 9, addZ9 i j₁ = addZ9 i j₂ → j₁ = j₂) i j₁ j₂ h)
  col_bijective := fun j => Finite.injective_iff_bijective.mp (fun i₁ i₂ h =>
    (by decide : ∀ j i₁ i₂ : Fin 9, addZ9 i₁ j = addZ9 i₂ j → i₁ = i₂) j i₁ i₂ h)

def addZ33 (a b : Fin 9) : Fin 9 :=
  ⟨((a.val / 3 + b.val / 3) % 3) * 3 + (a.val % 3 + b.val % 3) % 3, by omega⟩

def subZ33 (a b : Fin 9) : Fin 9 :=
  ⟨((a.val / 3 + 3 - b.val / 3) % 3) * 3 + (a.val % 3 + 3 - b.val % 3) % 3, by omega⟩

def L_Z33 : LatinSquare 9 where
  entry := addZ33
  row_bijective := fun i => Finite.injective_iff_bijective.mp (fun j₁ j₂ h =>
    (by decide : ∀ i j₁ j₂ : Fin 9, addZ33 i j₁ = addZ33 i j₂ → j₁ = j₂) i j₁ j₂ h)
  col_bijective := fun j => Finite.injective_iff_bijective.mp (fun i₁ i₂ h =>
    (by decide : ∀ j i₁ i₂ : Fin 9, addZ33 i₁ j = addZ33 i₂ j → i₁ = i₂) j i₁ i₂ h)

lemma exists_unique_one_of_sum_eq_one {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℕ}
    (h : ∑ x ∈ S, f x = 1) :
    ∃ a ∈ S, f a = 1 ∧ ∀ x ∈ S, x ≠ a → f x = 0 := by
  have hne : ∃ a ∈ S, f a ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero hall
    omega
  rcases hne with ⟨a, haS, hfa⟩
  have hsplit := Finset.add_sum_erase S f haS
  rw [h] at hsplit
  have hfa1 : f a = 1 := by omega
  have hrest0 : ∑ x ∈ S.erase a, f x = 0 := by omega
  refine ⟨a, haS, hfa1, ?_⟩
  intro x hxS hxa
  exact (Finset.sum_eq_zero_iff.mp hrest0) x (Finset.mem_erase.mpr ⟨hxa, hxS⟩)

lemma sig_Z9_eight_eq_zero : sig L_Z9 8 = 0 := by
  classical
  unfold sig
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  let g : Fin 9 → Fin 9 := fun i => addZ9 i (σ i)
  set S := Finset.univ.image g
  have hS_card : S.card = 8 := hσ
  have hcompl_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hb_not : b ∉ S := by
    have : b ∈ Finset.univ \ S := hb_eq ▸ Finset.mem_singleton_self b
    exact (Finset.mem_sdiff.mp this).2
  have hS_eq : S = Finset.univ.erase b := by
    ext x
    rw [Finset.mem_erase]
    constructor
    · intro hx
      exact ⟨fun h => hb_not (h ▸ hx), Finset.mem_univ x⟩
    · rintro ⟨hxb, _⟩
      by_contra hxS
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
      rw [hb_eq, Finset.mem_singleton] at this
      exact hxb this
  let fib : Fin 9 → Finset (Fin 9) := fun x => Finset.univ.filter (fun i => g i = x)
  have hfib_pos : ∀ x ∈ S, 1 ≤ (fib x).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.card_pos.mpr ⟨i, by simp [fib]⟩
  have hfib_sum : ∑ x ∈ S, (fib x).card = 9 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := S)
      (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i))
    simpa [fib] using h.symm
  have hdiff_sum : ∑ x ∈ S, ((fib x).card - 1) = 1 := by
    have hadd : ∑ x ∈ S, ((fib x).card - 1 + 1) = ∑ x ∈ S, (fib x).card :=
      Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hfib_pos x hx)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hS_card, hfib_sum] at hadd
    omega
  obtain ⟨a, haS, ha1, hrest⟩ := exists_unique_one_of_sum_eq_one hdiff_sum
  have hfa2 : (fib a).card = 2 := by have := hfib_pos a haS; omega
  have hfx1 : ∀ x ∈ S, x ≠ a → (fib x).card = 1 := fun x hx hxa => by
    have h1 := hfib_pos x hx
    have h2 := hrest x hx hxa
    omega
  let toZ9 : Fin 9 → ZMod 9 := fun x => (x.val : ZMod 9)
  have htoZ9_add : ∀ x y : Fin 9, toZ9 (addZ9 x y) = toZ9 x + toZ9 y := by decide
  have htoZ9_inj : Function.Injective toZ9 := by
    intro x y h
    exact (by decide : ∀ x y : Fin 9, (x.val : ZMod 9) = (y.val : ZMod 9) → x = y) x y h
  have hsum_all : ∑ x : Fin 9, toZ9 x = 0 := by decide
  have hway1 : ∑ i : Fin 9, toZ9 (g i) = 0 := by
    calc ∑ i : Fin 9, toZ9 (g i)
        = ∑ i : Fin 9, (toZ9 i + toZ9 (σ i)) := Finset.sum_congr rfl fun i _ => htoZ9_add i (σ i)
      _ = (∑ i : Fin 9, toZ9 i) + ∑ i : Fin 9, toZ9 (σ i) := Finset.sum_add_distrib
      _ = (∑ i : Fin 9, toZ9 i) + ∑ i : Fin 9, toZ9 i := by rw [Equiv.sum_comp σ toZ9]
      _ = 0 := by rw [hsum_all, add_zero]
  have hway2 : ∑ i : Fin 9, toZ9 (g i) = (∑ x ∈ S, toZ9 x) + toZ9 a := by
    have hfw : ∑ i : Fin 9, toZ9 (g i) = ∑ x ∈ S, ∑ i ∈ fib x, toZ9 (g i) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i)) _).symm
    rw [hfw]
    have hterm : ∀ x ∈ S, ∑ i ∈ fib x, toZ9 (g i) = (fib x).card • toZ9 x := by
      intro x _
      calc ∑ i ∈ fib x, toZ9 (g i)
          = ∑ _i ∈ fib x, toZ9 x := Finset.sum_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]
        _ = (fib x).card • toZ9 x := Finset.sum_const _
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.add_sum_erase S (fun x => (fib x).card • toZ9 x) haS,
      ← Finset.add_sum_erase S toZ9 haS, hfa2, two_nsmul]
    have hrest_eq : ∑ x ∈ S.erase a, (fib x).card • toZ9 x = ∑ x ∈ S.erase a, toZ9 x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hfx1 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx), one_nsmul]
    rw [hrest_eq]
    abel
  have hsumS : (∑ x ∈ S, toZ9 x) + toZ9 b = 0 := by
    rw [hS_eq, Finset.sum_erase_add _ _ (Finset.mem_univ b), hsum_all]
  have hab_eq : toZ9 a = toZ9 b := by
    have h1 : (∑ x ∈ S, toZ9 x) + toZ9 a = (∑ x ∈ S, toZ9 x) + toZ9 b := by
      rw [← hway2, hway1, hsumS]
    exact add_left_cancel h1
  exact hb_not (htoZ9_inj hab_eq ▸ haS)

lemma minimizes_Z9_eight : MinimizesSig 9 8 L_Z9 := fun _ => by
  rw [sig_Z9_eight_eq_zero]
  exact Nat.zero_le _

/-! Section 6: Verified DFS for canonical transversals at `n = 9` -/

def dfsTrans (add : Fin 9 → Fin 9 → Fin 9) :
    List (Fin 9) → List (Fin 9) → List (Fin 9) → ℕ
  | [], _, _ => 1
  | r :: rs, usedC, usedS =>
    ((List.finRange 9).filter fun c => !(c ∈ usedC) && !(add r c ∈ usedS)).foldl
      (fun acc c => acc + dfsTrans add rs (c :: usedC) (add r c :: usedS)) 0

noncomputable def validTrans (add : Fin 9 → Fin 9 → Fin 9)
    (rs usedC usedS : List (Fin 9)) : Finset (Fin 9 → Fin 9) := by
  classical
  exact Finset.univ.filter fun f =>
    (∀ r, r ∉ rs → f r = 0) ∧
    (∀ r ∈ rs, f r ∉ usedC) ∧
    (∀ r ∈ rs, add r (f r) ∉ usedS) ∧
    (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, f r₁ = f r₂ → r₁ = r₂) ∧
    (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, add r₁ (f r₁) = add r₂ (f r₂) → r₁ = r₂)

lemma foldl_add_eq_sum {α : Type*} (l : List α) (g : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (g : α → ℕ) : (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    have hx' : x ∉ xs.toFinset := by simpa using hx
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hx', ih hxs]

lemma dfsTrans_eq_card (add : Fin 9 → Fin 9 → Fin 9)
    (rs : List (Fin 9)) (hnd : rs.Nodup) :
    ∀ usedC usedS : List (Fin 9),
      dfsTrans add rs usedC usedS = (validTrans add rs usedC usedS).card := by
  classical
  induction rs with
  | nil =>
    intro usedC usedS
    unfold dfsTrans validTrans
    simp [card_filter_eq_zero_fun]
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr, hrs⟩
    intro usedC usedS
    unfold dfsTrans
    set cands := (List.finRange 9).filter fun c => !(c ∈ usedC) && !(add r c ∈ usedS)
    have hcands_nd : cands.Nodup := (List.nodup_finRange 9).filter _
    rw [foldl_add_eq_sum, zero_add, list_map_sum_eq_finset_sum cands hcands_nd]
    set V := validTrans add (r :: rs) usedC usedS
    have hmem_cands : ∀ c : Fin 9, c ∈ cands.toFinset ↔ c ∉ usedC ∧ add r c ∉ usedS := by
      intro c
      simp [cands]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin 9 → Fin 9 => f r) (t := cands.toFinset)]
    · refine Finset.sum_congr rfl ?_
      intro c hc
      rcases (hmem_cands c).mp hc with ⟨hcC, hcS⟩
      rw [ih hrs (c :: usedC) (add r c :: usedS)]
      refine (Finset.card_bij (fun f _ => Function.update f r 0) ?_ ?_ ?_).symm
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfV, hfr⟩
        rcases (Finset.mem_filter.mp hfV).2 with ⟨hzero, hnuC, hnuS, hinjC, hinjS⟩
        simp only [validTrans, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          by_cases hxr : x = r
          · subst hxr; simp
          · rw [Function.update_of_ne hxr]
            exact hzero x (by simp [hxr, hx])
        · intro x hx
          have hxr : x ≠ r := fun h => hr (h ▸ hx)
          rw [Function.update_of_ne hxr, List.mem_cons]
          push Not
          refine ⟨?_, hnuC x (List.mem_cons_of_mem r hx)⟩
          intro hEq
          exact hxr (hinjC x (List.mem_cons_of_mem r hx) r (List.mem_cons_self ..) (hEq.trans hfr.symm))
        · intro x hx
          have hxr : x ≠ r := fun h => hr (h ▸ hx)
          rw [Function.update_of_ne hxr, List.mem_cons]
          push Not
          refine ⟨?_, hnuS x (List.mem_cons_of_mem r hx)⟩
          intro hEq
          exact hxr (hinjS x (List.mem_cons_of_mem r hx) r (List.mem_cons_self ..)
            (hEq.trans (congrArg (add r) hfr.symm)))
        · intro x₁ hx₁ x₂ hx₂ hEq
          have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx₁)
          have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx₂)
          rw [Function.update_of_ne hx1r, Function.update_of_ne hx2r] at hEq
          exact hinjC x₁ (List.mem_cons_of_mem r hx₁) x₂ (List.mem_cons_of_mem r hx₂) hEq
        · intro x₁ hx₁ x₂ hx₂ hEq
          have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx₁)
          have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx₂)
          rw [Function.update_of_ne hx1r, Function.update_of_ne hx2r] at hEq
          exact hinjS x₁ (List.mem_cons_of_mem r hx₁) x₂ (List.mem_cons_of_mem r hx₂) hEq
      · intro f₁ hf₁ f₂ hf₂ hEq
        funext x
        by_cases hxr : x = r
        · subst hxr
          exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
        · have := congrFun hEq x
          rwa [Function.update_of_ne hxr, Function.update_of_ne hxr] at this
      · intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hzero, hnuC, hnuS, hinjC, hinjS⟩
        refine ⟨Function.update g r c, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨?_, by simp⟩
          simp only [V, validTrans, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            have hxr : x ≠ r := fun h => hx (h ▸ List.mem_cons_self ..)
            rw [Function.update_of_ne hxr]
            exact hzero x (fun h => hx (List.mem_cons_of_mem r h))
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · simpa using hcC
            · rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx'))]
              exact fun h => hnuC x hx' (List.mem_cons_of_mem c h)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · simpa using hcS
            · rw [Function.update_of_ne (fun h : x = r => hr (h ▸ hx'))]
              exact fun h => hnuS x hx' (List.mem_cons_of_mem (add r c) h)
          · intro x₁ hx₁ x₂ hx₂ hEq
            rcases List.mem_cons.mp hx₁ with hx1_eq | hx1' <;>
            rcases List.mem_cons.mp hx₂ with hx2_eq | hx2'
            · exact hx1_eq.trans hx2_eq.symm
            · have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx2')
              rw [hx1_eq, Function.update_self, Function.update_of_ne hx2r] at hEq
              exact absurd (hEq ▸ List.mem_cons_self ..) (hnuC x₂ hx2')
            · have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx1')
              rw [hx2_eq, Function.update_self, Function.update_of_ne hx1r] at hEq
              exact absurd (hEq.symm ▸ List.mem_cons_self ..) (hnuC x₁ hx1')
            · have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx1')
              have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx2')
              rw [Function.update_of_ne hx1r, Function.update_of_ne hx2r] at hEq
              exact hinjC x₁ hx1' x₂ hx2' hEq
          · intro x₁ hx₁ x₂ hx₂ hEq
            rcases List.mem_cons.mp hx₁ with hx1_eq | hx1' <;>
            rcases List.mem_cons.mp hx₂ with hx2_eq | hx2'
            · exact hx1_eq.trans hx2_eq.symm
            · have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx2')
              rw [hx1_eq, Function.update_self, Function.update_of_ne hx2r] at hEq
              exact absurd (hEq ▸ List.mem_cons_self ..) (hnuS x₂ hx2')
            · have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx1')
              rw [hx2_eq, Function.update_self, Function.update_of_ne hx1r] at hEq
              exact absurd (hEq.symm ▸ List.mem_cons_self ..) (hnuS x₁ hx1')
            · have hx1r : x₁ ≠ r := fun h => hr (h ▸ hx1')
              have hx2r : x₂ ≠ r := fun h => hr (h ▸ hx2')
              rw [Function.update_of_ne hx1r, Function.update_of_ne hx2r] at hEq
              exact hinjS x₁ hx1' x₂ hx2' hEq
        · funext x
          by_cases hxr : x = r
          · rw [hxr, Function.update_self, hzero r hr]
          · rw [Function.update_of_ne hxr, Function.update_of_ne hxr]
    · intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨_, hnuC, hnuS, _, _⟩
      exact (hmem_cands (f r)).mpr ⟨hnuC r (List.mem_cons_self ..), hnuS r (List.mem_cons_self ..)⟩

lemma sig_nine_eq_nine_mul_dfsTrans (L : LatinSquare 9) (add sub : Fin 9 → Fin 9 → Fin 9)
    (hL : L.entry = add)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hzero : ∀ a, add 0 a = a)
    (hadd_sub : ∀ a b, add (sub a b) b = a)
    (_hsub_add : ∀ a b, sub (add a b) b = a)
    (hadd_bij : ∀ g, Function.Bijective (fun x => add x g)) :
    sig L 9 = 9 * dfsTrans add [1, 2, 3, 4, 5, 6, 7, 8] [0] [0] := by
  classical
  have hnd : ([1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).Nodup := by decide
  have hmem_rs : ∀ r : Fin 9, r ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)) ↔ r ≠ 0 := by decide
  rw [dfsTrans_eq_card add [1, 2, 3, 4, 5, 6, 7, 8] hnd [0] [0]]
  set V := validTrans add [1, 2, 3, 4, 5, 6, 7, 8] [0] [0]
  have hcard_prod : 9 * V.card = ((Finset.univ : Finset (Fin 9)) ×ˢ V).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [hcard_prod]
  unfold sig
  rw [hL]
  have hf_inj : ∀ p ∈ (Finset.univ : Finset (Fin 9)) ×ˢ V, Function.Injective p.2 := by
    intro p hp r₁ r₂ hEq
    rcases (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2 with
      ⟨hzero_f, hnuC, _, hinjC, _⟩
    by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0
    · rw [h1, h2]
    · subst h1
      have hz : p.2 0 = 0 := hzero_f 0 (by simp [hmem_rs])
      have hne : p.2 r₂ ≠ 0 := by simpa using hnuC r₂ ((hmem_rs r₂).mpr h2)
      exact absurd (hEq.symm.trans hz) hne
    · subst h2
      have hz : p.2 0 = 0 := hzero_f 0 (by simp [hmem_rs])
      have hne : p.2 r₁ ≠ 0 := by simpa using hnuC r₁ ((hmem_rs r₁).mpr h1)
      exact absurd (hEq.trans hz) hne
    · exact hinjC r₁ ((hmem_rs r₁).mpr h1) r₂ ((hmem_rs r₂).mpr h2) hEq
  refine (Finset.card_bij
    (fun p : Fin 9 × (Fin 9 → Fin 9) => fun hp =>
      let tc : Equiv.Perm (Fin 9) := Equiv.ofBijective (fun x => add x p.1) (hadd_bij p.1)
      tc * Equiv.ofBijective p.2 (Finite.injective_iff_bijective.mp (hf_inj p hp)))
    ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2 with
      ⟨hzero_f, _, hnuS, _, hinjS⟩
    have hdiag_inj : Function.Injective (fun i : Fin 9 => add i (p.2 i)) := by
      intro r₁ r₂ hEq
      by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0
      · rw [h1, h2]
      · subst h1
        have hz : add 0 (p.2 0) = 0 := by rw [hzero, hzero_f 0 (by simp [hmem_rs])]
        have hne : add r₂ (p.2 r₂) ≠ 0 := by simpa using hnuS r₂ ((hmem_rs r₂).mpr h2)
        exact absurd (hEq.symm.trans hz) hne
      · subst h2
        have hz : add 0 (p.2 0) = 0 := by rw [hzero, hzero_f 0 (by simp [hmem_rs])]
        have hne : add r₁ (p.2 r₁) ≠ 0 := by simpa using hnuS r₁ ((hmem_rs r₁).mpr h1)
        exact absurd (hEq.trans hz) hne
      · exact hinjS r₁ ((hmem_rs r₁).mpr h1) r₂ ((hmem_rs r₂).mpr h2) hEq
    have hfull_inj : Function.Injective (fun i : Fin 9 => add i (add (p.2 i) p.1)) := by
      intro r₁ r₂ hEq
      dsimp only at hEq
      rw [← hassoc, ← hassoc] at hEq
      exact hdiag_inj ((hadd_bij p.1).1 hEq)
    change (Finset.univ.image fun i : Fin 9 => add i (add (p.2 i) p.1)).card = 9
    rw [Finset.card_image_of_injective _ hfull_inj, Finset.card_univ, Fintype.card_fin]
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hval : ∀ i : Fin 9, add (p₁.2 i) p₁.1 = add (p₂.2 i) p₂.1 := fun i =>
      congrArg (fun σ : Equiv.Perm (Fin 9) => σ i) hEq
    have h01 : p₁.2 0 = 0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2.1 0 (by simp [hmem_rs])
    have h02 : p₂.2 0 = 0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2.1 0 (by simp [hmem_rs])
    have hc : p₁.1 = p₂.1 := by
      have := hval 0
      rwa [h01, h02, hzero, hzero] at this
    refine Prod.ext hc ?_
    funext i
    have := hval i
    rw [hc] at this
    exact (hadd_bij p₂.1).1 this
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hσ_inj : Function.Injective (fun i : Fin 9 => add i (σ i)) := by
      have hcard : (Finset.univ.image fun i : Fin 9 => add i (σ i)).card =
          (Finset.univ : Finset (Fin 9)).card := by simpa using hσ
      exact fun a b h => Finset.card_image_iff.mp hcard
        (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) h
    let c := σ 0
    let f : Fin 9 → Fin 9 := fun i => sub (σ i) c
    have hf_add : ∀ i, add (f i) c = σ i := fun i => hadd_sub (σ i) c
    have hf0 : f 0 = 0 := by
      apply (hadd_bij c).1
      change add (f 0) c = add 0 c
      rw [hf_add 0, hzero]
    have hf_mem : (c, f) ∈ Finset.univ ×ˢ V := by
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ c, ?_⟩
      simp only [V, validTrans, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have hr0 : r = 0 := by
          by_contra hne
          exact hr ((hmem_rs r).mpr hne)
        subst hr0; exact hf0
      · intro r hr
        simp only [List.mem_singleton]
        intro hEq
        have hσr : σ r = c := by rw [← hf_add r, hEq, hzero]
        have hr0 : r = 0 := σ.injective hσr
        exact ((hmem_rs r).mp hr) hr0
      · intro r hr
        simp only [List.mem_singleton]
        intro hEq
        have h1 : add r (σ r) = add 0 (σ 0) := by
          rw [← hf_add r, ← hassoc, hEq, hzero]
        exact ((hmem_rs r).mp hr) (hσ_inj h1)
      · intro r₁ _ r₂ _ hEq
        exact σ.injective (by rw [← hf_add r₁, ← hf_add r₂, hEq])
      · intro r₁ _ r₂ _ hEq
        have h1 : add r₁ (σ r₁) = add r₂ (σ r₂) := by
          rw [← hf_add r₁, ← hf_add r₂, ← hassoc, ← hassoc, hEq]
        exact hσ_inj h1
    refine ⟨(c, f), hf_mem, ?_⟩
    apply Equiv.ext
    intro i
    exact hf_add i

lemma dfs_Z9_trans : dfsTrans addZ9 [1, 2, 3, 4, 5, 6, 7, 8] [0] [0] = 225 := by decide

lemma dfs_Z33_trans : dfsTrans addZ33 [1, 2, 3, 4, 5, 6, 7, 8] [0] [0] = 249 := by decide

lemma sig_Z9_nine : sig L_Z9 9 = 2025 := by
  rw [sig_nine_eq_nine_mul_dfsTrans L_Z9 addZ9 subZ9 rfl
    (by decide) (by decide) (by decide) (by decide)
    (fun g => Finite.injective_iff_bijective.mp (fun a b h =>
      (by decide : ∀ g a b : Fin 9, addZ9 a g = addZ9 b g → a = b) g a b h)),
    dfs_Z9_trans]

lemma sig_Z33_nine : sig L_Z33 9 = 2241 := by
  rw [sig_nine_eq_nine_mul_dfsTrans L_Z33 addZ33 subZ33 rfl
    (by decide) (by decide) (by decide) (by decide)
    (fun g => Finite.injective_iff_bijective.mp (fun a b h =>
      (by decide : ∀ g a b : Fin 9, addZ33 a g = addZ33 b g → a = b) g a b h)),
    dfs_Z33_trans]

end OMA.P_mo_194963_c3

theorem OMA.solution : type_of% @OMA.S_mo_194963_c3.main := by
  open OMA.S_mo_194963_c3 OMA.P_mo_194963_c3 in
  refine ⟨?_, ?_⟩
  · refine ⟨8, by omega, ?_, ?_, ?_⟩
    · intro L ⟨hmin3, hmax2⟩
      have h392 : sig L 2 = 392 := by
        have hge : 392 ≤ sig L 2 := by
          have := hmax2 L_Z23
          rwa [sig_Z23_two] at this
        exact le_antisymm (sig_two_le_392 L) hge
      have hL3 : sig L 3 = 2016 := by
        rw [isotopic_Z23_of_sig_two_eq_392 L h392 3, sig_Z23_three]
      have hle : sig L 3 ≤ sig L_Z4Z2 3 := hmin3 L_Z4Z2
      rw [hL3, sig_Z4Z2_three] at hle
      omega
    · refine ⟨L_Z23, fun M => ?_⟩
      rw [sig_Z23_two]
      exact sig_two_le_392 M
    · exact exists_minimizesSig 3 ⟨L_Z23⟩
  · refine ⟨9, by omega, L_Z9, minimizes_Z9_eight, ?_⟩
    intro hmax
    have hle : sig L_Z33 9 ≤ sig L_Z9 9 := hmax L_Z33
    rw [sig_Z33_nine, sig_Z9_nine] at hle
    omega
