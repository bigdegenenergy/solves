import OMAStatements.S_mo_247177_c3

/-!
Proof of `OMA.S_mo_247177_c3.main`.

The basic zeta-to-chainCount extraction lemmas (`log_zero`, `valid`, `nz`, `counts`)
and the `extra`/`splitCard`/`paths_step` setup are reused from `mo-247177-c2`.
The remaining sections prove:
1. Binomial decomposition `chainCount C m = ∑ k, m.choose k * nonDegChainCount C k`
   and preservation of acyclicity and all non-degenerate nerve counts.
2. Determination of `LinearPlusDiscrete n k` and `Fin n` among all finite categories.
3. Determination of `Kronecker r` among all finite categories.
4. Determination of `SplitIdempotent` among all finite categories.
5. Determination of object count, automorphism group order, and isomorphism (for
   automorphism order 1 or prime) among connected finite groupoids.
-/

open CategoryTheory PowerSeries OMA.S_mo_247177_c3

namespace OMA.P_mo_247177_c3
noncomputable section
open scoped Classical

section Basic

variable (C : Type) [SmallCategory C] [FinCategory C]

lemma log_zero : constantCoeff (logZeta C) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, logZeta, coeff_mk, if_pos rfl]

lemma valid : HasSubst (logZeta C) := HasSubst.of_constantCoeff_zero' (log_zero C)

lemma nz : zeta C ≠ 0 := by
  have h : coeff 0 (zeta C) = 1 := by
    rw [zeta, coeff_subst' (valid C), finsum_eq_single _ 0]
    · simp
    · intro i hi
      simp [coeff_zero_eq_constantCoeff, log_zero, zero_pow hi]
  intro e
  simp [e] at h

lemma counts {C D : Type} [SmallCategory C] [FinCategory C] [SmallCategory D] [FinCategory D]
    (h : zeta C = zeta D) (m : ℕ) :
    chainCount C (m + 1) = chainCount D (m + 1) := by
  have e := congrArg (derivative ℚ) h
  unfold zeta at e h
  rw [derivative_subst (valid C), derivative_subst (valid D), derivative_exp, h] at e
  have t := congrArg (coeff m) (mul_left_cancel₀ (nz D) e)
  rw [coeff_derivative, coeff_derivative, logZeta, logZeta, coeff_mk, coeff_mk,
    if_neg (Nat.succ_ne_zero m), if_neg (Nat.succ_ne_zero m)] at t
  push_cast at t
  have hn : (m : ℚ) + 1 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn] at t
  exact_mod_cast t

def extra {C : Type} [SmallCategory C] [FinCategory C] (x y : C) : ℕ :=
  Fintype.card (x ⟶ y) - if x = y then 1 else 0

lemma splitCard {C : Type} [SmallCategory C] [FinCategory C] (x y : C) :
    Fintype.card (x ⟶ y) = (if x = y then 1 else 0) + extra x y := by
  unfold extra
  split
  · subst y
    have : 0 < Fintype.card (x ⟶ x) := Fintype.card_pos_iff.mpr ⟨𝟙 x⟩
    omega
  · omega

lemma paths_step {C : Type} [SmallCategory C] [FinCategory C] (x : C) (m : ℕ) :
    paths C (m + 1) x = paths C m x + ∑ y : C, extra x y * paths C m y := by
  rw [paths]
  simp_rw [splitCard, add_mul, Finset.sum_add_distrib]
  simp [ite_mul]

lemma paths_one_pos {C : Type} [SmallCategory C] [FinCategory C] (x : C) :
    1 ≤ paths C 1 x := by
  rw [paths_step, paths]
  omega

lemma card_le_chainCount_one {C : Type} [SmallCategory C] [FinCategory C] :
    Fintype.card C ≤ chainCount C 1 := by
  calc Fintype.card C = ∑ _x : C, 1 := by simp
    _ ≤ ∑ x : C, paths C 1 x := Finset.sum_le_sum fun x _ => paths_one_pos x
    _ = chainCount C 1 := rfl

lemma nonDegPaths_succ {C : Type} [SmallCategory C] [FinCategory C] (x : C) (m : ℕ) :
    nonDegPaths C (m + 1) x = ∑ y : C, extra x y * nonDegPaths C m y := by
  rfl

lemma nonDegChainCount_zero {C : Type} [SmallCategory C] [FinCategory C] :
    nonDegChainCount C 0 = Fintype.card C := by
  simp [nonDegChainCount, nonDegPaths]

lemma nonDegChainCount_one {C : Type} [SmallCategory C] [FinCategory C] :
    nonDegChainCount C 1 = ∑ x : C, ∑ y : C, extra x y := by
  simp [nonDegChainCount, nonDegPaths, extra]

lemma paths_eq_sum_choose {C : Type} [SmallCategory C] [FinCategory C] :
    ∀ (m : ℕ) (x : C),
      paths C m x = ∑ k ∈ Finset.range (m + 1), m.choose k * nonDegPaths C k x
  | 0, x => by simp [paths, nonDegPaths]
  | m + 1, x => by
      rw [paths_step]
      have ih1 := paths_eq_sum_choose m x
      have ih2 : ∀ y : C, paths C m y =
          ∑ k ∈ Finset.range (m + 1), m.choose k * nonDegPaths C k y :=
        fun y => paths_eq_sum_choose m y
      rw [ih1]
      simp_rw [ih2, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∑ k ∈ Finset.range (m + 1), ∑ y : C,
          extra x y * (m.choose k * nonDegPaths C k y) =
          ∑ k ∈ Finset.range (m + 1), m.choose k * nonDegPaths C (k + 1) x := by
        apply Finset.sum_congr rfl
        intro k _
        rw [nonDegPaths_succ, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      rw [hswap]
      rw [Finset.sum_range_succ' (f := fun k => (m + 1).choose k * nonDegPaths C k x)]
      simp_rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, add_mul, Finset.sum_add_distrib]
      have hshift :
          (∑ k ∈ Finset.range (m + 1), m.choose (k + 1) * nonDegPaths C (k + 1) x) +
            (m + 1).choose 0 * nonDegPaths C 0 x =
          ∑ k ∈ Finset.range (m + 1), m.choose k * nonDegPaths C k x := by
        rw [Finset.sum_range_succ' (f := fun k => m.choose k * nonDegPaths C k x)]
        rw [Finset.sum_range_succ (f := fun k => m.choose (k + 1) * nonDegPaths C (k + 1) x)]
        simp
      rw [add_assoc, hshift, add_comm]

lemma chainCount_eq_sum_choose {C : Type} [SmallCategory C] [FinCategory C] (m : ℕ) :
    chainCount C m = ∑ k ∈ Finset.range (m + 1), m.choose k * nonDegChainCount C k := by
  unfold chainCount nonDegChainCount
  simp_rw [paths_eq_sum_choose]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

lemma isoCat_paths_eq {C D : Type} [SmallCategory C] [FinCategory C]
    [SmallCategory D] [FinCategory D]
    (F : C ⥤ D) (hobj : Function.Bijective F.obj)
    (hmap : ∀ x y : C, Function.Bijective (F.map : (x ⟶ y) → (F.obj x ⟶ F.obj y))) :
    ∀ (m : ℕ) (x : C), paths C m x = paths D m (F.obj x)
  | 0, _ => rfl
  | m + 1, x => by
      simp only [paths]
      let e := Equiv.ofBijective F.obj hobj
      rw [← Equiv.sum_comp e (fun y : D => Fintype.card (F.obj x ⟶ y) * paths D m y)]
      apply Finset.sum_congr rfl
      intro y _
      have hcard : Fintype.card (x ⟶ y) = Fintype.card (F.obj x ⟶ F.obj y) :=
        Fintype.card_congr (Equiv.ofBijective _ (hmap x y))
      rw [hcard, isoCat_paths_eq F hobj hmap m y]
      rfl

lemma isoCat_zeta_eq {C D : Type} [SmallCategory C] [FinCategory C]
    [SmallCategory D] [FinCategory D] (h : S_mo_247177_c3.IsoCat C D) :
    zeta C = zeta D := by
  obtain ⟨F, hobj, hmap⟩ := h
  have hcc : ∀ m, chainCount C m = chainCount D m := by
    intro m
    unfold chainCount
    let e := Equiv.ofBijective F.obj hobj
    rw [← Equiv.sum_comp e (fun y : D => paths D m y)]
    apply Finset.sum_congr rfl
    intro x _
    exact isoCat_paths_eq F hobj hmap m x
  unfold zeta logZeta
  congr 1
  ext m
  simp [hcc]

lemma isoCat_trans {C D E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (h1 : S_mo_247177_c3.IsoCat C D) (h2 : S_mo_247177_c3.IsoCat D E) : S_mo_247177_c3.IsoCat C E := by
  obtain ⟨F, hFobj, hFmap⟩ := h1
  obtain ⟨G, hGobj, hGmap⟩ := h2
  refine ⟨F ⋙ G, hGobj.comp hFobj, fun x y => (hGmap (F.obj x) (F.obj y)).comp (hFmap x y)⟩

end Basic

section Acyclic

def NonDegWalk (C : Type) [SmallCategory C] [FinCategory C] : ℕ → C → Prop
  | 0, _ => True
  | k + 1, x => ∃ y : C, 0 < extra x y ∧ NonDegWalk C k y

lemma nonDegPaths_pos_iff {C : Type} [SmallCategory C] [FinCategory C] :
    ∀ (k : ℕ) (x : C), 0 < nonDegPaths C k x ↔ NonDegWalk C k x
  | 0, x => by simp [nonDegPaths, NonDegWalk]
  | k + 1, x => by
      rw [nonDegPaths_succ, NonDegWalk]
      constructor
      · intro h
        obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
        have hpos : 0 < extra x y * nonDegPaths C k y := Nat.pos_of_ne_zero hy
        refine ⟨y, (Nat.mul_pos_iff_of_pos_right ?_).mp hpos,
          (nonDegPaths_pos_iff k y).mp ?_⟩
        · exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hy)
        · exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hy)
      · rintro ⟨y, hxy, hy⟩
        have hky : 0 < nonDegPaths C k y := (nonDegPaths_pos_iff k y).mpr hy
        have hterm : 0 < extra x y * nonDegPaths C k y := Nat.mul_pos hxy hky
        exact lt_of_lt_of_le hterm
          (Finset.single_le_sum (f := fun y => extra x y * nonDegPaths C k y)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))

lemma walk_to_chain {C : Type} [SmallCategory C] [FinCategory C] :
    ∀ (k : ℕ) (x : C), NonDegWalk C k x →
      ∃ f : Fin (k + 1) → C, f 0 = x ∧ ∀ i : Fin k, 0 < extra (f i.castSucc) (f i.succ)
  | 0, x, _ => ⟨fun _ => x, rfl, fun i => i.elim0⟩
  | k + 1, x, ⟨y, hxy, hy⟩ => by
      obtain ⟨g, hg0, hg⟩ := walk_to_chain k y hy
      refine ⟨Fin.cons x g, rfl, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simpa [hg0] using hxy
      · intro j
        simpa using hg j

lemma nonempty_hom_of_extra_pos {C : Type} [SmallCategory C] [FinCategory C]
    {x y : C} (h : 0 < extra x y) : Nonempty (x ⟶ y) := by
  have hcard : 0 < Fintype.card (x ⟶ y) := by
    rw [splitCard]
    omega
  exact Fintype.card_pos_iff.mp hcard

lemma ne_of_acyclic_extra_pos {C : Type} [SmallCategory C] [FinCategory C]
    (hA : IsAcyclic C) {x y : C} (h : 0 < extra x y) : x ≠ y := by
  rintro rfl
  have hsub := hA.1 x
  have hle : Fintype.card (x ⟶ x) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  unfold extra at h
  simp at h
  omega

lemma chain_hom {C : Type} [SmallCategory C] [FinCategory C] {k : ℕ}
    (f : Fin (k + 1) → C) (hf : ∀ i : Fin k, 0 < extra (f i.castSucc) (f i.succ)) :
    ∀ {a b : Fin (k + 1)}, a ≤ b → Nonempty (f a ⟶ f b) := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
      have : a = b := Fin.ext (by omega)
      subst this
      exact ⟨𝟙 _⟩
  | succ d ih =>
      have hlt : a.val + d < k := by omega
      let c : Fin (k + 1) := ⟨a.val + d, by omega⟩
      have h1 : Nonempty (f a ⟶ f c) := ih (b := c) (by change a.val ≤ a.val + d; omega) rfl
      have h2 : Nonempty (f c ⟶ f b) := by
        have hstep := nonempty_hom_of_extra_pos (hf ⟨a.val + d, hlt⟩)
        have hcb : (⟨a.val + d, hlt⟩ : Fin k).succ = b := Fin.ext (by simp; omega)
        simpa [c, hcb] using hstep
      exact ⟨h1.some ≫ h2.some⟩

lemma chain_injective_of_acyclic {C : Type} [SmallCategory C] [FinCategory C]
    (hA : IsAcyclic C) {k : ℕ}
    (f : Fin (k + 1) → C) (hf : ∀ i : Fin k, 0 < extra (f i.castSucc) (f i.succ)) :
    Function.Injective f := by
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this (a := b) (b := a) hab.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have ha : a.val < k := by omega
  let i : Fin k := ⟨a.val, ha⟩
  have hstep : 0 < extra (f a) (f i.succ) := by
    have : i.castSucc = a := Fin.ext rfl
    simpa [this] using hf i
  have h1 : Nonempty (f a ⟶ f i.succ) := nonempty_hom_of_extra_pos hstep
  have hle : i.succ ≤ b := by
    show a.val + 1 ≤ b.val
    exact hlt
  have h2 : Nonempty (f i.succ ⟶ f a) := by
    rw [hab]
    exact chain_hom f hf hle
  have heq : f a = f i.succ := hA.2 _ _ h1 h2
  exact ne_of_acyclic_extra_pos hA hstep heq

lemma nonDegChainCount_eq_zero_of_acyclic {C : Type} [SmallCategory C] [FinCategory C]
    (hA : IsAcyclic C) {k : ℕ} (hk : Fintype.card C ≤ k) :
    nonDegChainCount C k = 0 := by
  by_contra hne
  have hpos : 0 < nonDegChainCount C k := Nat.pos_of_ne_zero hne
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hw : NonDegWalk C k x := (nonDegPaths_pos_iff k x).mp (Nat.pos_of_ne_zero hx)
  obtain ⟨f, _, hf⟩ := walk_to_chain k x hw
  have hinj := chain_injective_of_acyclic hA f hf
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcard
  omega

lemma nonDegChainCount_pos_of_not_acyclic {D : Type} [SmallCategory D] [FinCategory D]
    (hNA : ¬ IsAcyclic D) (k : ℕ) : 0 < nonDegChainCount D k := by
  unfold IsAcyclic at hNA
  push Not at hNA
  by_cases h1 : ∀ x : D, Subsingleton (x ⟶ x)
  · obtain ⟨x, y, hxy, hyx, hne⟩ := hNA h1
    have hex1 : 0 < extra x y := by
      unfold extra
      rw [if_neg hne, Nat.sub_zero]
      exact Fintype.card_pos_iff.mpr hxy
    have hex2 : 0 < extra y x := by
      unfold extra
      rw [if_neg (Ne.symm hne), Nat.sub_zero]
      exact Fintype.card_pos_iff.mpr hyx
    have hwalk : ∀ m, NonDegWalk D m x ∧ NonDegWalk D m y := by
      intro m
      induction m with
      | zero => exact ⟨trivial, trivial⟩
      | succ m ih => exact ⟨⟨y, hex1, ih.2⟩, ⟨x, hex2, ih.1⟩⟩
    have hp : 0 < nonDegPaths D k x := (nonDegPaths_pos_iff k x).mpr (hwalk k).1
    unfold nonDegChainCount
    exact lt_of_lt_of_le hp (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  · push Not at h1
    obtain ⟨x, hx⟩ := h1
    have hcard : 2 ≤ Fintype.card (x ⟶ x) :=
      Fintype.one_lt_card_iff_nontrivial.mpr hx
    have hex : 0 < extra x x := by
      unfold extra
      simp
      omega
    have hwalk : ∀ m, NonDegWalk D m x := by
      intro m
      induction m with
      | zero => trivial
      | succ m ih => exact ⟨x, hex, ih⟩
    have hp : 0 < nonDegPaths D k x := (nonDegPaths_pos_iff k x).mpr (hwalk k)
    unfold nonDegChainCount
    exact lt_of_lt_of_le hp (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

lemma chainCount_eq_sum_choose_of_bound {C : Type} [SmallCategory C] [FinCategory C]
    {N : ℕ} (hN : ∀ k, N ≤ k → nonDegChainCount C k = 0) (m : ℕ) :
    chainCount C m = ∑ k ∈ Finset.range N, m.choose k * nonDegChainCount C k := by
  rw [chainCount_eq_sum_choose]
  by_cases hle : m + 1 ≤ N
  · rw [← Finset.sum_subset (Finset.range_mono hle)]
    intro k hk hkm
    rw [Finset.mem_range] at hk hkm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  · rw [Finset.sum_subset (Finset.range_mono (by omega : N ≤ m + 1))]
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    rw [hN k (by omega), mul_zero]

lemma choose_le_choose_of_half {m N : ℕ} (hN : 1 ≤ N) (hm : 2 * N ≤ m) :
    ∀ k < N, m.choose k ≤ m.choose (N - 1) := by
  have hstep : ∀ j, j + 1 < N → m.choose j ≤ m.choose (j + 1) := by
    intro j hj
    have hrec := Nat.choose_succ_right_eq m j
    have h1 : j + 1 ≤ m - j := by omega
    have hmul : (j + 1) * m.choose j ≤ (m - j) * m.choose j := Nat.mul_le_mul_right _ h1
    have h2 : (j + 1) * m.choose (j + 1) = m.choose j * (m - j) := by
      rw [mul_comm, hrec]
    nlinarith
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k ≤ N - 1 by omega)
  induction d generalizing k with
  | zero =>
      have : k = N - 1 := by omega
      subst this
      exact le_rfl
  | succ d ih =>
      have hlt : k + 1 < N := by omega
      exact le_trans (hstep k hlt) (ih (k + 1) hlt (by omega))

lemma acyclic_of_zeta_eq {C D : Type} [SmallCategory C] [FinCategory C]
    [SmallCategory D] [FinCategory D]
    (hA : IsAcyclic C) (hz : zeta C = zeta D) : IsAcyclic D := by
  set N := Fintype.card C
  by_cases hN0 : N = 0
  · have hC1 : chainCount C 1 = 0 := by
      have : IsEmpty C := Fintype.card_eq_zero_iff.mp hN0
      simp [chainCount]
    have hD1 : chainCount D 1 = 0 := (counts hz 0).symm.trans hC1
    have hD0 : Fintype.card D = 0 := Nat.eq_zero_of_le_zero (hD1 ▸ card_le_chainCount_one)
    have : IsEmpty D := Fintype.card_eq_zero_iff.mp hD0
    exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    by_contra hNA
    set M := ∑ k ∈ Finset.range N, nonDegChainCount C k
    set m := max (2 * N) (N * M + N)
    have hm2N : 2 * N ≤ m := le_max_left _ _
    have hmNM : N * M + N ≤ m := le_max_right _ _
    have hm1 : 1 ≤ m := by omega
    have hCm : chainCount C m ≤ M * m.choose (N - 1) := by
      rw [chainCount_eq_sum_choose_of_bound (fun k hk => nonDegChainCount_eq_zero_of_acyclic hA hk)]
      calc ∑ k ∈ Finset.range N, m.choose k * nonDegChainCount C k
          ≤ ∑ k ∈ Finset.range N, m.choose (N - 1) * nonDegChainCount C k := by
            apply Finset.sum_le_sum
            intro k hk
            exact Nat.mul_le_mul_right _ (choose_le_choose_of_half hN1 hm2N k (Finset.mem_range.mp hk))
        _ = m.choose (N - 1) * M := by rw [← Finset.mul_sum]
        _ = M * m.choose (N - 1) := mul_comm _ _
    have hDm : m.choose N ≤ chainCount D m := by
      rw [chainCount_eq_sum_choose]
      have hpos : 1 ≤ nonDegChainCount D N := nonDegChainCount_pos_of_not_acyclic hNA N
      have hmem : N ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      calc m.choose N ≤ m.choose N * nonDegChainCount D N :=
            Nat.le_mul_of_pos_right _ hpos
        _ ≤ ∑ k ∈ Finset.range (m + 1), m.choose k * nonDegChainCount D k :=
            Finset.single_le_sum (f := fun k => m.choose k * nonDegChainCount D k)
              (fun _ _ => Nat.zero_le _) hmem
    have heq : chainCount C m = chainCount D m := by
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hm']
      exact counts hz m'
    have hrec : m.choose N * N = m.choose (N - 1) * (m - (N - 1)) := by
      have h := Nat.choose_succ_right_eq m (N - 1)
      have hNs : N - 1 + 1 = N := Nat.sub_add_cancel hN1
      rw [hNs] at h
      exact h
    have hpos_ch : 0 < m.choose (N - 1) := Nat.choose_pos (by omega)
    have hgt : N * M < m - (N - 1) := by omega
    have hstrict : M * m.choose (N - 1) < m.choose N := by
      nlinarith
    omega

lemma choose_int_sum_zero_implies_zero :
    ∀ (K : ℕ) (d : ℕ → ℤ),
      (∀ m ≥ 1, ∑ k ∈ Finset.range K, (m.choose k : ℤ) * d k = 0) →
      ∀ k < K, d k = 0
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | K + 1, d, h, k, hk => by
      have hdiff : ∀ m ≥ 1, ∑ j ∈ Finset.range K, (m.choose j : ℤ) * d (j + 1) = 0 := by
        intro m hm
        have h1 := h (m + 1) (by omega)
        have h2 := h m hm
        have hsub :
            (∑ i ∈ Finset.range (K + 1), ((m + 1).choose i : ℤ) * d i) -
              (∑ i ∈ Finset.range (K + 1), (m.choose i : ℤ) * d i) = 0 := by
          rw [h1, h2, sub_self]
        rw [Finset.sum_range_succ' (f := fun i => ((m + 1).choose i : ℤ) * d i),
            Finset.sum_range_succ' (f := fun i => (m.choose i : ℤ) * d i)] at hsub
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at hsub
        have hsub2 :
            ∑ j ∈ Finset.range K, (((m + 1).choose (j + 1) : ℤ) * d (j + 1) -
              (m.choose (j + 1) : ℤ) * d (j + 1)) = 0 := by
          rw [Finset.sum_sub_distrib]
          linarith
        have hcongr :
            ∑ j ∈ Finset.range K, (((m + 1).choose (j + 1) : ℤ) * d (j + 1) -
              (m.choose (j + 1) : ℤ) * d (j + 1)) =
            ∑ j ∈ Finset.range K, (m.choose j : ℤ) * d (j + 1) := by
          apply Finset.sum_congr rfl
          intro j _
          have hp : ((m + 1).choose (j + 1) : ℤ) = (m.choose j : ℤ) + (m.choose (j + 1) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ m j
          rw [hp]
          ring
        rwa [hcongr] at hsub2
      have hsucc : ∀ j < K, d (j + 1) = 0 :=
        choose_int_sum_zero_implies_zero K (fun j => d (j + 1)) hdiff
      cases k with
      | zero =>
          have h1 := h 1 le_rfl
          rw [Finset.sum_range_succ'] at h1
          have hzero : ∑ j ∈ Finset.range K, ((1 : ℕ).choose (j + 1) : ℤ) * d (j + 1) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [hsucc j (Finset.mem_range.mp hj), mul_zero]
          simp [hzero] at h1
          exact h1
      | succ j =>
          exact hsucc j (Nat.lt_of_succ_lt_succ hk)

theorem acyclic_invariants {C D : Type} [SmallCategory C] [FinCategory C]
    [SmallCategory D] [FinCategory D]
    (hA : IsAcyclic C) (hz : zeta C = zeta D) :
    IsAcyclic D ∧ Fintype.card C = Fintype.card D ∧
      ∀ k : ℕ, nonDegChainCount C k = nonDegChainCount D k := by
  have hAD : IsAcyclic D := acyclic_of_zeta_eq hA hz
  set K := max (Fintype.card C) (Fintype.card D)
  have hC0 : ∀ k, K ≤ k → nonDegChainCount C k = 0 := fun k hk =>
    nonDegChainCount_eq_zero_of_acyclic hA (le_trans (le_max_left _ _) hk)
  have hD0 : ∀ k, K ≤ k → nonDegChainCount D k = 0 := fun k hk =>
    nonDegChainCount_eq_zero_of_acyclic hAD (le_trans (le_max_right _ _) hk)
  have hdiff : ∀ m ≥ 1, ∑ k ∈ Finset.range K,
      (m.choose k : ℤ) * ((nonDegChainCount C k : ℤ) - (nonDegChainCount D k : ℤ)) = 0 := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hcm := counts hz m'
    rw [chainCount_eq_sum_choose_of_bound hC0, chainCount_eq_sum_choose_of_bound hD0] at hcm
    have hcmZ : (∑ k ∈ Finset.range K, (Nat.choose (m' + 1) k : ℤ) * (nonDegChainCount C k : ℤ)) =
        (∑ k ∈ Finset.range K, (Nat.choose (m' + 1) k : ℤ) * (nonDegChainCount D k : ℤ)) := by
      exact_mod_cast hcm
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hlt : ∀ k < K, nonDegChainCount C k = nonDegChainCount D k := by
    intro k hk
    have h0 := choose_int_sum_zero_implies_zero K
      (fun k => (nonDegChainCount C k : ℤ) - (nonDegChainCount D k : ℤ)) hdiff k hk
    omega
  have hall : ∀ k : ℕ, nonDegChainCount C k = nonDegChainCount D k := by
    intro k
    by_cases hk : k < K
    · exact hlt k hk
    · rw [hC0 k (not_lt.mp hk), hD0 k (not_lt.mp hk)]
  refine ⟨hAD, ?_, hall⟩
  have h0 := hall 0
  rwa [nonDegChainCount_zero, nonDegChainCount_zero] at h0

end Acyclic

section LinearOrders

lemma linearPlusDiscrete_acyclic (n k : ℕ) : IsAcyclic (LinearPlusDiscrete n k) := by
  constructor
  · intro x
    change Subsingleton (ULift (PLift _))
    infer_instance
  · intro x y ⟨f⟩ ⟨g⟩
    have hf := f.down.down
    have hg := g.down.down
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x <;> cases y <;> simp at hf hg ⊢
    · exact le_antisymm hf hg
    · exact hf

lemma linearPlusDiscrete_card_hom (n k : ℕ) (x y : LinearPlusDiscrete n k) :
    Fintype.card (x ⟶ y) =
      match x.val, y.val with
      | .inl i, .inl j => if i ≤ j then 1 else 0
      | .inr a, .inr b => if a = b then 1 else 0
      | _, _ => 0 := by
  have hsub : Subsingleton (x ⟶ y) := by
    change Subsingleton (ULift (PLift _))
    infer_instance
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  cases x with
  | inl i =>
      cases y with
      | inl j =>
          dsimp only
          by_cases hij : i ≤ j
          · rw [if_pos hij]
            exact Fintype.card_eq_one_iff.mpr ⟨⟨⟨hij⟩⟩, fun _ => Subsingleton.elim _ _⟩
          · rw [if_neg hij]
            have : IsEmpty (LinearPlusDiscrete.mk (n := n) (k := k) (.inl i) ⟶
                LinearPlusDiscrete.mk (n := n) (k := k) (.inl j)) :=
              ⟨fun f => hij f.down.down⟩
            exact Fintype.card_eq_zero
      | inr b =>
          dsimp only
          have : IsEmpty (LinearPlusDiscrete.mk (n := n) (k := k) (.inl i) ⟶
              LinearPlusDiscrete.mk (n := n) (k := k) (.inr b)) :=
            ⟨fun f => f.down.down⟩
          exact Fintype.card_eq_zero
  | inr a =>
      cases y with
      | inl j =>
          dsimp only
          have : IsEmpty (LinearPlusDiscrete.mk (n := n) (k := k) (.inr a) ⟶
              LinearPlusDiscrete.mk (n := n) (k := k) (.inl j)) :=
            ⟨fun f => f.down.down⟩
          exact Fintype.card_eq_zero
      | inr b =>
          dsimp only
          by_cases hab : a = b
          · rw [if_pos hab]
            exact Fintype.card_eq_one_iff.mpr ⟨⟨⟨hab⟩⟩, fun _ => Subsingleton.elim _ _⟩
          · rw [if_neg hab]
            have : IsEmpty (LinearPlusDiscrete.mk (n := n) (k := k) (.inr a) ⟶
                LinearPlusDiscrete.mk (n := n) (k := k) (.inr b)) :=
              ⟨fun f => hab f.down.down⟩
            exact Fintype.card_eq_zero

lemma linearPlusDiscrete_extra (n k : ℕ) (x y : LinearPlusDiscrete n k) :
    extra x y =
      match x.val, y.val with
      | .inl i, .inl j => if i < j then 1 else 0
      | _, _ => 0 := by
  unfold extra
  rw [linearPlusDiscrete_card_hom]
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  cases x with
  | inl i =>
      cases y with
      | inl j =>
          dsimp only
          by_cases hij : i = j
          · subst hij; simp
          · have hne : LinearPlusDiscrete.mk (n := n) (k := k) (.inl i) ≠
                LinearPlusDiscrete.mk (.inl j) := fun h => hij (Sum.inl.inj (congrArg LinearPlusDiscrete.val h))
            rw [if_neg hne, Nat.sub_zero]
            by_cases hlt : i < j
            · rw [if_pos (le_of_lt hlt), if_pos hlt]
            · rw [if_neg (fun h => hlt (lt_of_le_of_ne h hij)), if_neg hlt]
      | inr b =>
          dsimp only
          have hne : LinearPlusDiscrete.mk (n := n) (k := k) (.inl i) ≠
              LinearPlusDiscrete.mk (.inr b) := fun h => by
            have := congrArg LinearPlusDiscrete.val h
            simp at this
          rw [if_neg hne]
  | inr a =>
      cases y with
      | inl j =>
          dsimp only
          have hne : LinearPlusDiscrete.mk (n := n) (k := k) (.inr a) ≠
              LinearPlusDiscrete.mk (.inl j) := fun h => by
            have := congrArg LinearPlusDiscrete.val h
            simp at this
          rw [if_neg hne]
      | inr b =>
          dsimp only
          by_cases hab : a = b
          · subst hab; simp
          · have hne : LinearPlusDiscrete.mk (n := n) (k := k) (.inr a) ≠
                LinearPlusDiscrete.mk (.inr b) := fun h => hab (Sum.inr.inj (congrArg LinearPlusDiscrete.val h))
            rw [if_neg hab, if_neg hne]

lemma linearPlusDiscrete_nonDegChainCount_one (n k : ℕ) :
    nonDegChainCount (LinearPlusDiscrete n k) 1 =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
  rw [nonDegChainCount_one]
  let e : LinearPlusDiscrete n k ≃ Fin n ⊕ Fin k :=
    { toFun := LinearPlusDiscrete.val
      invFun := LinearPlusDiscrete.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp_rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, linearPlusDiscrete_extra]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp [e]

lemma linearPlusDiscrete_walk (n k : ℕ) :
    ∀ (d : ℕ) (i : Fin n), i.val + d < n →
      NonDegWalk (LinearPlusDiscrete n k) d ⟨.inl i⟩
  | 0, _, _ => trivial
  | d + 1, i, hi => by
      let j : Fin n := ⟨i.val + 1, by omega⟩
      refine ⟨⟨.inl j⟩, ?_, linearPlusDiscrete_walk n k d j (by simp [j]; omega)⟩
      rw [linearPlusDiscrete_extra]
      have hlt : i < j := by show i.val < i.val + 1; omega
      simp [hlt]

lemma sum_eq_card_subset_forces {α : Type} [Fintype α] [DecidableEq α]
    (g : α → ℕ) (S : Finset α)
    (h1 : ∀ a ∈ S, 1 ≤ g a) (hsum : ∑ a : α, g a = S.card) :
    ∀ a : α, g a = if a ∈ S then 1 else 0 := by
  have hsplit : ∑ a : α, g a = (∑ a ∈ S, g a) + ∑ a ∈ Finset.univ \ S, g a := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hge : S.card ≤ ∑ a ∈ S, g a := by
    calc S.card = ∑ _a ∈ S, 1 := by simp
      _ ≤ ∑ a ∈ S, g a := Finset.sum_le_sum h1
  have hS_eq : ∑ a ∈ S, g a = S.card := by omega
  have hcomp_zero : ∑ a ∈ Finset.univ \ S, g a = 0 := by omega
  intro a
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    have hle : g a ≤ 1 := by
      have her := Finset.add_sum_erase S g ha
      have hrest : (S.erase a).card ≤ ∑ b ∈ S.erase a, g b := by
        calc (S.erase a).card = ∑ _b ∈ S.erase a, 1 := by simp
          _ ≤ ∑ b ∈ S.erase a, g b := Finset.sum_le_sum fun b hb => h1 b (Finset.mem_of_mem_erase hb)
      have hcard_er : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
      omega
    have := h1 a ha
    omega
  · rw [if_neg ha]
    exact (Finset.sum_eq_zero_iff.mp hcomp_zero) a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)

theorem linearPlusDiscrete_determined (n k : ℕ) : determined (LinearPlusDiscrete n k) := by
  intro D _ _ hz
  obtain ⟨hAD, hcard, hnd⟩ := acyclic_invariants (linearPlusDiscrete_acyclic n k) hz
  have hcardD : Fintype.card D = n + k := by
    rw [← hcard]
    let e : LinearPlusDiscrete n k ≃ Fin n ⊕ Fin k :=
      { toFun := LinearPlusDiscrete.val
        invFun := LinearPlusDiscrete.mk
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  by_cases hn : n ≤ 1
  · have hnd1 : nonDegChainCount D 1 = 0 := by
      rw [← hnd 1, linearPlusDiscrete_nonDegChainCount_one]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      omega
    have hexD : ∀ x y : D, extra x y = 0 := by
      rw [nonDegChainCount_one] at hnd1
      intro x y
      have hx := (Finset.sum_eq_zero_iff.mp hnd1) x (Finset.mem_univ x)
      exact (Finset.sum_eq_zero_iff.mp hx) y (Finset.mem_univ y)
    have hexL : ∀ x y : LinearPlusDiscrete n k, extra x y = 0 := by
      intro x y
      rw [linearPlusDiscrete_extra]
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      cases x <;> cases y <;> simp
      omega
    let e : LinearPlusDiscrete n k ≃ D := Fintype.equivOfCardEq hcard
    have hhom (x y : LinearPlusDiscrete n k) :
        Fintype.card (x ⟶ y) = Fintype.card (e x ⟶ e y) := by
      rw [splitCard, splitCard, hexL, hexD]
      simp
    have hthin (x y : D) : Subsingleton (x ⟶ y) := by
      apply Fintype.card_le_one_iff_subsingleton.mp
      rw [splitCard, hexD]
      split_ifs <;> omega
    let F : LinearPlusDiscrete n k ⥤ D :=
      { obj := e
        map := fun {x y} => Fintype.equivOfCardEq (hhom x y)
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    exact ⟨F, e.bijective, fun x y => (Fintype.equivOfCardEq (hhom x y)).bijective⟩
  · have hn2 : 2 ≤ n := by omega
    have hwalk : NonDegWalk (LinearPlusDiscrete n k) (n - 1) ⟨.inl ⟨0, by omega⟩⟩ :=
      linearPlusDiscrete_walk n k (n - 1) ⟨0, by omega⟩ (by simp; omega)
    have hposL : 0 < nonDegChainCount (LinearPlusDiscrete n k) (n - 1) := by
      have hp := (nonDegPaths_pos_iff (n - 1)
        (LinearPlusDiscrete.mk (n := n) (k := k) (.inl ⟨0, by omega⟩))).mpr hwalk
      unfold nonDegChainCount
      exact lt_of_lt_of_le hp (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have hposD : 0 < nonDegChainCount D (n - 1) := by rwa [← hnd (n - 1)]
    obtain ⟨x0, _, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hposD)
    have hwD : NonDegWalk D (n - 1) x0 := (nonDegPaths_pos_iff (n - 1) x0).mp (Nat.pos_of_ne_zero hx0)
    obtain ⟨f0, _, hf0⟩ := walk_to_chain (n - 1) x0 hwD
    have hns : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    let f : Fin n → D := fun i => f0 (i.cast hns.symm)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h0 := chain_injective_of_acyclic hAD f0 hf0 hij
      exact Fin.ext (by simpa using congrArg Fin.val h0)
    have hf_extra : ∀ i j : Fin n, i < j → 0 < extra (f i) (f j) := by
      intro i j hij
      have hne : f i ≠ f j := hf_inj.ne (ne_of_lt hij)
      have hhom : Nonempty (f i ⟶ f j) :=
        chain_hom f0 hf0 (show i.cast hns.symm ≤ j.cast hns.symm from hij.le)
      unfold extra
      rw [if_neg hne, Nat.sub_zero]
      exact Fintype.card_pos_iff.mpr hhom
    let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
    let S : Finset (D × D) := P.image fun p => (f p.1, f p.2)
    have hS_card : S.card = P.card := by
      apply Finset.card_image_of_injective
      intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (hf_inj hpq.1) (hf_inj hpq.2)
    have hsumD : ∑ p : D × D, extra p.1 p.2 = S.card := by
      rw [Fintype.sum_prod_type, ← nonDegChainCount_one, ← hnd 1,
          linearPlusDiscrete_nonDegChainCount_one, hS_card]
    have hS_pos : ∀ p ∈ S, 1 ≤ extra p.1 p.2 := by
      intro p hp
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp
      exact hf_extra i j (Finset.mem_filter.mp hij).2
    have hexD : ∀ p : D × D, extra p.1 p.2 = if p ∈ S then 1 else 0 :=
      sum_eq_card_subset_forces (fun p => extra p.1 p.2) S hS_pos hsumD
    let img : Finset D := Finset.univ.image f
    let comp : Finset D := Finset.univ \ img
    have himg_card : img.card = n := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hcomp_card : comp.card = k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardD, himg_card]
      omega
    let eComp : Fin k ≃ {d : D // d ∈ comp} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcomp_card])
    let eFun : LinearPlusDiscrete n k → D := fun x =>
      match x.val with
      | .inl i => f i
      | .inr a => (eComp a).val
    have heInj : Function.Injective eFun := by
      intro x y hxy
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      cases x with
      | inl i =>
          cases y with
          | inl j =>
              exact congrArg LinearPlusDiscrete.mk (congrArg Sum.inl (hf_inj hxy))
          | inr b =>
              exfalso
              dsimp only [eFun] at hxy
              have hmem : (eComp b).val ∈ comp := (eComp b).property
              have him : (eComp b).val ∈ img := by
                rw [← hxy]
                exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
              exact (Finset.mem_sdiff.mp hmem).2 him
      | inr a =>
          cases y with
          | inl j =>
              exfalso
              dsimp only [eFun] at hxy
              have hmem : (eComp a).val ∈ comp := (eComp a).property
              have him : (eComp a).val ∈ img := by
                rw [hxy]
                exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
              exact (Finset.mem_sdiff.mp hmem).2 him
          | inr b =>
              have : eComp a = eComp b := Subtype.ext hxy
              exact congrArg LinearPlusDiscrete.mk (congrArg Sum.inr (eComp.injective this))
    have heBij : Function.Bijective eFun :=
      (Fintype.bijective_iff_injective_and_card eFun).mpr ⟨heInj, hcard⟩
    have hmemS (x y : LinearPlusDiscrete n k) :
        (eFun x, eFun y) ∈ S ↔
          match x.val, y.val with
          | .inl i, .inl j => i < j
          | _, _ => False := by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      cases x with
      | inl i =>
          cases y with
          | inl j =>
              simp only [eFun, S, P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨i', j'⟩, hij', hi', hj'⟩
                rw [← hf_inj hi', ← hf_inj hj']
                exact hij'
              · intro hij
                exact ⟨(i, j), hij, rfl, rfl⟩
          | inr b =>
              simp only [eFun, S, P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Prod.mk.injEq, iff_false, not_exists, not_and]
              intro p _ _ h2
              have hmem := (Finset.mem_sdiff.mp (eComp b).property).2
              exact hmem (Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, h2⟩)
      | inr a =>
          cases y with
          | inl j =>
              simp only [eFun, S, P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Prod.mk.injEq, iff_false, not_exists, not_and]
              intro p _ h1 _
              have hmem := (Finset.mem_sdiff.mp (eComp a).property).2
              exact hmem (Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, h1⟩)
          | inr b =>
              simp only [eFun, S, P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Prod.mk.injEq, iff_false, not_exists, not_and]
              intro p _ h1 _
              have hmem := (Finset.mem_sdiff.mp (eComp a).property).2
              exact hmem (Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, h1⟩)
    have hhom (x y : LinearPlusDiscrete n k) :
        Fintype.card (x ⟶ y) = Fintype.card (eFun x ⟶ eFun y) := by
      rw [splitCard x y, splitCard (eFun x) (eFun y)]
      have heq_iff : (x = y) ↔ (eFun x = eFun y) := heInj.eq_iff.symm
      rw [hexD (eFun x, eFun y), linearPlusDiscrete_extra]
      simp only [heq_iff, hmemS]
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      cases x <;> cases y <;> simp
    have hthin (x y : D) : Subsingleton (x ⟶ y) := by
      apply Fintype.card_le_one_iff_subsingleton.mp
      rw [splitCard, hexD (x, y)]
      by_cases hxy : x = y
      · subst hxy
        have hnot : (x, x) ∉ S := by
          intro hmem
          obtain ⟨⟨i, j⟩, hij, hpair⟩ := Finset.mem_image.mp hmem
          simp only [Prod.mk.injEq] at hpair
          have hlt := (Finset.mem_filter.mp hij).2
          have := hf_inj (hpair.1.trans hpair.2.symm)
          exact ne_of_lt hlt this
        simp [hnot]
      · simp only [if_neg hxy, zero_add]
        split_ifs <;> omega
    let F : LinearPlusDiscrete n k ⥤ D :=
      { obj := eFun
        map := fun {x y} => Fintype.equivOfCardEq (hhom x y)
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    exact ⟨F, heBij, fun x y => (Fintype.equivOfCardEq (hhom x y)).bijective⟩

lemma isoCat_fin_linearPlusDiscrete (n : ℕ) :
    S_mo_247177_c3.IsoCat (Fin n) (LinearPlusDiscrete n 0) := by
  let e : Fin n ≃ LinearPlusDiscrete n 0 :=
    { toFun := fun i => ⟨.inl i⟩
      invFun := fun x => match x.val with | .inl i => i | .inr a => a.elim0
      left_inv := fun _ => rfl
      right_inv := fun ⟨x⟩ => by cases x with | inl i => rfl | inr a => exact a.elim0 }
  let F : Fin n ⥤ LinearPlusDiscrete n 0 :=
    { obj := e
      map := fun {i j} f => ⟨⟨f.down.down⟩⟩
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  refine ⟨F, e.bijective, fun i j => ?_⟩
  constructor
  · intro f g _
    exact Subsingleton.elim _ _
  · intro g
    exact ⟨⟨⟨g.down.down⟩⟩, Subsingleton.elim _ _⟩

theorem fin_determined (n : ℕ) : determined (Fin n) := by
  intro D _ _ hz
  have h1 := isoCat_fin_linearPlusDiscrete n
  have hz' : zeta (LinearPlusDiscrete n 0) = zeta D := (isoCat_zeta_eq h1).symm.trans hz
  exact isoCat_trans h1 (linearPlusDiscrete_determined n 0 D hz')

end LinearOrders

section KroneckerSection

lemma kronecker_acyclic (r : ℕ) : IsAcyclic (Kronecker r) := by
  constructor
  · rintro ⟨x⟩
    change Subsingleton (KroneckerHom r x x)
    cases x <;> exact inferInstance
  · rintro ⟨x⟩ ⟨y⟩ ⟨f⟩ ⟨g⟩
    cases x <;> cases y
    · rfl
    · exact g.elim
    · exact f.elim
    · rfl

lemma kronecker_nonDegChainCount_one (r : ℕ) : nonDegChainCount (Kronecker r) 1 = r := by
  rw [nonDegChainCount_one]
  let e : Kronecker r ≃ Bool :=
    { toFun := Kronecker.val
      invFun := Kronecker.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
  have hff : extra (Kronecker.mk (r := r) false) ⟨false⟩ = 0 := by
    unfold extra; rw [if_pos rfl]; change Fintype.card Unit - 1 = 0; simp
  have htt : extra (Kronecker.mk (r := r) true) ⟨true⟩ = 0 := by
    unfold extra; rw [if_pos rfl]; change Fintype.card Unit - 1 = 0; simp
  have htf : extra (Kronecker.mk (r := r) true) ⟨false⟩ = 0 := by
    unfold extra
    have hne : Kronecker.mk (r := r) true ≠ ⟨false⟩ := by intro h; cases h
    rw [if_neg hne, Nat.sub_zero]
    change Fintype.card Empty = 0; simp
  have hft : extra (Kronecker.mk (r := r) false) ⟨true⟩ = r := by
    unfold extra
    have hne : Kronecker.mk (r := r) false ≠ ⟨true⟩ := by intro h; cases h
    rw [if_neg hne, Nat.sub_zero]
    change Fintype.card (Fin r) = r; simp
  simp [e, hff, htt, htf, hft]

theorem kronecker_determined (r : ℕ) : determined (Kronecker r) := by
  intro D _ _ hz
  obtain ⟨hAD, hcard, hnd⟩ := acyclic_invariants (kronecker_acyclic r) hz
  have hcardD : Fintype.card D = 2 := by
    rw [← hcard]
    let e : Kronecker r ≃ Bool :=
      { toFun := Kronecker.val
        invFun := Kronecker.mk
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_bool]
  have hnd1 : nonDegChainCount D 1 = r := by
    rw [← hnd 1, kronecker_nonDegChainCount_one]
  let e0 : Bool ≃ D := Fintype.equivOfCardEq (by rw [Fintype.card_bool, hcardD])
  have hsum : extra (e0 false) (e0 true) + extra (e0 true) (e0 false) = r := by
    rw [nonDegChainCount_one] at hnd1
    rw [← Equiv.sum_comp e0] at hnd1
    simp_rw [← Equiv.sum_comp e0, Fintype.sum_bool] at hnd1
    have h1 : extra (e0 false) (e0 false) = 0 := by
      have hsub := hAD.1 (e0 false)
      have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
      unfold extra; simp; omega
    have h2 : extra (e0 true) (e0 true) = 0 := by
      have hsub := hAD.1 (e0 true)
      have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
      unfold extra; simp; omega
    omega
  have hdir : ∃ e : Bool ≃ D, extra (e false) (e true) = r ∧ extra (e true) (e false) = 0 := by
    by_cases htf : extra (e0 true) (e0 false) = 0
    · exact ⟨e0, by omega, htf⟩
    · have hft : extra (e0 false) (e0 true) = 0 := by
        by_contra hft
        have h1 := nonempty_hom_of_extra_pos (Nat.pos_of_ne_zero hft)
        have h2 := nonempty_hom_of_extra_pos (Nat.pos_of_ne_zero htf)
        have heq := hAD.2 _ _ h1 h2
        exact Bool.false_ne_true (e0.injective heq)
      let bNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
      refine ⟨bNot.trans e0, ?_, ?_⟩ <;> simp [bNot] <;> omega
  obtain ⟨e, heft, hetf⟩ := hdir
  set u := e false
  set v := e true
  have huv : u ≠ v := e.injective.ne Bool.false_ne_true
  have hcard_uv : Fintype.card (u ⟶ v) = r := by
    rw [splitCard, if_neg huv, zero_add, heft]
  have hcard_vu : Fintype.card (v ⟶ u) = 0 := by
    rw [splitCard, if_neg (Ne.symm huv), zero_add, hetf]
  have : IsEmpty (v ⟶ u) := Fintype.card_eq_zero_iff.mp hcard_vu
  have : Subsingleton (u ⟶ u) := hAD.1 u
  have : Subsingleton (v ⟶ v) := hAD.1 v
  let φ : Fin r ≃ (u ⟶ v) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_uv])
  let mapFn : ∀ {x y : Kronecker r}, (x ⟶ y) → (e x.val ⟶ e y.val) := fun {x y} f =>
    match x, y, f with
    | ⟨false⟩, ⟨false⟩, _ => 𝟙 u
    | ⟨true⟩, ⟨true⟩, _ => 𝟙 v
    | ⟨false⟩, ⟨true⟩, f => φ f
    | ⟨true⟩, ⟨false⟩, f => f.elim
  let F : Kronecker r ⥤ D :=
    { obj := fun x => e x.val
      map := fun {x y} f => mapFn f
      map_id := fun ⟨x⟩ => by cases x <;> rfl
      map_comp := fun {x y z} f g => by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
        cases x <;> cases y <;> cases z
        · exact Subsingleton.elim _ _
        · exact (Category.id_comp _).symm
        · exact g.elim
        · exact (Category.comp_id _).symm
        · exact f.elim
        · exact f.elim
        · exact g.elim
        · exact Subsingleton.elim _ _ }
  refine ⟨F, ?_, ?_⟩
  · have hval : Function.Bijective (Kronecker.val (r := r)) :=
      ⟨fun ⟨a⟩ ⟨b⟩ h => by simp at h; rw [h], fun b => ⟨⟨b⟩, rfl⟩⟩
    exact e.bijective.comp hval
  · intro ⟨x⟩ ⟨y⟩
    cases x <;> cases y
    · constructor
      · intro a b _; change Unit at a b; cases a; cases b; rfl
      · intro g; exact ⟨(), Subsingleton.elim _ _⟩
    · exact φ.bijective
    · constructor
      · intro a; exact a.elim
      · intro g; exact isEmptyElim g
    · constructor
      · intro a b _; change Unit at a b; cases a; cases b; rfl
      · intro g; exact ⟨(), Subsingleton.elim _ _⟩

end KroneckerSection

section SplitIdempotentSection

lemma splitIdempotent_sum (f : SplitIdempotent → ℕ) :
    ∑ x : SplitIdempotent, f x = f .retract + f .carrier := by
  have huniv : (Finset.univ : Finset SplitIdempotent) = {.retract, .carrier} := by
    ext x
    cases x <;> simp
  rw [huniv, Finset.sum_pair (by decide)]

lemma splitIdempotent_cards :
    Fintype.card (SplitIdempotent.retract ⟶ SplitIdempotent.retract) = 1 ∧
    Fintype.card (SplitIdempotent.retract ⟶ SplitIdempotent.carrier) = 1 ∧
    Fintype.card (SplitIdempotent.carrier ⟶ SplitIdempotent.retract) = 1 ∧
    Fintype.card (SplitIdempotent.carrier ⟶ SplitIdempotent.carrier) = 2 := by
  exact ⟨Fintype.card_unit, Fintype.card_unit, Fintype.card_unit, Fintype.card_bool⟩

lemma splitIdempotent_counts :
    chainCount SplitIdempotent 1 = 5 ∧
    chainCount SplitIdempotent 2 = 13 ∧
    chainCount SplitIdempotent 3 = 34 := by
  obtain ⟨c1, c2, c3, c4⟩ := splitIdempotent_cards
  have p1r : paths SplitIdempotent 1 .retract = 2 := by
    rw [paths, splitIdempotent_sum]; simp only [paths, mul_one, c1, c2]
  have p1c : paths SplitIdempotent 1 .carrier = 3 := by
    rw [paths, splitIdempotent_sum]; simp only [paths, mul_one, c3, c4]
  have p2r : paths SplitIdempotent 2 .retract = 5 := by
    rw [paths, splitIdempotent_sum, c1, c2, p1r, p1c]
  have p2c : paths SplitIdempotent 2 .carrier = 8 := by
    rw [paths, splitIdempotent_sum, c3, c4, p1r, p1c]
  have p3r : paths SplitIdempotent 3 .retract = 13 := by
    rw [paths, splitIdempotent_sum, c1, c2, p2r, p2c]
  have p3c : paths SplitIdempotent 3 .carrier = 21 := by
    rw [paths, splitIdempotent_sum, c3, c4, p2r, p2c]
  refine ⟨?_, ?_, ?_⟩
  · simp [chainCount, splitIdempotent_sum, p1r, p1c]
  · simp [chainCount, splitIdempotent_sum, p2r, p2c]
  · simp [chainCount, splitIdempotent_sum, p3r, p3c]

lemma chainCount_two_eq_sum_col_row {D : Type} [SmallCategory D] [FinCategory D] :
    chainCount D 2 =
      ∑ y : D, (∑ x : D, Fintype.card (x ⟶ y)) * (∑ z : D, Fintype.card (y ⟶ z)) := by
  unfold chainCount
  simp only [paths, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]

lemma sum_mul_le_mul_sum {α : Type} [Fintype α] (u v : α → ℕ) :
    ∑ x : α, u x * v x ≤ (∑ x : α, u x) * (∑ x : α, v x) := by
  calc ∑ x : α, u x * v x
      ≤ ∑ x : α, u x * (∑ y : α, v y) := by
        apply Finset.sum_le_sum
        intro x _
        exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
    _ = (∑ x : α, u x) * (∑ y : α, v y) := by rw [← Finset.sum_mul]

lemma two_by_two_diophantine (a b c d : ℕ)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (h1 : a + b + c + d = 5)
    (h2 : (a + b) * (a + c) + (c + d) * (b + d) = 13)
    (h3 : (a + c) * (a * (a + b) + b * (c + d)) +
          (b + d) * (c * (a + b) + d * (c + d)) = 34) :
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1) := by
  have ha4 : a ≤ 4 := by omega
  have hb4 : b ≤ 3 := by omega
  have hc4 : c ≤ 3 := by omega
  have hd4 : d ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem splitIdempotent_determined : determined SplitIdempotent := by
  intro D _ _ hz
  obtain ⟨hc1, hc2, hc3⟩ := splitIdempotent_counts
  have h1 : chainCount D 1 = 5 := (counts hz 0).symm.trans hc1
  have h2 : chainCount D 2 = 13 := (counts hz 1).symm.trans hc2
  have h3 : chainCount D 3 = 34 := (counts hz 2).symm.trans hc3
  have hcard_le : Fintype.card D ≤ 5 := h1 ▸ card_le_chainCount_one
  have hcard_ne0 : Fintype.card D ≠ 0 := by
    intro h0
    have : IsEmpty D := Fintype.card_eq_zero_iff.mp h0
    simp [chainCount] at h1
  have hcard_ne1 : Fintype.card D ≠ 1 := by
    intro h1c
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp h1c
    have hsum1 : ∀ f : D → ℕ, ∑ y : D, f y = f x := by
      intro f
      have huniv : (Finset.univ : Finset D) = {x} := by
        ext y; simp [hx y]
      rw [huniv, Finset.sum_singleton]
    have hxx : Fintype.card (x ⟶ x) = 5 := by
      simpa [chainCount, paths, hsum1] using h1
    have h2' : chainCount D 2 = 25 := by
      rw [chainCount_two_eq_sum_col_row]
      simp [hsum1, hxx]
    omega
  have hcard_le2 : Fintype.card D ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ Fintype.card D := by omega
    let r : D → ℕ := fun y => ∑ z : D, Fintype.card (y ⟶ z)
    let c : D → ℕ := fun y => ∑ x : D, Fintype.card (x ⟶ y)
    have hr1 : ∀ y : D, 1 ≤ r y := fun y => by
      have : 1 ≤ Fintype.card (y ⟶ y) := Fintype.card_pos_iff.mpr ⟨𝟙 y⟩
      exact le_trans this (Finset.single_le_sum (f := fun z => Fintype.card (y ⟶ z))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
    have hc1' : ∀ y : D, 1 ≤ c y := fun y => by
      have : 1 ≤ Fintype.card (y ⟶ y) := Fintype.card_pos_iff.mpr ⟨𝟙 y⟩
      exact le_trans this (Finset.single_le_sum (f := fun x => Fintype.card (x ⟶ y))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
    have hsr : ∑ y : D, r y = 5 := by
      simpa [chainCount, paths, r] using h1
    have hsc : ∑ y : D, c y = 5 := by
      rw [← hsr]
      exact Finset.sum_comm
    let u : D → ℕ := fun y => c y - 1
    let v : D → ℕ := fun y => r y - 1
    have hsu : ∑ y : D, u y = 5 - Fintype.card D := by
      have hadd : (∑ y : D, u y) + Fintype.card D = ∑ y : D, c y := by
        calc (∑ y : D, u y) + Fintype.card D
            = ∑ y : D, (u y + 1) := by rw [Finset.sum_add_distrib]; simp
          _ = ∑ y : D, c y := Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hc1' y)
      omega
    have hsv : ∑ y : D, v y = 5 - Fintype.card D := by
      have hadd : (∑ y : D, v y) + Fintype.card D = ∑ y : D, r y := by
        calc (∑ y : D, v y) + Fintype.card D
            = ∑ y : D, (v y + 1) := by rw [Finset.sum_add_distrib]; simp
          _ = ∑ y : D, r y := Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hr1 y)
      omega
    have h2exp : chainCount D 2 = Fintype.card D + (∑ y : D, u y) + (∑ y : D, v y) +
        ∑ y : D, u y * v y := by
      rw [chainCount_two_eq_sum_col_row]
      change ∑ y : D, c y * r y = _
      have hterm : ∀ y : D, c y * r y = 1 + u y + v y + u y * v y := by
        intro y
        have hcy : c y = u y + 1 := (Nat.sub_add_cancel (hc1' y)).symm
        have hry : r y = v y + 1 := (Nat.sub_add_cancel (hr1 y)).symm
        rw [hcy, hry]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hbound := sum_mul_le_mul_sum u v
    rw [hsu, hsv] at hbound h2exp
    rw [h2] at h2exp
    have h5d : 5 - Fintype.card D ≤ 2 := by omega
    have hsq : (5 - Fintype.card D) * (5 - Fintype.card D) ≤ 4 := Nat.mul_le_mul h5d h5d
    omega
  have hcardD : Fintype.card D = 2 := by omega
  let e0 : Bool ≃ D := Fintype.equivOfCardEq (by rw [Fintype.card_bool, hcardD])
  set p := e0 false
  set q := e0 true
  set a := Fintype.card (p ⟶ p)
  set b := Fintype.card (p ⟶ q)
  set c := Fintype.card (q ⟶ p)
  set d := Fintype.card (q ⟶ q)
  have ha : 1 ≤ a := Fintype.card_pos_iff.mpr ⟨𝟙 p⟩
  have hd : 1 ≤ d := Fintype.card_pos_iff.mpr ⟨𝟙 q⟩
  have hsumD : ∀ f : D → ℕ, ∑ y : D, f y = f p + f q := by
    intro f
    rw [← Equiv.sum_comp e0, Fintype.sum_bool]
    exact add_comm _ _
  have hp1p : paths D 1 p = a + b := by
    rw [paths, hsumD]; simp only [paths, mul_one]; rfl
  have hp1q : paths D 1 q = c + d := by
    rw [paths, hsumD]; simp only [paths, mul_one]; rfl
  have hp2p : paths D 2 p = a * (a + b) + b * (c + d) := by
    rw [paths, hsumD, hp1p, hp1q]
  have hp2q : paths D 2 q = c * (a + b) + d * (c + d) := by
    rw [paths, hsumD, hp1p, hp1q]
  have heq1 : a + b + c + d = 5 := by
    have : chainCount D 1 = (a + b) + (c + d) := by rw [chainCount, hsumD, hp1p, hp1q]
    omega
  have heq2 : (a + b) * (a + c) + (c + d) * (b + d) = 13 := by
    have : chainCount D 2 = (a + c) * (a + b) + (b + d) * (c + d) := by
      rw [chainCount_two_eq_sum_col_row, hsumD]
      simp only [hsumD]
      rfl
    linarith
  have heq3 : (a + c) * (a * (a + b) + b * (c + d)) +
      (b + d) * (c * (a + b) + d * (c + d)) = 34 := by
    have hp3p : paths D 3 p = a * paths D 2 p + b * paths D 2 q := by rw [paths, hsumD]
    have hp3q : paths D 3 q = c * paths D 2 p + d * paths D 2 q := by rw [paths, hsumD]
    have h3' : chainCount D 3 = (a * paths D 2 p + b * paths D 2 q) +
        (c * paths D 2 p + d * paths D 2 q) := by
      rw [chainCount, hsumD, hp3p, hp3q]
    rw [hp2p, hp2q] at h3'
    linarith
  have hcases := two_by_two_diophantine a b c d ha hd heq1 heq2 heq3
  have hexists : ∃ (e : SplitIdempotent ≃ D),
      Fintype.card (e .retract ⟶ e .retract) = 1 ∧
      Fintype.card (e .retract ⟶ e .carrier) = 1 ∧
      Fintype.card (e .carrier ⟶ e .retract) = 1 ∧
      Fintype.card (e .carrier ⟶ e .carrier) = 2 := by
    let eB : SplitIdempotent ≃ Bool :=
      { toFun := fun | .retract => false | .carrier => true
        invFun := fun b => if b then .carrier else .retract
        left_inv := fun x => by cases x <;> rfl
        right_inv := fun b => by cases b <;> rfl }
    let bNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    rcases hcases with ⟨ha1, hb1, hc1', hd2⟩ | ⟨ha2, hb1, hc1', hd1⟩
    · exact ⟨eB.trans e0, ha1, hb1, hc1', hd2⟩
    · exact ⟨(eB.trans bNot).trans e0, hd1, hc1', hb1, ha2⟩
  obtain ⟨e, hrr, hrc, hcr, hcc⟩ := hexists
  set u := e .retract
  set v := e .carrier
  have : Subsingleton (u ⟶ u) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have : Subsingleton (u ⟶ v) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have : Subsingleton (v ⟶ u) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hs_ne : Nonempty (u ⟶ v) := Fintype.card_pos_iff.mp (by omega)
  have hr_ne : Nonempty (v ⟶ u) := Fintype.card_pos_iff.mp (by omega)
  let s : u ⟶ v := hs_ne.some
  let r : v ⟶ u := hr_ne.some
  have hsr : s ≫ r = 𝟙 u := Subsingleton.elim _ _
  let idem : v ⟶ v := r ≫ s
  have hidem_ne : idem ≠ 𝟙 v := by
    intro h
    let iso : u ≅ v := ⟨s, r, hsr, h⟩
    have heq : Fintype.card (v ⟶ v) = Fintype.card (u ⟶ u) :=
      Fintype.card_congr
        { toFun := fun f => iso.hom ≫ f ≫ iso.inv
          invFun := fun g => iso.inv ≫ g ≫ iso.hom
          left_inv := fun f => by
            dsimp only
            rw [← Category.assoc, ← Category.assoc, iso.inv_hom_id, Category.id_comp,
              Category.assoc, iso.inv_hom_id, Category.comp_id]
          right_inv := fun g => Subsingleton.elim _ _ }
    omega
  have hidem_sq : idem ≫ idem = idem := by
    change (r ≫ s) ≫ (r ≫ s) = r ≫ s
    rw [Category.assoc, ← Category.assoc s r s, hsr, Category.id_comp]
  have hvv_cases : ∀ f : v ⟶ v, f = 𝟙 v ∨ f = idem := by
    intro f
    by_contra hneither
    push Not at hneither
    let S : Finset (v ⟶ v) := {𝟙 v, idem, f}
    have hcardS : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hneither.2.symm]
      simp [hidem_ne.symm, hneither.1.symm]
    have hle : S.card ≤ Fintype.card (v ⟶ v) := Finset.card_le_univ S
    omega
  let mapFn : ∀ {x y : SplitIdempotent}, (x ⟶ y) → (e x ⟶ e y) := fun {x y} f =>
    match x, y, f with
    | .retract, .retract, _ => 𝟙 u
    | .retract, .carrier, _ => s
    | .carrier, .retract, _ => r
    | .carrier, .carrier, true => 𝟙 v
    | .carrier, .carrier, false => idem
  let F : SplitIdempotent ⥤ D :=
    { obj := e
      map := fun {x y} f => mapFn f
      map_id := fun x => by cases x <;> rfl
      map_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z
        · exact Subsingleton.elim _ _
        · exact Subsingleton.elim _ _
        · exact Subsingleton.elim _ _
        · exact Subsingleton.elim _ _
        · exact Subsingleton.elim _ _
        · rfl
        · exact Subsingleton.elim _ _
        · change Bool at f g
          cases f <;> cases g
          · exact hidem_sq.symm
          · exact (Category.comp_id idem).symm
          · exact (Category.id_comp idem).symm
          · exact (Category.id_comp (𝟙 v)).symm }
  refine ⟨F, e.bijective, fun x y => ?_⟩
  cases x <;> cases y
  · exact ⟨fun a b _ => by change Unit at a b; cases a; cases b; rfl, fun g => ⟨(), Subsingleton.elim _ _⟩⟩
  · exact ⟨fun a b _ => by change Unit at a b; cases a; cases b; rfl, fun g => ⟨(), Subsingleton.elim _ _⟩⟩
  · exact ⟨fun a b _ => by change Unit at a b; cases a; cases b; rfl, fun g => ⟨(), Subsingleton.elim _ _⟩⟩
  · constructor
    · intro a b hab
      change Bool at a b
      cases a <;> cases b
      · rfl
      · exact absurd hab hidem_ne
      · exact absurd hab.symm hidem_ne
      · rfl
    · intro g
      rcases hvv_cases g with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩

end SplitIdempotentSection

section GroupoidSection

lemma groupoid_hom_card_eq {C : Type} [Groupoid.{0, 0} C] [FinCategory C]
    (hC : S_mo_247177_c3.IsConnected C) (x₀ x y : C) :
    Fintype.card (x ⟶ y) = Fintype.card (x₀ ⟶ x₀) := by
  let α : x₀ ≅ x := Groupoid.isoEquivHom x₀ x |>.symm (hC.2 x₀ x).some
  let β : x₀ ≅ y := Groupoid.isoEquivHom x₀ y |>.symm (hC.2 x₀ y).some
  exact Fintype.card_congr
    { toFun := fun f => α.hom ≫ f ≫ β.inv
      invFun := fun g => α.inv ≫ g ≫ β.hom
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc] }

lemma groupoid_paths_eq {C : Type} [Groupoid.{0, 0} C] [FinCategory C]
    (hC : S_mo_247177_c3.IsConnected C) (x₀ : C) :
    ∀ (m : ℕ) (x : C), paths C m x = (Fintype.card C * Fintype.card (x₀ ⟶ x₀)) ^ m
  | 0, _ => by simp [paths]
  | m + 1, x => by
      rw [paths]
      simp_rw [groupoid_hom_card_eq hC x₀ x, groupoid_paths_eq hC x₀ m]
      simp [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ']
      ring

lemma groupoid_chainCount_eq {C : Type} [Groupoid.{0, 0} C] [FinCategory C]
    (hC : S_mo_247177_c3.IsConnected C) (x₀ : C) (m : ℕ) :
    chainCount C m = Fintype.card C * (Fintype.card C * Fintype.card (x₀ ⟶ x₀)) ^ m := by
  unfold chainCount
  simp_rw [groupoid_paths_eq hC x₀ m]
  simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma mulEquiv_of_card_one_or_prime {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H]
    (hcard : Fintype.card G = Fintype.card H)
    (hp : Fintype.card G = 1 ∨ Nat.Prime (Fintype.card G)) :
    Nonempty (G ≃* H) := by
  rcases hp with h1 | hprime
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨{ toFun := fun _ => 1
             invFun := fun _ => 1
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
  · have : Fact (Fintype.card G).Prime := ⟨hprime⟩
    have hG_nat : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    have hH_nat : Nat.card H = Fintype.card G := by
      rw [Nat.card_eq_fintype_card, ← hcard]
    have hcycG : IsCyclic G := isCyclic_of_prime_card hG_nat
    have hcycH : IsCyclic H := isCyclic_of_prime_card hH_nat
    obtain ⟨g, hg⟩ := hcycG.exists_generator
    obtain ⟨h, hh⟩ := hcycH.exists_generator
    have hord : orderOf g = orderOf h := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, orderOf_eq_card_of_forall_mem_zpowers hh,
          hG_nat, hH_nat]
    exact ⟨mulEquivOfOrderOfEq hg hh hord⟩

lemma groupoid_isoCat_of_aut_equiv {C D : Type}
    [Groupoid.{0, 0} C] [FinCategory C] [Groupoid.{0, 0} D] [FinCategory D]
    (hC : S_mo_247177_c3.IsConnected C) (hD : S_mo_247177_c3.IsConnected D)
    (x₀ : C) (y₀ : D)
    (hcard : Fintype.card C = Fintype.card D)
    (φ : Aut x₀ ≃* Aut y₀) :
    S_mo_247177_c3.IsoCat C D := by
  let e : C ≃ D := Fintype.equivOfCardEq hcard
  let α : ∀ x : C, x₀ ≅ x := fun x => (Groupoid.isoEquivHom x₀ x).symm (hC.2 x₀ x).some
  let β : ∀ y : D, y₀ ≅ y := fun y => (Groupoid.isoEquivHom y₀ y).symm (hD.2 y₀ y).some
  have hφ_comp : ∀ u v : Aut x₀, (φ (u ≪≫ v)).hom = (φ u).hom ≫ (φ v).hom := by
    intro u v
    have h1 : u ≪≫ v = v * u := (Aut.Aut_mul_def x₀ v u).symm
    rw [h1, map_mul, Aut.Aut_mul_def y₀]
    rfl
  have hφ_one : (φ (Iso.refl x₀)).hom = 𝟙 y₀ := by
    have : Iso.refl x₀ = (1 : Aut x₀) := rfl
    rw [this, map_one]
    rfl
  let conjC : ∀ {x x' : C}, (x ⟶ x') → Aut x₀ := fun {x x'} f =>
    α x ≪≫ (Groupoid.isoEquivHom x x').symm f ≪≫ (α x').symm
  let F : C ⥤ D :=
    { obj := e
      map := fun {x x'} f => (β (e x)).inv ≫ (φ (conjC f)).hom ≫ (β (e x')).hom
      map_id := fun x => by
        have hconj : conjC (𝟙 x) = Iso.refl x₀ := by
          ext
          simp [conjC, Groupoid.isoEquivHom]
        rw [hconj, hφ_one, Category.id_comp, Iso.inv_hom_id]
      map_comp := fun {x x' x''} f g => by
        have hconj : conjC (f ≫ g) = conjC f ≪≫ conjC g := by
          ext
          simp [conjC, Groupoid.isoEquivHom, Category.assoc]
        rw [hconj, hφ_comp]
        simp [Category.assoc] }
  refine ⟨F, e.bijective, fun x x' => ?_⟩
  let eq1 : (x ⟶ x') ≃ Aut x₀ :=
    { toFun := conjC
      invFun := fun u => (α x).inv ≫ u.hom ≫ (α x').hom
      left_inv := fun f => by simp [conjC, Groupoid.isoEquivHom, Category.assoc]
      right_inv := fun u => by ext; simp [conjC, Groupoid.isoEquivHom, Category.assoc] }
  let eq2 : Aut y₀ ≃ (e x ⟶ e x') :=
    { toFun := fun v => (β (e x)).inv ≫ v.hom ≫ (β (e x')).hom
      invFun := fun g => β (e x) ≪≫ (Groupoid.isoEquivHom (e x) (e x')).symm g ≪≫ (β (e x')).symm
      left_inv := fun v => by ext; simp [Groupoid.isoEquivHom, Category.assoc]
      right_inv := fun g => by simp [Groupoid.isoEquivHom, Category.assoc] }
  exact ((eq1.trans φ.toEquiv).trans eq2).bijective

theorem connected_groupoid_invariants {C D : Type}
    [Groupoid.{0, 0} C] [FinCategory C] [Groupoid.{0, 0} D] [FinCategory D]
    (hC : S_mo_247177_c3.IsConnected C) (hD : S_mo_247177_c3.IsConnected D) (hz : zeta C = zeta D) :
    Fintype.card C = Fintype.card D ∧
    (∀ (x : C) (y : D), Fintype.card (x ⟶ x) = Fintype.card (y ⟶ y)) ∧
    ((∃ x : C, Fintype.card (x ⟶ x) = 1 ∨ Nat.Prime (Fintype.card (x ⟶ x))) →
      S_mo_247177_c3.IsoCat C D) := by
  let x₀ : C := hC.1.some
  let y₀ : D := hD.1.some
  set n := Fintype.card C
  set g := Fintype.card (x₀ ⟶ x₀)
  set n' := Fintype.card D
  set g' := Fintype.card (y₀ ⟶ y₀)
  have hn : 0 < n := Fintype.card_pos_iff.mpr hC.1
  have hg : 0 < g := Fintype.card_pos_iff.mpr ⟨𝟙 x₀⟩
  have hn' : 0 < n' := Fintype.card_pos_iff.mpr hD.1
  have hg' : 0 < g' := Fintype.card_pos_iff.mpr ⟨𝟙 y₀⟩
  have h1 : n * (n * g) = n' * (n' * g') := by
    have := counts hz 0
    rwa [groupoid_chainCount_eq hC x₀ 1, groupoid_chainCount_eq hD y₀ 1, pow_one, pow_one] at this
  have h2 : n * (n * g) ^ 2 = n' * (n' * g') ^ 2 := by
    have := counts hz 1
    rwa [groupoid_chainCount_eq hC x₀ 2, groupoid_chainCount_eq hD y₀ 2] at this
  have hng : n * g = n' * g' := by
    have hmul : (n * g) * (n' * (n' * g')) = (n' * g') * (n' * (n' * g')) := by
      calc (n * g) * (n' * (n' * g')) = (n * g) * (n * (n * g)) := by rw [← h1]
        _ = n * (n * g) ^ 2 := by ring
        _ = n' * (n' * g') ^ 2 := h2
        _ = (n' * g') * (n' * (n' * g')) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hnn : n = n' := by
    rw [hng] at h1
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h1
  have hgg : g = g' := by
    rw [hnn] at hng
    exact Nat.eq_of_mul_eq_mul_left hn' hng
  have hall_hom : ∀ (x : C) (y : D), Fintype.card (x ⟶ x) = Fintype.card (y ⟶ y) := by
    intro x y
    rw [groupoid_hom_card_eq hC x₀ x x, groupoid_hom_card_eq hD y₀ y y]
    exact hgg
  refine ⟨hnn, hall_hom, ?_⟩
  rintro ⟨x, hx⟩
  have hgx : Fintype.card (x ⟶ x) = g := groupoid_hom_card_eq hC x₀ x x
  rw [hgx] at hx
  let _ : Fintype (Aut x₀) := Fintype.ofEquiv (x₀ ⟶ x₀) (Groupoid.isoEquivHom x₀ x₀).symm
  let _ : Fintype (Aut y₀) := Fintype.ofEquiv (y₀ ⟶ y₀) (Groupoid.isoEquivHom y₀ y₀).symm
  have hcardAutC : Fintype.card (Aut x₀) = g :=
    Fintype.card_congr (Groupoid.isoEquivHom x₀ x₀)
  have hcardAutD : Fintype.card (Aut y₀) = g' :=
    Fintype.card_congr (Groupoid.isoEquivHom y₀ y₀)
  have hcardAut : Fintype.card (Aut x₀) = Fintype.card (Aut y₀) := by
    rw [hcardAutC, hcardAutD, hgg]
  have hpAut : Fintype.card (Aut x₀) = 1 ∨ Nat.Prime (Fintype.card (Aut x₀)) := by
    rwa [hcardAutC]
  obtain ⟨φ⟩ := mulEquiv_of_card_one_or_prime hcardAut hpAut
  exact groupoid_isoCat_of_aut_equiv hC hD x₀ y₀ hnn φ

end GroupoidSection

end
end OMA.P_mo_247177_c3

theorem OMA.solution : type_of% @OMA.S_mo_247177_c3.main :=
  ⟨fun _ _ _ _ _ _ hA hz => OMA.P_mo_247177_c3.acyclic_invariants hA hz,
   OMA.P_mo_247177_c3.fin_determined,
   OMA.P_mo_247177_c3.linearPlusDiscrete_determined,
   OMA.P_mo_247177_c3.kronecker_determined,
   OMA.P_mo_247177_c3.splitIdempotent_determined,
   fun _ _ _ _ _ _ hC hD hz => OMA.P_mo_247177_c3.connected_groupoid_invariants hC hD hz⟩
