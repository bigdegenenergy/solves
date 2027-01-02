import OMAStatements.S_mo_422347_c3

/-!
Proof of `OMA.S_mo_422347_c3.main`.

Part 1 proves that for any complete preorder, closed upper and lower sections
are equivalent to a closed graph in `X × X`.
Part 2 proves Levin's continuous extension theorem on second-countable locally
compact Hausdorff spaces via Nachbin's separation theorem on compact Hausdorff
spaces, approximate monotone extension between compact subsets, and a compact
exhaustion.
Part 3 proves that for the `ℝ²` example, coordinatewise monotonicity upgrades
closed upper and lower sections to a closed graph, after which Part 2 applies.
Part 4 constructs a preorder on `[0, 1]` with finite (hence closed) sections
that has no continuous complete preorder extension.
Part 5 adapts the uncountable-product construction of `mo-422347-c2` from `ℝ → ℝ`
to the compact Hausdorff cube `ℝ → [0, 1]`.
-/

namespace OMA.P_mo_422347_c3

open OMA.S_mo_422347_c3 Filter Set Topology

universe u

private lemma closedSections_iff_closedGraph {X : Type u} [TopologicalSpace X]
    (s : X → X → Prop) (hs : IsPreorder X s) (hcomp : IsComplete s) :
    HasClosedSections s ↔ HasClosedGraph s := by
  have : IsPreorder X s := hs
  constructor
  · intro hcs
    rw [HasClosedGraph, ← isOpen_compl_iff, isOpen_prod_iff]
    intro x y hxy
    have hxy' : ¬ s x y := hxy
    by_cases hmid : ∃ z : X, ¬ s x z ∧ ¬ s z y
    · obtain ⟨z, hxz, hzy⟩ := hmid
      refine ⟨{u | ¬ s u z}, {v | ¬ s z v},
        (hcs z).1.isOpen_compl, (hcs z).2.isOpen_compl, hxz, hzy, ?_⟩
      rintro ⟨u, v⟩ ⟨hu, hv⟩ huv
      have hzu : s z u := (hcomp u z).resolve_left hu
      exact hv (trans_of s hzu huv)
    · push Not at hmid
      refine ⟨{u | ¬ s u y}, {v | ¬ s x v},
        (hcs y).1.isOpen_compl, (hcs x).2.isOpen_compl, hxy', hxy', ?_⟩
      rintro ⟨u, v⟩ ⟨hu, hv⟩ huv
      have hxu : s x u := by_contra fun h => hu (hmid u h)
      exact hv (trans_of s hxu huv)
  · intro hcg x
    exact ⟨hcg.preimage (continuous_id.prodMk continuous_const),
      hcg.preimage (continuous_const.prodMk continuous_id)⟩

private def IsDec {K : Type u} (r : K → K → Prop) (S : Set K) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, r y x → y ∈ S

private def IsInc {K : Type u} (r : K → K → Prop) (S : Set K) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, r x y → y ∈ S

private def downHull {K : Type u} (r : K → K → Prop) (C : Set K) : Set K :=
  {y | ∃ x ∈ C, r y x}

private def upHull {K : Type u} (r : K → K → Prop) (C : Set K) : Set K :=
  {y | ∃ x ∈ C, r x y}

private lemma isClosed_downHull {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : K → K → Prop} (hG : IsClosed {p : K × K | r p.1 p.2}) {C : Set K} (hC : IsClosed C) :
    IsClosed (downHull r C) := by
  have heq : downHull r C = Prod.fst '' ({p : K × K | r p.1 p.2} ∩ (Set.univ ×ˢ C)) := by
    ext y
    simp [downHull, and_comm]
  rw [heq]
  exact ((hG.inter (isClosed_univ.prod hC)).isCompact.image continuous_fst).isClosed

private lemma isClosed_upHull {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : K → K → Prop} (hG : IsClosed {p : K × K | r p.1 p.2}) {C : Set K} (hC : IsClosed C) :
    IsClosed (upHull r C) := by
  have heq : upHull r C = Prod.snd '' ({p : K × K | r p.1 p.2} ∩ (C ×ˢ Set.univ)) := by
    ext y
    simp [upHull, and_comm]
  rw [heq]
  exact ((hG.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

private lemma nachbin_normal {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : K → K → Prop} [IsPreorder K r] (hG : IsClosed {p : K × K | r p.1 p.2})
    {A O : Set K} (hAc : IsClosed A) (hAd : IsDec r A)
    (hOo : IsOpen O) (hOd : IsDec r O) (hAO : A ⊆ O) :
    ∃ U F : Set K, IsOpen U ∧ IsClosed F ∧ IsDec r U ∧ IsDec r F ∧
      A ⊆ U ∧ U ⊆ F ∧ F ⊆ O := by
  obtain ⟨W, W', hWo, hW'o, hAW, hOW', hdisj⟩ :=
    normal_separation hAc hOo.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hAO)
  let U : Set K := (upHull r Wᶜ)ᶜ
  let F : Set K := downHull r (closure U)
  have hUo : IsOpen U := (isClosed_upHull hG hWo.isClosed_compl).isOpen_compl
  have hUd : IsDec r U := by
    intro x hx y hyx ⟨w, hw, hwy⟩
    exact hx ⟨w, hw, trans_of r hwy hyx⟩
  have hAU : A ⊆ U := by
    intro a ha ⟨w, hw, hwa⟩
    exact hw (hAW (hAd ha hwa))
  have hUW : U ⊆ W := by
    intro x hx
    by_contra hxn
    exact hx ⟨x, hxn, refl_of r x⟩
  have hFc : IsClosed F := isClosed_downHull hG isClosed_closure
  have hFd : IsDec r F := by
    intro x ⟨z, hz, hxz⟩ y hyx
    exact ⟨z, hz, trans_of r hyx hxz⟩
  have hUF : U ⊆ F := fun x hx => ⟨x, subset_closure hx, refl_of r x⟩
  have hFO : F ⊆ O := by
    intro z ⟨u, hu, hzu⟩
    have huW : u ∈ closure W := closure_mono hUW hu
    have hsub : closure W ⊆ W'ᶜ :=
      closure_minimal hdisj.subset_compl_right hW'o.isClosed_compl
    have huO : u ∈ O := by
      by_contra hno
      exact hsub huW (hOW' hno)
    exact hOd huO hzu
  exact ⟨U, F, hUo, hFc, hUd, hFd, hAU, hUF, hFO⟩

private structure DyadicLevel {K : Type u} [TopologicalSpace K] (r : K → K → Prop)
    (A B : Set K) (n : ℕ) where
  F : ℕ → Set K
  O : ℕ → Set K
  hF0 : F 0 = A
  hOtop : O (2 ^ n) = Bᶜ
  hFc : ∀ k < 2 ^ n, IsClosed (F k)
  hFd : ∀ k < 2 ^ n, IsDec r (F k)
  hOo : ∀ k, 1 ≤ k → k ≤ 2 ^ n → IsOpen (O k)
  hOd : ∀ k, 1 ≤ k → k ≤ 2 ^ n → IsDec r (O k)
  hFO : ∀ k < 2 ^ n, F k ⊆ O (k + 1)
  hOF : ∀ k, 1 ≤ k → k < 2 ^ n → O k ⊆ F k

private noncomputable def dyadicNext {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : K → K → Prop} [IsPreorder K r] (hG : IsClosed {p : K × K | r p.1 p.2})
    {A B : Set K} {n : ℕ} (L : DyadicLevel r A B n) : DyadicLevel r A B (n + 1) := by
  classical
  let mid : ∀ k, k < 2 ^ n → {p : Set K × Set K //
      IsOpen p.1 ∧ IsClosed p.2 ∧ IsDec r p.1 ∧ IsDec r p.2 ∧
      L.F k ⊆ p.1 ∧ p.1 ⊆ p.2 ∧ p.2 ⊆ L.O (k + 1)} := fun k hk =>
    let hex := nachbin_normal hG (L.hFc k hk) (L.hFd k hk)
      (L.hOo (k + 1) (Nat.succ_pos _) hk) (L.hOd (k + 1) (Nat.succ_pos _) hk) (L.hFO k hk)
    ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec⟩
  let F' : ℕ → Set K := fun j =>
    if h : j % 2 = 0 then L.F (j / 2)
    else if hk : j / 2 < 2 ^ n then (mid (j / 2) hk).1.2 else ∅
  let O' : ℕ → Set K := fun j =>
    if h : j % 2 = 0 then L.O (j / 2)
    else if hk : j / 2 < 2 ^ n then (mid (j / 2) hk).1.1 else ∅
  refine ⟨F', O', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F', L.hF0]
  · have hmod : 2 ^ (n + 1) % 2 = 0 := by
      rw [pow_succ]; exact Nat.mul_mod_left _ 2
    have hdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    simp [O', hmod, hdiv, L.hOtop]
  · intro j hj
    have hdiv : j / 2 < 2 ^ n := by omega
    by_cases h : j % 2 = 0
    · simp only [F', h, ↓reduceDIte]; exact L.hFc (j / 2) hdiv
    · simp only [F', h, hdiv, ↓reduceDIte]; exact (mid (j / 2) hdiv).2.2.1
  · intro j hj
    have hdiv : j / 2 < 2 ^ n := by omega
    by_cases h : j % 2 = 0
    · simp only [F', h, ↓reduceDIte]; exact L.hFd (j / 2) hdiv
    · simp only [F', h, hdiv, ↓reduceDIte]; exact (mid (j / 2) hdiv).2.2.2.2.1
  · intro j hj1 hj2
    by_cases h : j % 2 = 0
    · have h1 : 1 ≤ j / 2 := by omega
      have h2 : j / 2 ≤ 2 ^ n := by omega
      simp only [O', h, ↓reduceDIte]; exact L.hOo (j / 2) h1 h2
    · have hdiv : j / 2 < 2 ^ n := by omega
      simp only [O', h, hdiv, ↓reduceDIte]; exact (mid (j / 2) hdiv).2.1
  · intro j hj1 hj2
    by_cases h : j % 2 = 0
    · have h1 : 1 ≤ j / 2 := by omega
      have h2 : j / 2 ≤ 2 ^ n := by omega
      simp only [O', h, ↓reduceDIte]; exact L.hOd (j / 2) h1 h2
    · have hdiv : j / 2 < 2 ^ n := by omega
      simp only [O', h, hdiv, ↓reduceDIte]; exact (mid (j / 2) hdiv).2.2.2.1
  · intro j hj
    have hdiv : j / 2 < 2 ^ n := by omega
    by_cases h : j % 2 = 0
    · have h1 : (j + 1) % 2 ≠ 0 := by omega
      have h2 : (j + 1) / 2 = j / 2 := by omega
      have hdiv' : (j + 1) / 2 < 2 ^ n := by omega
      simp only [F', O', h, h1, hdiv', ↓reduceDIte]
      have hcongr : ∀ k1 k2 h1 h2, k1 = k2 → (mid k1 h1).1.1 = (mid k2 h2).1.1 := by
        rintro k _ h1 h2 rfl; rfl
      rw [hcongr _ _ hdiv' hdiv h2]
      exact (mid (j / 2) hdiv).2.2.2.2.2.1
    · have h1 : (j + 1) % 2 = 0 := by omega
      have h2 : (j + 1) / 2 = j / 2 + 1 := by omega
      simp only [F', O', h, h1, h2, hdiv, ↓reduceDIte]
      exact (mid (j / 2) hdiv).2.2.2.2.2.2.2
  · intro j hj1 hj2
    by_cases h : j % 2 = 0
    · have h1 : 1 ≤ j / 2 := by omega
      have h2 : j / 2 < 2 ^ n := by omega
      simp only [F', O', h, ↓reduceDIte]
      exact L.hOF (j / 2) h1 h2
    · have hdiv : j / 2 < 2 ^ n := by omega
      simp only [F', O', h, hdiv, ↓reduceDIte]
      exact (mid (j / 2) hdiv).2.2.2.2.2.2.1

private lemma dyadicNext_F_mul_two {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : K → K → Prop} [IsPreorder K r] (hG : IsClosed {p : K × K | r p.1 p.2})
    {A B : Set K} {n : ℕ} (L : DyadicLevel r A B n) (k : ℕ) :
    (dyadicNext hG L).F (k * 2) = L.F k := by
  simp [dyadicNext, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]

private lemma dyadicNext_O_mul_two {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : K → K → Prop} [IsPreorder K r] (hG : IsClosed {p : K × K | r p.1 p.2})
    {A B : Set K} {n : ℕ} (L : DyadicLevel r A B n) (k : ℕ) :
    (dyadicNext hG L).O (k * 2) = L.O k := by
  simp [dyadicNext, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]

private lemma dyadic_O_mono {K : Type u} [TopologicalSpace K] {r : K → K → Prop}
    {A B : Set K} {n : ℕ} (L : DyadicLevel r A B n) :
    ∀ {j k}, 1 ≤ j → j ≤ k → k ≤ 2 ^ n → L.O j ⊆ L.O k := by
  intro j k hj hjk hk
  induction hjk with
  | refl => exact Subset.rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := le_trans hj hm
    have hm2 : m < 2 ^ n := hk
    exact (ih (le_of_lt hm2)).trans ((L.hOF m hm1 hm2).trans (L.hFO m hm2))

private lemma nachbin_separation {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : K → K → Prop} [IsPreorder K r] (hG : IsClosed {p : K × K | r p.1 p.2})
    {A B : Set K} (hAc : IsClosed A) (hBc : IsClosed B)
    (hAd : IsDec r A) (hBi : IsInc r B) (hAB : Disjoint A B) :
    ∃ f : K → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x y, r x y → f x ≤ f y) ∧ (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) := by
  have hBcd : IsDec r Bᶜ := by
    intro x hx y hyx hyB
    exact hx (hBi hyB hyx)
  let L0 : DyadicLevel r A B 0 :=
    { F := fun _ => A
      O := fun _ => Bᶜ
      hF0 := rfl
      hOtop := rfl
      hFc := fun _ _ => hAc
      hFd := fun _ _ => hAd
      hOo := fun _ _ _ => hBc.isOpen_compl
      hOd := fun _ _ _ => hBcd
      hFO := fun _ _ => hAB.subset_compl_right
      hOF := fun k hk1 hk2 => by omega }
  let lvl : ∀ n, DyadicLevel r A B n := fun n =>
    Nat.rec L0 (fun _ L => dyadicNext hG L) n
  have hlvl_F : ∀ n m k, (lvl (n + m)).F (k * 2 ^ m) = (lvl n).F k := by
    intro n m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [← Nat.add_assoc, pow_succ, ← Nat.mul_assoc]
      exact (dyadicNext_F_mul_two hG (lvl (n + m)) (k * 2 ^ m)).trans (ih k)
  have hlvl_O : ∀ n m k, (lvl (n + m)).O (k * 2 ^ m) = (lvl n).O k := by
    intro n m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [← Nat.add_assoc, pow_succ, ← Nat.mul_assoc]
      exact (dyadicNext_O_mul_two hG (lvl (n + m)) (k * 2 ^ m)).trans (ih k)
  have hcross : ∀ {m n j k : ℕ}, 1 ≤ j → j ≤ 2 ^ m → 1 ≤ k → k ≤ 2 ^ n →
      (j : ℝ) / (2 ^ m : ℝ) < (k : ℝ) / (2 ^ n : ℝ) →
      (lvl m).O j ⊆ (lvl n).O k := by
    intro m n j k hj1 hj2 hk1 hk2 hlt
    have hpos_m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hpos_n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [div_lt_div_iff₀ hpos_m hpos_n] at hlt
    have hnat : j * 2 ^ n < k * 2 ^ m := by
      exact_mod_cast hlt
    have h1 : (lvl m).O j = (lvl (m + n)).O (j * 2 ^ n) := (hlvl_O m n j).symm
    have h2 : (lvl n).O k = (lvl (m + n)).O (k * 2 ^ m) := by
      rw [Nat.add_comm]; exact (hlvl_O n m k).symm
    rw [h1, h2]
    have hj_pos : 1 ≤ j * 2 ^ n := Nat.mul_pos hj1 (by positivity)
    have hk_le : k * 2 ^ m ≤ 2 ^ (m + n) := by
      rw [pow_add, Nat.mul_comm (2 ^ m)]; exact Nat.mul_le_mul_right _ hk2
    exact dyadic_O_mono (lvl (m + n)) hj_pos (le_of_lt hnat) hk_le
  let S : K → Set ℝ := fun x =>
    {t : ℝ | ∃ n k, 1 ≤ k ∧ k ≤ 2 ^ n ∧ x ∈ (lvl n).O k ∧ t = (k : ℝ) / (2 ^ n : ℝ)} ∪ {1}
  let f : K → ℝ := fun x => sInf (S x)
  have hS_ne : ∀ x, (S x).Nonempty := fun x => ⟨1, Or.inr rfl⟩
  have hS_nonneg : ∀ x, ∀ t ∈ S x, (0 : ℝ) ≤ t := by
    rintro x t (⟨n, k, _, _, _, rfl⟩ | rfl)
    · positivity
    · norm_num
  have hS_bdd : ∀ x, BddBelow (S x) := fun x => ⟨0, fun t ht => hS_nonneg x t ht⟩
  have hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
    ⟨Real.sInf_nonneg (hS_nonneg x), csInf_le (hS_bdd x) (Or.inr rfl)⟩
  have hf_le_of_O : ∀ {x} {n k : ℕ}, 1 ≤ k → k ≤ 2 ^ n → x ∈ (lvl n).O k →
      f x ≤ (k : ℝ) / (2 ^ n : ℝ) := fun hk1 hk2 hx =>
    csInf_le (hS_bdd _) (Or.inl ⟨_, _, hk1, hk2, hx, rfl⟩)
  have hf_le_of_F : ∀ {x} {n k : ℕ}, k < 2 ^ n → x ∈ (lvl n).F k →
      f x ≤ (k : ℝ) / (2 ^ n : ℝ) := by
    intro x n k hk hx
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < f x - (k : ℝ) / (2 ^ n : ℝ) := sub_pos.mpr hlt
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hdiff (by norm_num : (1 / 2 : ℝ) < 1)
    have hxF : x ∈ (lvl (n + r)).F (k * 2 ^ r) := by
      rw [hlvl_F n r k]; exact hx
    have hlt_pow : k * 2 ^ r < 2 ^ (n + r) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
    have hxO : x ∈ (lvl (n + r)).O (k * 2 ^ r + 1) :=
      (lvl (n + r)).hFO (k * 2 ^ r) hlt_pow hxF
    have hle := hf_le_of_O (Nat.succ_pos _) hlt_pow hxO
    have hcalc : ((k * 2 ^ r + 1 : ℕ) : ℝ) / (2 ^ (n + r) : ℝ) =
        (k : ℝ) / (2 ^ n : ℝ) + (1 / (2 ^ n : ℝ)) * (1 / 2 : ℝ) ^ r := by
      push_cast
      rw [pow_add, add_div, mul_div_mul_right _ _ (by positivity : (2 ^ r : ℝ) ≠ 0)]
      congr 1
      rw [one_div_pow, one_div, one_div, mul_inv, one_div]
    rw [hcalc] at hle
    have hpow_le : (1 / (2 ^ n : ℝ)) * (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ r := by
      have h1 : (1 : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.one_le_two_pow
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
    linarith
  have hO_of_lt : ∀ {x} {n k : ℕ}, 1 ≤ k → k ≤ 2 ^ n →
      f x < (k : ℝ) / (2 ^ n : ℝ) → x ∈ (lvl n).O k := by
    intro x n k hk1 hk2 hlt
    rw [csInf_lt_iff (hS_bdd x) (hS_ne x)] at hlt
    obtain ⟨t, ht, htk⟩ := hlt
    rcases ht with ⟨m, j, hj1, hj2, hxj, rfl⟩ | rfl
    · exact hcross hj1 hj2 hk1 hk2 htk hxj
    · have hk_le1 : (k : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hk2
      linarith
  refine ⟨f, ?_, hf_bounds, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos (half_pos hε)) (by norm_num : (1 / 2 : ℝ) < 1)
    have h2n : (2 : ℝ) / (2 ^ n : ℝ) < ε := by
      have hpow : (1 / 2 : ℝ) ^ n = 1 / (2 ^ n : ℝ) := by rw [one_div_pow]
      rw [hpow] at hn
      have h2eq : (2 : ℝ) / (2 ^ n : ℝ) = 2 * (1 / (2 ^ n : ℝ)) := by ring
      linarith
    have hpos_2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hU1 : ∃ U₁ : Set K, IsOpen U₁ ∧ x ∈ U₁ ∧ ∀ y ∈ U₁, f y < f x + ε := by
      by_cases htop : 1 < f x + ε
      · exact ⟨Set.univ, isOpen_univ, trivial, fun y _ => lt_of_le_of_lt (hf_bounds y).2 htop⟩
      · push Not at htop
        let k := ⌊f x * (2 ^ n : ℝ)⌋₊ + 1
        have hk1 : 1 ≤ k := Nat.succ_pos _
        have hfx_nonneg : 0 ≤ f x * (2 ^ n : ℝ) := mul_nonneg (hf_bounds x).1 (le_of_lt hpos_2n)
        have hfl_le : (⌊f x * (2 ^ n : ℝ)⌋₊ : ℝ) ≤ f x * (2 ^ n : ℝ) := Nat.floor_le hfx_nonneg
        have hlt_fl : f x * (2 ^ n : ℝ) < (k : ℝ) := by
          push_cast [k]; exact Nat.lt_floor_add_one _
        have hk2 : k ≤ 2 ^ n := by
          have h1 : (k : ℝ) < (2 ^ n : ℝ) := by
            have h2 : f x * (2 ^ n : ℝ) + 2 < (2 ^ n : ℝ) := by
              have : 2 < ε * (2 ^ n : ℝ) := (div_lt_iff₀ hpos_2n).mp h2n
              nlinarith
            push_cast [k]; linarith
          exact_mod_cast le_of_lt h1
        have hfx_lt : f x < (k : ℝ) / (2 ^ n : ℝ) := (lt_div_iff₀ hpos_2n).mpr hlt_fl
        have hk_lt : (k : ℝ) / (2 ^ n : ℝ) < f x + ε := by
          rw [div_lt_iff₀ hpos_2n]
          have : 2 < ε * (2 ^ n : ℝ) := (div_lt_iff₀ hpos_2n).mp h2n
          push_cast [k]; linarith
        refine ⟨(lvl n).O k, (lvl n).hOo k hk1 hk2, hO_of_lt hk1 hk2 hfx_lt, fun y hy => ?_⟩
        exact lt_of_le_of_lt (hf_le_of_O hk1 hk2 hy) hk_lt
    have hU2 : ∃ U₂ : Set K, IsOpen U₂ ∧ x ∈ U₂ ∧ ∀ y ∈ U₂, f x - ε < f y := by
      by_cases hbot : f x - ε < 0
      · exact ⟨Set.univ, isOpen_univ, trivial, fun y _ => lt_of_lt_of_le hbot (hf_bounds y).1⟩
      · push Not at hbot
        have h2lt : (2 : ℝ) < f x * (2 ^ n : ℝ) := by
          have : 2 < ε * (2 ^ n : ℝ) := (div_lt_iff₀ hpos_2n).mp h2n
          nlinarith
        have hfl_ge2 : 2 ≤ ⌊f x * (2 ^ n : ℝ)⌋₊ := Nat.le_floor (le_of_lt h2lt)
        let k := ⌊f x * (2 ^ n : ℝ)⌋₊ - 1
        have hk1 : 1 ≤ k := by omega
        have hk_cast : (k : ℝ) = (⌊f x * (2 ^ n : ℝ)⌋₊ : ℝ) - 1 := by
          have : 1 ≤ ⌊f x * (2 ^ n : ℝ)⌋₊ := by omega
          simp [k, Nat.cast_sub this]
        have hfx_nonneg : 0 ≤ f x * (2 ^ n : ℝ) := mul_nonneg (hf_bounds x).1 (le_of_lt hpos_2n)
        have hfl_le : (⌊f x * (2 ^ n : ℝ)⌋₊ : ℝ) ≤ f x * (2 ^ n : ℝ) := Nat.floor_le hfx_nonneg
        have hlt_fl : f x * (2 ^ n : ℝ) < (⌊f x * (2 ^ n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk_lt_pow : k < 2 ^ n := by
          have h1 : (k : ℝ) < (2 ^ n : ℝ) := by
            have : f x * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) := by nlinarith [(hf_bounds x).2]
            linarith
          exact_mod_cast h1
        have hk_lt_fx : (k : ℝ) / (2 ^ n : ℝ) < f x := by
          rw [div_lt_iff₀ hpos_2n]; linarith
        have hfx_sub_lt : f x - ε < (k : ℝ) / (2 ^ n : ℝ) := by
          rw [lt_div_iff₀ hpos_2n]
          have : 2 < ε * (2 ^ n : ℝ) := (div_lt_iff₀ hpos_2n).mp h2n
          linarith
        have hx_notF : x ∉ (lvl n).F k := fun hxF =>
          not_le_of_gt hk_lt_fx (hf_le_of_F hk_lt_pow hxF)
        refine ⟨((lvl n).F k)ᶜ, ((lvl n).hFc k hk_lt_pow).isOpen_compl, hx_notF, fun y hy => ?_⟩
        have hy_notO : y ∉ (lvl n).O k := fun hyO =>
          hy ((lvl n).hOF k hk1 hk_lt_pow hyO)
        have hle_fy : (k : ℝ) / (2 ^ n : ℝ) ≤ f y := by
          by_contra hlt_fy
          push Not at hlt_fy
          exact hy_notO (hO_of_lt hk1 (le_of_lt hk_lt_pow) hlt_fy)
        exact lt_of_lt_of_le hfx_sub_lt hle_fy
    obtain ⟨U₁, hU1o, hxU1, hU1b⟩ := hU1
    obtain ⟨U₂, hU2o, hxU2, hU2b⟩ := hU2
    filter_upwards [(hU1o.inter hU2o).mem_nhds ⟨hxU1, hxU2⟩] with y ⟨hy1, hy2⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hU2b y hy2], by linarith [hU1b y hy1]⟩
  · intro x y hxy
    apply csInf_le_csInf (hS_bdd x) (hS_ne y)
    rintro t (⟨n, k, hk1, hk2, hyO, rfl⟩ | rfl)
    · exact Or.inl ⟨n, k, hk1, hk2, (lvl n).hOd k hk1 hk2 hyO hxy, rfl⟩
    · exact Or.inr rfl
  · intro x hxA
    have hxF : x ∈ (lvl 0).F 0 := by simpa [lvl, L0] using hxA
    have hle := hf_le_of_F (by norm_num : 0 < 2 ^ 0) hxF
    simp only [Nat.cast_zero, zero_div] at hle
    exact le_antisymm hle (hf_bounds x).1
  · intro x hxB
    have hge : 1 ≤ f x := by
      apply le_csInf (hS_ne x)
      rintro t (⟨n, k, hk1, hk2, hxO, rfl⟩ | rfl)
      · exfalso
        have hxtop : x ∈ (lvl n).O (2 ^ n) := dyadic_O_mono (lvl n) hk1 hk2 le_rfl hxO
        rw [(lvl n).hOtop] at hxtop
        exact hxtop hxB
      · exact le_rfl
    exact le_antisymm (hf_bounds x).2 hge

private lemma nachbin_approx_extend {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {r : L → L → Prop} [IsPreorder L r] (hG : IsClosed {p : L × L | r p.1 p.2})
    {K : Set L} (hKc : IsClosed K)
    {g : K → ℝ} (hg_cont : Continuous g) (hg_bounds : ∀ x : K, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mono : ∀ x y : K, r x.1 y.1 → g x ≤ g y) {N : ℕ} (hN : 1 ≤ N) :
    ∃ F : L → ℝ, Continuous F ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      (∀ x y, r x y → F x ≤ F y) ∧ (∀ x : K, |F x.1 - g x| ≤ 1 / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsep : ∀ k ∈ Finset.Icc 1 N,
      ∃ h : L → ℝ, Continuous h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
        (∀ x y, r x y → h x ≤ h y) ∧
        (∀ x : K, g x ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) → h x.1 = 0) ∧
        (∀ x : K, (k : ℝ) / (N : ℝ) ≤ g x → h x.1 = 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    let A0 : Set L := Subtype.val '' {x : K | g x ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ)}
    let B0 : Set L := Subtype.val '' {x : K | (k : ℝ) / (N : ℝ) ≤ g x}
    have hKcomp : IsCompact K := hKc.isCompact
    have hA0c : IsClosed A0 := by
      have hcl : IsClosed {x : K | g x ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ)} :=
        isClosed_le hg_cont continuous_const
      have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
      exact (hcl.isCompact.image continuous_subtype_val).isClosed
    have hB0c : IsClosed B0 := by
      have hcl : IsClosed {x : K | (k : ℝ) / (N : ℝ) ≤ g x} :=
        isClosed_le continuous_const hg_cont
      have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
      exact (hcl.isCompact.image continuous_subtype_val).isClosed
    let A := downHull r A0
    let B := upHull r B0
    have hAc : IsClosed A := isClosed_downHull hG hA0c
    have hBc : IsClosed B := isClosed_upHull hG hB0c
    have hAd : IsDec r A := fun x ⟨a, ha, hxa⟩ y hyx => ⟨a, ha, trans_of r hyx hxa⟩
    have hBi : IsInc r B := fun x ⟨b, hb, hbx⟩ y hxy => ⟨b, hb, trans_of r hbx hxy⟩
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro z ⟨a, ⟨xa, hxa, rfl⟩, hza⟩ ⟨b, ⟨xb, hxb, rfl⟩, hbz⟩
      have hba : r xb.1 xa.1 := trans_of r hbz hza
      have hgle : g xb ≤ g xa := hg_mono xb xa hba
      have hxa' : g xa ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) := hxa
      have hxb' : (k : ℝ) / (N : ℝ) ≤ g xb := hxb
      have hlt : ((k - 1 : ℕ) : ℝ) / (N : ℝ) < (k : ℝ) / (N : ℝ) := by
        apply div_lt_div_of_pos_right _ hNpos
        exact_mod_cast Nat.sub_lt hk1 (by norm_num)
      linarith
    obtain ⟨h, hc, hb, hm, h0, h1⟩ := nachbin_separation hG hAc hBc hAd hBi hdisj
    refine ⟨h, hc, hb, hm, ?_, ?_⟩
    · intro x hx
      exact h0 x.1 ⟨x.1, ⟨x, hx, rfl⟩, refl_of r x.1⟩
    · intro x hx
      exact h1 x.1 ⟨x.1, ⟨x, hx, rfl⟩, refl_of r x.1⟩
  choose h hc hb hm h0 h1 using hsep
  let F : L → ℝ := fun z =>
    (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, if hk : k ∈ Finset.Icc 1 N then h k hk z else 0
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply continuous_const.mul
    apply continuous_finsetSum
    intro k hk
    simpa [hk] using hc k hk
  · intro z
    constructor
    · apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro k hk
      simpa [hk] using (hb k hk z).1
    · have hsum : (∑ k ∈ Finset.Icc 1 N, if hk : k ∈ Finset.Icc 1 N then h k hk z else 0) ≤
          ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        simpa [hk] using (hb k hk z).2
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hsum
      have hcard : (N + 1 - 1 : ℕ) = N := Nat.add_sub_cancel N 1
      rw [hcard] at hsum
      have : (1 / (N : ℝ)) * (N : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hNpos)
      nlinarith
  · intro x y hxy
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k hk
    simpa [hk] using hm k hk x y hxy
  · intro x
    let m := ⌊g x * (N : ℝ)⌋₊
    have hgx_nonneg : 0 ≤ g x * (N : ℝ) := mul_nonneg (hg_bounds x).1 (le_of_lt hNpos)
    have hm_le : (m : ℝ) ≤ g x * (N : ℝ) := Nat.floor_le hgx_nonneg
    have hlt_m1 : g x * (N : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le_N : m ≤ N := by
      have : (m : ℝ) ≤ (N : ℝ) := by nlinarith [(hg_bounds x).2]
      exact_mod_cast this
    have hlower : (m : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 N, if hk : k ∈ Finset.Icc 1 N then h k hk x.1 else 0 := by
      have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hm_le_N
      calc (m : ℝ)
          = ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        _ ≤ ∑ k ∈ Finset.Icc 1 m, if hk : k ∈ Finset.Icc 1 N then h k hk x.1 else 0 := by
            apply Finset.sum_le_sum
            intro k hkm
            have hkN : k ∈ Finset.Icc 1 N := hsub hkm
            have hkm' : k ≤ m := (Finset.mem_Icc.mp hkm).2
            have hle_gx : (k : ℝ) / (N : ℝ) ≤ g x := by
              rw [div_le_iff₀ hNpos]
              have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm'
              linarith
            simp only [hkN, ↓reduceDIte]
            rw [h1 k hkN x hle_gx]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, if hk : k ∈ Finset.Icc 1 N then h k hk x.1 else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro k hkN _
            simpa [hkN] using (hb k hkN x.1).1
    have hupper : (∑ k ∈ Finset.Icc 1 N, if hk : k ∈ Finset.Icc 1 N then h k hk x.1 else 0) ≤
        (m : ℝ) + 1 := by
      calc (∑ k ∈ Finset.Icc 1 N, if hk : k ∈ Finset.Icc 1 N then h k hk x.1 else 0)
          ≤ ∑ k ∈ Finset.Icc 1 N, if k ≤ m + 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_le_sum
            intro k hkN
            simp only [hkN, ↓reduceDIte]
            split_ifs with hkm
            · exact (hb k hkN x.1).2
            · have hgt : m + 1 < k := Nat.lt_of_not_ge hkm
              have hge_m1 : m + 1 ≤ k - 1 := by omega
              have hgx_le : g x ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) := by
                rw [le_div_iff₀ hNpos]
                have : (m : ℝ) + 1 ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hge_m1
                linarith
              rw [h0 k hkN x hgx_le]
        _ = ((Finset.Icc 1 N).filter (fun k => k ≤ m + 1)).card := by
            rw [Finset.sum_boole]
        _ ≤ (Finset.Icc 1 (m + 1)).card := by
            exact_mod_cast Finset.card_le_card (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
              exact ⟨hk.1.1, hk.2⟩)
        _ = (m : ℝ) + 1 := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
    have hF_ge : (m : ℝ) / (N : ℝ) ≤ F x.1 := by
      dsimp only [F]; rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlower (le_of_lt hNpos)
    have hF_le : F x.1 ≤ ((m : ℝ) + 1) / (N : ℝ) := by
      dsimp only [F]; rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hupper (le_of_lt hNpos)
    have hgx_ge : (m : ℝ) / (N : ℝ) ≤ g x := (div_le_iff₀ hNpos).mpr hm_le
    have hgx_le : g x ≤ ((m : ℝ) + 1) / (N : ℝ) := (le_div_iff₀ hNpos).mpr (le_of_lt hlt_m1)
    rw [abs_le]
    constructor
    · have : ((m : ℝ) + 1) / (N : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
      linarith
    · have : ((m : ℝ) + 1) / (N : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
      linarith

private lemma levin_separate_pair {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X]
    {r : X → X → Prop} [IsPreorder X r] (hG : HasClosedGraph r)
    {a b : X} (hba : ¬ r b a) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x y, r x y → u x ≤ u y) ∧ u a < u b := by
  classical
  let Kbase : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨na, hna⟩ := Kbase.exists_mem a
  obtain ⟨nb, hnb⟩ := Kbase.exists_mem b
  let n0 := max na nb
  let K : ℕ → Set X := fun n => Kbase (n0 + n)
  have hK_comp : ∀ n, IsCompact (K n) := fun n => Kbase.isCompact (n0 + n)
  have hK_closed : ∀ n, IsClosed (K n) := fun n => (hK_comp n).isClosed
  have hK_sub : ∀ n, K n ⊆ K (n + 1) := fun n => Kbase.subset_succ (n0 + n)
  have hK_int : ∀ n, K n ⊆ interior (K (n + 1)) := fun n => Kbase.subset_interior_succ (n0 + n)
  have hK_mono : ∀ {m n}, m ≤ n → K m ⊆ K n := fun h => Kbase.subset (Nat.add_le_add_left h n0)
  have ha0 : a ∈ K 0 := Kbase.subset (le_max_left na nb) hna
  have hb0 : b ∈ K 0 := Kbase.subset (le_max_right na nb) hnb
  have hK_cover : ∀ x : X, ∃ n, x ∈ K n := fun x => by
    obtain ⟨m, hm⟩ := Kbase.exists_mem x
    exact ⟨m, Kbase.subset (Nat.le_add_left m n0) hm⟩
  have hG_sub : ∀ n, IsClosed {p : K n × K n | r p.1.1 p.2.1} := fun n =>
    hG.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
  have hf0_ex : ∃ f0 : K 0 → ℝ, Continuous f0 ∧ (∀ x, 0 ≤ f0 x ∧ f0 x ≤ 1) ∧
      (∀ x y : K 0, r x.1 y.1 → f0 x ≤ f0 y) ∧ f0 ⟨a, ha0⟩ = 0 ∧ f0 ⟨b, hb0⟩ = 1 := by
    have : CompactSpace (K 0) := isCompact_iff_compactSpace.mp (hK_comp 0)
    have : IsPreorder (K 0) (fun x y : K 0 => r x.1 y.1) :=
      { refl := fun x => refl_of r x.1
        trans := fun _ _ _ h1 h2 => trans_of r h1 h2 }
    let A : Set (K 0) := {x | r x.1 a}
    let B : Set (K 0) := {x | r b x.1}
    have hAc : IsClosed A :=
      (hG_sub 0).preimage (continuous_id.prodMk (continuous_const (y := (⟨a, ha0⟩ : K 0))))
    have hBc : IsClosed B :=
      (hG_sub 0).preimage ((continuous_const (y := (⟨b, hb0⟩ : K 0))).prodMk continuous_id)
    have hAd : IsDec (fun x y : K 0 => r x.1 y.1) A := fun x hx y hyx => trans_of r hyx hx
    have hBi : IsInc (fun x y : K 0 => r x.1 y.1) B := fun x hx y hxy => trans_of r hx hxy
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxa hbx
      exact hba (trans_of r hbx hxa)
    obtain ⟨f0, hc, hb, hm, h0, h1⟩ := nachbin_separation (hG_sub 0) hAc hBc hAd hBi hdisj
    exact ⟨f0, hc, hb, hm, h0 ⟨a, ha0⟩ (refl_of r a), h1 ⟨b, hb0⟩ (refl_of r b)⟩
  let Step (n : ℕ) := {f : K n → ℝ // Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    (∀ x y : K n, r x.1 y.1 → f x ≤ f y)}
  let step0 : Step 0 := ⟨hf0_ex.choose, hf0_ex.choose_spec.1, hf0_ex.choose_spec.2.1,
    hf0_ex.choose_spec.2.2.1⟩
  have hstep_next : ∀ n (fn : Step n), ∃ fn1 : Step (n + 1),
      ∀ x : K n, |fn1.1 ⟨x.1, hK_sub n x.2⟩ - fn.1 x| ≤ 1 / (2 ^ (n + 3) : ℝ) := by
    intro n fn
    have : CompactSpace (K (n + 1)) := isCompact_iff_compactSpace.mp (hK_comp (n + 1))
    have : IsPreorder (K (n + 1)) (fun x y : K (n + 1) => r x.1 y.1) :=
      { refl := fun x => refl_of r x.1
        trans := fun _ _ _ h1 h2 => trans_of r h1 h2 }
    let Kn_in : Set (K (n + 1)) := {z | z.1 ∈ K n}
    have hKn_cl : IsClosed Kn_in := (hK_closed n).preimage continuous_subtype_val
    let g : Kn_in → ℝ := fun z => fn.1 ⟨z.1.1, z.2⟩
    have hg_cont : Continuous g := by
      have hmap : Continuous (fun z : Kn_in => (⟨z.1.1, z.2⟩ : K n)) :=
        continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
      exact fn.2.1.comp hmap
    have hN : 1 ≤ 2 ^ (n + 3) := Nat.one_le_two_pow
    obtain ⟨F, hFc, hFb, hFm, hFapp⟩ :=
      nachbin_approx_extend (r := fun x y : K (n + 1) => r x.1 y.1) (hG_sub (n + 1))
        hKn_cl hg_cont (fun z => fn.2.2.1 ⟨z.1.1, z.2⟩)
        (fun x y hxy => fn.2.2.2 ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ hxy) hN
    refine ⟨⟨F, hFc, hFb, hFm⟩, fun x => ?_⟩
    have h := hFapp ⟨⟨x.1, hK_sub n x.2⟩, x.2⟩
    simpa [g] using h
  let seq : ∀ n, Step n := fun n =>
    Nat.rec step0 (fun k fk => (hstep_next k fk).choose) n
  have hseq_diff : ∀ n (x : K n),
      |(seq (n + 1)).1 ⟨x.1, hK_sub n x.2⟩ - (seq n).1 x| ≤ 1 / (2 ^ (n + 3) : ℝ) := fun n x =>
    (hstep_next n (seq n)).choose_spec x
  let F : ℕ → X → ℝ := fun n x => if hx : x ∈ K n then (seq n).1 ⟨x, hx⟩ else 0
  have hF_diff : ∀ n x, x ∈ K n → |F (n + 1) x - F n x| ≤ 1 / (2 ^ (n + 3) : ℝ) := by
    intro n x hx
    have hx1 : x ∈ K (n + 1) := hK_sub n hx
    simp only [F, hx, hx1, ↓reduceDIte]
    exact hseq_diff n ⟨x, hx⟩
  have hF_cauchy : ∀ {m n k} {x}, m ≤ n → n ≤ k → x ∈ K m →
      |F k x - F n x| ≤ 1 / (2 ^ (n + 2) : ℝ) := by
    intro m n k x hmn hnk hxm
    have hbound : ∀ d, |F (n + d) x - F n x| ≤
        (1 / (2 ^ (n + 2) : ℝ)) - (1 / (2 ^ (n + d + 2) : ℝ)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hxnd : x ∈ K (n + d) := hK_mono (by omega) hxm
        have hstep := hF_diff (n + d) x hxnd
        have htri : |F (n + (d + 1)) x - F n x| ≤
            |F (n + d + 1) x - F (n + d) x| + |F (n + d) x - F n x| := by
          have : F (n + (d + 1)) x - F n x =
              (F (n + d + 1) x - F (n + d) x) + (F (n + d) x - F n x) := by ring
          rw [this]; exact abs_add_le _ _
        have halg : (1 : ℝ) / (2 ^ (n + d + 3) : ℝ) +
            ((1 : ℝ) / (2 ^ (n + 2) : ℝ) - (1 : ℝ) / (2 ^ (n + d + 2) : ℝ)) =
            (1 : ℝ) / (2 ^ (n + 2) : ℝ) - (1 : ℝ) / (2 ^ (n + (d + 1) + 2) : ℝ) := by
          have h1 : n + (d + 1) + 2 = n + d + 3 := by omega
          rw [h1, show n + d + 3 = (n + d + 2) + 1 by omega, pow_succ]
          field_simp; ring
        linarith
    have hkd : k = n + (k - n) := (Nat.add_sub_cancel' hnk).symm
    rw [hkd]
    have hb := hbound (k - n)
    have hpos : (0 : ℝ) ≤ 1 / (2 ^ (n + (k - n) + 2) : ℝ) := by positivity
    linarith
  have hconv : ∀ x : X, ∃ L : ℝ, Tendsto (fun n => F n x) atTop (𝓝 L) := by
    intro x
    obtain ⟨m, hm⟩ := hK_cover x
    have hcau : CauchySeq (fun n => F n x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max m N, fun k hk l hl => ?_⟩
      wlog hkl : l ≤ k generalizing k l
      · rw [dist_comm]; exact this l hl k hk (le_of_not_ge hkl)
      have hml : m ≤ l := le_trans (le_max_left m N) hl
      have hNl : N ≤ l := le_trans (le_max_right m N) hl
      rw [Real.dist_eq]
      calc |F k x - F l x|
          ≤ 1 / (2 ^ (l + 2) : ℝ) := hF_cauchy hml hkl hm
        _ ≤ (1 / 2 : ℝ) ^ N := by
            rw [one_div_pow]
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : N ≤ l + 2)
        _ < ε := hN
    exact cauchySeq_tendsto_of_complete hcau
  let u : X → ℝ := fun x => (hconv x).choose
  have hu_tendsto : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (u x)) := fun x => (hconv x).choose_spec
  have hu_diff : ∀ {m n} {x}, m ≤ n → x ∈ K m → |u x - F n x| ≤ 1 / (2 ^ (n + 2) : ℝ) := by
    intro m n x hmn hxm
    have hcl : IsClosed (Metric.closedBall (F n x) (1 / (2 ^ (n + 2) : ℝ))) :=
      Metric.isClosed_closedBall
    have hev : ∀ᶠ k in atTop, F k x ∈ Metric.closedBall (F n x) (1 / (2 ^ (n + 2) : ℝ)) := by
      filter_upwards [eventually_ge_atTop n] with k hnk
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hF_cauchy hmn hnk hxm
    have hmem := hcl.mem_of_tendsto (hu_tendsto x) hev
    rwa [Metric.mem_closedBall, Real.dist_eq] at hmem
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := hK_cover x
    have hcontOn : ContinuousOn u (K (m + 1)) := by
      have hunif : TendstoUniformlyOn F u atTop (K (m + 1)) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        filter_upwards [eventually_ge_atTop (max (m + 1) N)] with n hn y hy
        rw [Real.dist_eq]
        calc |u y - F n y|
            ≤ 1 / (2 ^ (n + 2) : ℝ) := hu_diff (le_trans (le_max_left _ _) hn) hy
          _ ≤ (1 / 2 : ℝ) ^ N := by
              rw [one_div_pow]
              apply one_div_le_one_div_of_le (by positivity)
              have hNn : N ≤ n := le_trans (le_max_right _ _) hn
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : N ≤ n + 2)
          _ < ε := hN
      apply hunif.continuousOn
      apply Filter.Eventually.frequently
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : K (m + 1) ⊆ K n := hK_mono hn
      have heq : (K (m + 1)).domRestrict (F n) =
          fun z : K (m + 1) => (seq n).1 ⟨z.1, hsub z.2⟩ := by
        ext z
        simp [Set.domRestrict, F, hsub z.2]
      rw [heq]
      exact (seq n).2.1.comp (continuous_subtype_val.subtype_mk _)
    exact hcontOn.continuousAt (mem_interior_iff_mem_nhds.mp (hK_int m hm))
  · intro x
    obtain ⟨m, hm⟩ := hK_cover x
    constructor
    · apply ge_of_tendsto (hu_tendsto x)
      filter_upwards [eventually_ge_atTop m] with n hn
      have hxn : x ∈ K n := hK_mono hn hm
      simp only [F, hxn, ↓reduceDIte]
      exact ((seq n).2.2.1 ⟨x, hxn⟩).1
    · apply le_of_tendsto (hu_tendsto x)
      filter_upwards [eventually_ge_atTop m] with n hn
      have hxn : x ∈ K n := hK_mono hn hm
      simp only [F, hxn, ↓reduceDIte]
      exact ((seq n).2.2.1 ⟨x, hxn⟩).2
  · intro x y hxy
    obtain ⟨mx, hmx⟩ := hK_cover x
    obtain ⟨my, hmy⟩ := hK_cover y
    apply le_of_tendsto_of_tendsto (hu_tendsto x) (hu_tendsto y)
    filter_upwards [eventually_ge_atTop (max mx my)] with n hn
    have hxn : x ∈ K n := hK_mono (le_trans (le_max_left _ _) hn) hmx
    have hyn : y ∈ K n := hK_mono (le_trans (le_max_right _ _) hn) hmy
    simp only [F, hxn, hyn, ↓reduceDIte]
    exact (seq n).2.2.2 ⟨x, hxn⟩ ⟨y, hyn⟩ hxy
  · have ha_diff := hu_diff (le_refl 0) ha0
    have hb_diff := hu_diff (le_refl 0) hb0
    have hFa : F 0 a = 0 := by
      simp only [F, ha0, ↓reduceDIte, seq, step0]
      exact hf0_ex.choose_spec.2.2.2.1
    have hFb : F 0 b = 1 := by
      simp only [F, hb0, ↓reduceDIte, seq, step0]
      exact hf0_ex.choose_spec.2.2.2.2
    rw [hFa, sub_zero, abs_le] at ha_diff
    rw [hFb, abs_le] at hb_diff
    norm_num at ha_diff hb_diff
    linarith

private lemma levin_extension {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] (r : X → X → Prop)
    (hr : IsPreorder X r) (hG : HasClosedGraph r) :
    ∃ s, IsContinuousCompleteExtension r s := by
  classical
  have : IsPreorder X r := hr
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  let P : Set (Set X × Set X) :=
    {p ∈ B ×ˢ B | ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x y, r x y → u x ≤ u y) ∧ (∀ x ∈ p.1, ∀ y ∈ p.2, u x < u y)}
  have hP_cnt : P.Countable := (hB_cnt.prod hB_cnt).mono (fun _ hp => hp.1)
  have hP_surj : ∃ seq : ℕ → (X → ℝ),
      (∀ n, Continuous (seq n) ∧ (∀ x, 0 ≤ seq n x ∧ seq n x ≤ 1) ∧
        (∀ x y, r x y → seq n x ≤ seq n y)) ∧
      (∀ p ∈ P, ∃ n, ∀ x ∈ p.1, ∀ y ∈ p.2, seq n x < seq n y) := by
    by_cases hPe : P.Nonempty
    · obtain ⟨e, he⟩ := hP_cnt.exists_eq_range hPe
      let choose_u : Set X × Set X → (X → ℝ) := fun p =>
        if hp : p ∈ P then hp.2.choose else fun _ => 0
      refine ⟨fun n => choose_u (e n), ?_, ?_⟩
      · intro n
        have hen : e n ∈ P := by rw [he]; exact Set.mem_range_self n
        simp only [choose_u, hen, ↓reduceDIte]
        exact ⟨hen.2.choose_spec.1, hen.2.choose_spec.2.1, hen.2.choose_spec.2.2.1⟩
      · intro p hp
        rw [he] at hp
        obtain ⟨n, rfl⟩ := hp
        have hen : e n ∈ P := by rw [he]; exact Set.mem_range_self n
        refine ⟨n, ?_⟩
        simp only [choose_u, hen, ↓reduceDIte]
        exact hen.2.choose_spec.2.2.2
    · rw [Set.not_nonempty_iff_eq_empty] at hPe
      refine ⟨fun _ _ => 0, fun _ => ⟨continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun _ _ _ => le_rfl⟩, fun p hp => by rw [hPe] at hp; exact False.elim hp⟩
  obtain ⟨seq, hseq, hseq_cov⟩ := hP_surj
  let w : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hw_pos : ∀ n, 0 < w n := fun n => by positivity
  have hw_sum : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let U : X → ℝ := fun x => ∑' n : ℕ, w n * seq n x
  have hU_cont : Continuous U := by
    apply continuous_tsum (f := fun n x => w n * seq n x) (fun n => continuous_const.mul (hseq n).1) hw_sum
    intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (hw_pos n)) ((hseq n).2.1 x).1)]
    nlinarith [hw_pos n, ((hseq n).2.1 x).2]
  have hterm_sum : ∀ x, Summable (fun n => w n * seq n x) := fun x =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (le_of_lt (hw_pos n)) ((hseq n).2.1 x).1)
      (fun n => by nlinarith [hw_pos n, ((hseq n).2.1 x).2]) hw_sum
  have hU_mono : ∀ x y, r x y → U x ≤ U y := by
    intro x y hxy
    exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left ((hseq n).2.2 x y hxy)
      (le_of_lt (hw_pos n))) (hterm_sum x) (hterm_sum y)
  have hU_strict : ∀ x y, StrictRel r x y → U x < U y := by
    intro x y ⟨hxy, hyx⟩
    obtain ⟨u, hu_c, hu_b, hu_m, hu_lt⟩ := levin_separate_pair hG hyx
    let mid := (u x + u y) / 2
    have hOx : IsOpen {z | u z < mid} := isOpen_lt hu_c continuous_const
    have hOy : IsOpen {z | mid < u z} := isOpen_lt continuous_const hu_c
    have hxO : x ∈ {z | u z < mid} := by change u x < mid; dsimp only [mid]; linarith
    have hyO : y ∈ {z | mid < u z} := by change mid < u y; dsimp only [mid]; linarith
    obtain ⟨Ux, hUxB, hxUx, hUxSub⟩ := hB_basis.isOpen_iff.mp hOx x hxO
    obtain ⟨Uy, hUyB, hyUy, hUySub⟩ := hB_basis.isOpen_iff.mp hOy y hyO
    have hpP : (Ux, Uy) ∈ P :=
      ⟨⟨hUxB, hUyB⟩, u, hu_c, hu_b, hu_m, fun a ha b hb => lt_trans (hUxSub ha) (hUySub hb)⟩
    obtain ⟨n0, hn0⟩ := hseq_cov (Ux, Uy) hpP
    exact Summable.tsum_lt_tsum (i := n0)
      (fun n => mul_le_mul_of_nonneg_left ((hseq n).2.2 x y hxy) (le_of_lt (hw_pos n)))
      (mul_lt_mul_of_pos_left (hn0 x hxUx y hyUy) (hw_pos n0))
      (hterm_sum x) (hterm_sum y)
  let s : X → X → Prop := fun x y => U x ≤ U y
  have hs_pre : IsPreorder X s :=
    { refl := fun _ => le_rfl
      trans := fun _ _ _ => le_trans }
  have hs_comp : IsComplete s := fun x y => le_total (U x) (U y)
  have hs_cg : HasClosedGraph s := isClosed_le (hU_cont.comp continuous_fst) (hU_cont.comp continuous_snd)
  refine ⟨s, hs_pre, hs_comp, ⟨hU_mono, fun x y hxy => ⟨hU_mono x y hxy.1, not_le_of_gt (hU_strict x y hxy)⟩⟩,
    hs_cg, (closedSections_iff_closedGraph s hs_pre hs_comp).mpr hs_cg⟩

private lemma r2_closedGraph_of_closedSections (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (hr : IsPreorder (ℝ × ℝ) r)
    (hmono : ∀ x y : ℝ × ℝ, y.1 ≤ x.1 → y.2 ≤ x.2 → r x y)
    (hcs : HasClosedSections r) : HasClosedGraph r := by
  have : IsPreorder (ℝ × ℝ) r := hr
  apply IsSeqClosed.isClosed
  intro p ⟨x, y⟩ hp htend
  have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp htend
  have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp htend
  have h21 : Tendsto (fun n => (p n).2.1) atTop (𝓝 y.1) := (continuous_fst.tendsto _).comp h2
  have h22 : Tendsto (fun n => (p n).2.2) atTop (𝓝 y.2) := (continuous_snd.tendsto _).comp h2
  let yk : ℕ → ℝ × ℝ := fun k => (y.1 - 1 / ((k : ℝ) + 1), y.2 - 1 / ((k : ℝ) + 1))
  have hr_yk : ∀ k : ℕ, r x (yk k) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev1 : ∀ᶠ n in atTop, y.1 - 1 / ((k : ℝ) + 1) < (p n).2.1 :=
      h21.eventually (Ioi_mem_nhds (by linarith))
    have hev2 : ∀ᶠ n in atTop, y.2 - 1 / ((k : ℝ) + 1) < (p n).2.2 :=
      h22.eventually (Ioi_mem_nhds (by linarith))
    have hev : ∀ᶠ n in atTop, (p n).1 ∈ {u : ℝ × ℝ | r u (yk k)} := by
      filter_upwards [hev1, hev2] with n hn1 hn2
      exact trans_of r (hp n) (hmono (p n).2 (yk k) (le_of_lt hn1) (le_of_lt hn2))
    exact (hcs (yk k)).1.mem_of_tendsto h1 hev
  have hyk_tend : Tendsto yk atTop (𝓝 y) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1' : Tendsto (fun k : ℕ => y.1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 y.1) := by
      simpa using tendsto_const_nhds.sub hinv
    have h2' : Tendsto (fun k : ℕ => y.2 - 1 / ((k : ℝ) + 1)) atTop (𝓝 y.2) := by
      simpa using tendsto_const_nhds.sub hinv
    exact h1'.prodMk_nhds h2'
  exact (hcs x).2.mem_of_tendsto hyk_tend (Eventually.of_forall hr_yk)

private lemma r2_example (f : ℝ × ℝ → ℝ) (_hf_cont : Continuous f)
    (_hf_mono : ∀ x y : ℝ × ℝ, y.1 ≤ x.1 → y.2 ≤ x.2 → f y ≤ f x)
    (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) (hr : IsPreorder (ℝ × ℝ) r)
    (hcond : SatisfiesExampleConditions f r) (hcs : HasClosedSections r) :
    HasClosedGraph r ∧ ∃ s, IsContinuousCompleteExtension r s := by
  have hcg : HasClosedGraph r := r2_closedGraph_of_closedSections r hr hcond.1 hcs
  exact ⟨hcg, levin_extension r hr hcg⟩

private lemma counterexample_Icc :
    ∃ r : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Prop,
      IsPreorder (Set.Icc (0 : ℝ) 1) r ∧ HasClosedSections r ∧
      ¬ ∃ s, IsContinuousCompleteExtension r s := by
  let I := Set.Icc (0 : ℝ) 1
  let z0 : I := ⟨0, by simp [I]⟩
  let z1 : I := ⟨1, by simp [I]⟩
  let a : ℕ → I := fun n => ⟨1 / (3 * ((n : ℝ) + 1)), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let b : ℕ → I := fun n => ⟨1 - 1 / (3 * ((n : ℝ) + 1)), by
    have hpos : (0 : ℝ) < 1 / (3 * ((n : ℝ) + 1)) := by positivity
    have hle : 1 / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor <;> linarith⟩
  have ha_bounds : ∀ n, 0 < (a n).1 ∧ (a n).1 ≤ 1 / 3 := fun n => by
    refine ⟨by dsimp [a]; positivity, ?_⟩
    dsimp [a]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb_bounds : ∀ n, 2 / 3 ≤ (b n).1 ∧ (b n).1 < 1 := fun n => by
    have h := ha_bounds n
    constructor <;> dsimp [b, a] at * <;> linarith
  have ha_inj : Function.Injective a := by
    intro m n h
    have hval : (a m).1 = (a n).1 := congrArg Subtype.val h
    dsimp [a] at hval
    have h1 : 3 * ((m : ℝ) + 1) = 3 * ((n : ℝ) + 1) := by
      have hm : (3 * ((m : ℝ) + 1)) ≠ 0 := by positivity
      have hn : (3 * ((n : ℝ) + 1)) ≠ 0 := by positivity
      field_simp at hval; linarith
    have : (m : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast this
  have hb_inj : Function.Injective b := by
    intro m n h
    have hval : (b m).1 = (b n).1 := congrArg Subtype.val h
    dsimp [b] at hval
    apply ha_inj
    apply Subtype.ext
    dsimp [a]; linarith
  let r : I → I → Prop := fun x y =>
    x = y ∨ (x = z0 ∧ y = z1) ∨ ∃ n : ℕ, x = b n ∧ y = a n
  have hpre : IsPreorder I r :=
    { refl := fun _ => Or.inl rfl
      trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩
        · exact hyz
        · rcases hyz with rfl | ⟨h01, _⟩ | ⟨m, h1b, _⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · have : (1 : ℝ) = 0 := congrArg Subtype.val h01
            norm_num at this
          · have := congrArg Subtype.val h1b
            linarith [(hb_bounds m).2]
        · rcases hyz with rfl | ⟨ha0, _⟩ | ⟨m, hab, _⟩
          · exact Or.inr (Or.inr ⟨n, rfl, rfl⟩)
          · have := congrArg Subtype.val ha0
            linarith [(ha_bounds n).1]
          · have := congrArg Subtype.val hab
            linarith [(ha_bounds n).2, (hb_bounds m).1] }
  have hcs : HasClosedSections r := by
    intro x
    constructor
    · have hfin : {y : I | r y x}.Finite := by
        have hsub : {y : I | r y x} ⊆ ({x, z0} : Set I) ∪ {y : I | ∃ n, y = b n ∧ x = a n} := by
          rintro y (rfl | ⟨rfl, _⟩ | ⟨n, rfl, rfl⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨n, rfl, rfl⟩
        apply Set.Finite.subset _ hsub
        apply Set.Finite.union (by simp)
        by_cases hx : ∃ n, x = a n
        · obtain ⟨n0, rfl⟩ := hx
          refine (Set.finite_singleton (b n0)).subset ?_
          rintro y ⟨n, rfl, hn⟩
          rw [ha_inj hn]
          rfl
        · refine Set.finite_empty.subset ?_
          rintro y ⟨n, _, rfl⟩
          exact hx ⟨n, rfl⟩
      exact hfin.isClosed
    · have hfin : {y : I | r x y}.Finite := by
        have hsub : {y : I | r x y} ⊆ ({x, z1} : Set I) ∪ {y : I | ∃ n, x = b n ∧ y = a n} := by
          rintro y (rfl | ⟨_, rfl⟩ | ⟨n, rfl, rfl⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨n, rfl, rfl⟩
        apply Set.Finite.subset _ hsub
        apply Set.Finite.union (by simp)
        by_cases hx : ∃ n, x = b n
        · obtain ⟨n0, rfl⟩ := hx
          refine (Set.finite_singleton (a n0)).subset ?_
          rintro y ⟨n, hn, rfl⟩
          rw [hb_inj hn]
          rfl
        · refine Set.finite_empty.subset ?_
          rintro y ⟨n, rfl, _⟩
          exact hx ⟨n, rfl⟩
      exact hfin.isClosed
  refine ⟨r, hpre, hcs, ?_⟩
  rintro ⟨s, _, _, ⟨hweak, hstrict⟩, hcg, _⟩
  have h10 : StrictRel r z0 z1 := by
    refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rintro (h | ⟨h1, _⟩ | ⟨n, h1, _⟩)
    · have : (1 : ℝ) = 0 := congrArg Subtype.val h; norm_num at this
    · have : (1 : ℝ) = 0 := congrArg Subtype.val h1; norm_num at this
    · have := congrArg Subtype.val h1; linarith [(hb_bounds n).2]
  have hns : ¬ s z1 z0 := (hstrict z0 z1 h10).2
  have ha_tend : Tendsto a atTop (𝓝 z0) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ => (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    refine h0.congr (fun n => ?_)
    dsimp [a]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hb_tend : Tendsto b atTop (𝓝 z1) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ => 1 - (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 / 3 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    refine h0.congr (fun n => ?_)
    dsimp [b]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hmem : (z1, z0) ∈ {p : I × I | s p.1 p.2} :=
    hcg.mem_of_tendsto (hb_tend.prodMk_nhds ha_tend)
      (Eventually.of_forall fun n => hweak (b n) (a n) (Or.inr (Or.inr ⟨n, rfl, rfl⟩)))
  exact hns hmem

private lemma counterexample_cube :
    ∃ r : (ℝ → Set.Icc (0 : ℝ) 1) → (ℝ → Set.Icc (0 : ℝ) 1) → Prop,
      IsPreorder (ℝ → Set.Icc (0 : ℝ) 1) r ∧ HasClosedGraph r ∧
      ¬ ∃ s, IsContinuousCompleteExtension r s := by
  classical
  let I := Set.Icc (0 : ℝ) 1
  let Q := ℝ → I
  let z0 : I := ⟨0, by simp [I]⟩
  let z1 : I := ⟨1, by simp [I]⟩
  let r : Q → Q → Prop := fun x y => ∀ i : ℝ, (x i).1 ≤ (y i).1
  have hpre : IsPreorder Q r :=
    { refl := fun _ _ => le_rfl
      trans := fun _ _ _ h1 h2 i => le_trans (h1 i) (h2 i) }
  have hcg : HasClosedGraph r := by
    change IsClosed {p : Q × Q | ∀ i : ℝ, (p.1 i).1 ≤ (p.2 i).1}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  refine ⟨r, hpre, hcg, ?_⟩
  rintro ⟨s, _, total, ⟨_, strict⟩, closed, _⟩
  let zeroQ : Q := fun _ => z0
  let e : ℝ → Q := fun i j => if i = j then z1 else z0
  have pos : ∀ i : ℝ, StrictRel r zeroQ (e i) := by
    intro i
    refine ⟨fun j => ?_, fun he => ?_⟩
    · by_cases hij : i = j <;> simp [zeroQ, e, z0, z1, hij]
    · have bad := he i
      simp [zeroQ, e, z0, z1] at bad
      norm_num at bad
  have lim : Tendsto e cofinite (𝓝 zeroQ) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [show ({j} : Set ℝ)ᶜ ∈ (cofinite : Filter ℝ) by simp] with i hi
    simp [zeroQ, e, show i ≠ j from hi]
  let up : ℝ → Set ℝ := fun i => {j : ℝ | s (e i) (e j)}
  have fin : ∀ i : ℝ, (up i).Finite := by
    intro i
    have ho : IsOpen {x : Q | ¬ s (e i) x} :=
      closed.isOpen_compl.preimage (continuous_const.prodMk continuous_id)
    have hm := lim (ho.mem_nhds (show zeroQ ∈ {x : Q | ¬ s (e i) x} from (strict _ _ (pos i)).2))
    change (e ⁻¹' {x : Q | ¬ s (e i) x})ᶜ.Finite at hm
    simpa [up, Set.preimage, Set.compl_ofPred] using hm
  have cnt := Set.countable_iUnion fun n : ℕ => (fin (n : ℝ)).countable
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i ∉ ⋃ n : ℕ, up (n : ℝ) := by
    by_contra! hall
    exact Set.not_countable_univ (α := ℝ) (cnt.mono fun i _ => hall i)
  have sub : Set.range (fun n : ℕ => (n : ℝ)) ⊆ up i := by
    rintro _ ⟨n, rfl⟩
    exact (total _ _).resolve_right fun hn => hi (Set.mem_iUnion.mpr ⟨n, hn⟩)
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))) ((fin i).subset sub)

end OMA.P_mo_422347_c3

open OMA.S_mo_422347_c3 OMA.P_mo_422347_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_422347_c3.main :=
  ⟨fun _ _ s hs hcomp => closedSections_iff_closedGraph s hs hcomp,
   fun _ _ _ _ _ r hr hG => levin_extension r hr hG,
   r2_example,
   counterexample_Icc,
   counterexample_cube⟩
