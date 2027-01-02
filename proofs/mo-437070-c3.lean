import OMAStatements.S_mo_437070_c3

/-!
Proof of the complete structure and classification theorem for finitely generated
profinite abelian groups (`mo-437070-c3`).

Method:
1. Show that for a topologically `d`-generated profinite abelian group `G`, every subgroup
   `N • G` (`N > 0`) is clopen of index at most `N ^ d`, and that the canonical map
   `G → ∏_p lim_k (G / p^k G)` is a topological group isomorphism (injectivity via open normal
   subgroups and prime-power gcd linear combinations; surjectivity via compactness and CRT).
2. Endow each pro-`p` factor `ProP G p` with a continuous `ℤ_[p]`-module structure, show it is
   finitely generated over `ℤ_[p]`, apply Mathlib's PID structure theorem over the DVR `ℤ_[p]`,
   upgrade the isomorphism to a homeomorphism via compact-to-Hausdorff continuity, and bound
   the number of factors using `|G / p G| ≤ p ^ d`.
3. Convert between uniformly bounded primary invariants `(r, m)` and canonical monotone chains
   of nonzero supernatural numbers `(k, n)`, prove topological generation of procyclic groups
   by CRT, and establish uniqueness of both invariant systems from the cardinalities of
   `G / p^n G`.
-/

namespace OMA.P_mo_437070_c3

open OMA.S_mo_437070_c3
open scoped Topology DirectSum

/-! Section 1: Basic instances, CRT, and procyclic topological generation -/

private instance instNeZeroPrimePow (p : Nat.Primes) (e : ℕ) : NeZero (p.1 ^ e) :=
  ⟨pow_ne_zero e p.2.ne_zero⟩

private lemma padicInt_totallyDisconnectedSpace (p : Nat.Primes) :
    TotallyDisconnectedSpace ℤ_[p.1] := by
  have : NonarchimedeanAddGroup ℤ_[p.1] := IsUltrametricDist.nonarchimedeanAddGroup
  have : TotallySeparatedSpace ℤ_[p.1] := NonarchimedeanAddGroup.instTotallySeparated
  exact TotallySeparatedSpace.totallyDisconnectedSpace ℤ_[p.1]

private lemma primePowerFactor_isTopologicalAddGroup (p : Nat.Primes) :
    ∀ ν : ℕ∞, IsTopologicalAddGroup (PrimePowerFactor p ν)
  | ⊤ => inferInstanceAs (IsTopologicalAddGroup ℤ_[p.1])
  | (e : ℕ) => inferInstanceAs (IsTopologicalAddGroup (ZMod (p.1 ^ e)))

private lemma primePowerFactor_compactSpace (p : Nat.Primes) :
    ∀ ν : ℕ∞, CompactSpace (PrimePowerFactor p ν)
  | ⊤ => inferInstanceAs (CompactSpace ℤ_[p.1])
  | (e : ℕ) => inferInstanceAs (CompactSpace (ZMod (p.1 ^ e)))

private lemma primePowerFactor_t2Space (p : Nat.Primes) :
    ∀ ν : ℕ∞, T2Space (PrimePowerFactor p ν)
  | ⊤ => inferInstanceAs (T2Space ℤ_[p.1])
  | (e : ℕ) => inferInstanceAs (T2Space (ZMod (p.1 ^ e)))

private lemma primePowerFactor_totallyDisconnectedSpace (p : Nat.Primes) :
    ∀ ν : ℕ∞, TotallyDisconnectedSpace (PrimePowerFactor p ν)
  | ⊤ => padicInt_totallyDisconnectedSpace p
  | (e : ℕ) => inferInstanceAs (TotallyDisconnectedSpace (ZMod (p.1 ^ e)))

private lemma primaryModel_topological_props (r : Nat.Primes → ℕ) (m : Nat.Primes → (ℕ+ →₀ ℕ)) :
    IsTopologicalAddGroup (PrimaryModel r m) ∧
    CompactSpace (PrimaryModel r m) ∧
    T2Space (PrimaryModel r m) ∧
    TotallyDisconnectedSpace (PrimaryModel r m) := by
  have : ∀ p : Nat.Primes, TotallyDisconnectedSpace ℤ_[p.1] := padicInt_totallyDisconnectedSpace
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma pi_procyclic_topological_props (k : ℕ) (n : Fin k → (Nat.Primes → ℕ∞)) :
    IsTopologicalAddGroup ((i : Fin k) → Procyclic (n i)) ∧
    CompactSpace ((i : Fin k) → Procyclic (n i)) ∧
    T2Space ((i : Fin k) → Procyclic (n i)) ∧
    TotallyDisconnectedSpace ((i : Fin k) → Procyclic (n i)) := by
  have : ∀ i p, IsTopologicalAddGroup (PrimePowerFactor p (n i p)) :=
    fun i p => primePowerFactor_isTopologicalAddGroup p (n i p)
  have : ∀ i p, CompactSpace (PrimePowerFactor p (n i p)) :=
    fun i p => primePowerFactor_compactSpace p (n i p)
  have : ∀ i p, T2Space (PrimePowerFactor p (n i p)) :=
    fun i p => primePowerFactor_t2Space p (n i p)
  have : ∀ i p, TotallyDisconnectedSpace (PrimePowerFactor p (n i p)) :=
    fun i p => primePowerFactor_totallyDisconnectedSpace p (n i p)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Chinese Remainder Theorem over a finite set of distinct primes with prime-power moduli. -/
private lemma finset_crt (S : Finset Nat.Primes) (M a : Nat.Primes → ℕ) :
    ∃ c : ℕ, ∀ p ∈ S, c ≡ a p [MOD p.1 ^ M p] := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    rcases ih with ⟨c₀, hc₀⟩
    have hcop : Nat.Coprime (p.1 ^ M p) (∏ q ∈ s, q.1 ^ M q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p.1 ≠ q.1 := fun h => hp (by convert hq using 1; exact Subtype.ext h)
      exact ((Nat.coprime_primes p.2 q.2).2 hne).pow _ _
    let r := Nat.chineseRemainder hcop (a p) c₀
    refine ⟨r.1, fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hqs
    · exact r.2.1
    · exact (r.2.2.of_dvd (Finset.dvd_prod_of_mem (fun x => x.1 ^ M x) hqs)).trans (hc₀ q hqs)

private noncomputable def primePowerOne (p : Nat.Primes) :
    ∀ ν : ℕ∞, PrimePowerFactor p ν
  | ⊤ => (1 : ℤ_[p.1])
  | (e : ℕ) => (1 : ZMod (p.1 ^ e))

private lemma primePowerFactor_gen_nhds (p : Nat.Primes) :
    ∀ (ν : ℕ∞) (y : PrimePowerFactor p ν) (U : Set (PrimePowerFactor p ν)),
      U ∈ 𝓝 y → ∃ M a : ℕ, ∀ c : ℕ, c ≡ a [MOD p.1 ^ M] →
        (c : ℤ) • primePowerOne p ν ∈ U
  | ⊤, y, U, hU => by
    let y' : ℤ_[p.1] := y
    let U' : Set ℤ_[p.1] := U
    have hU' : U' ∈ 𝓝 y' := hU
    rcases Metric.mem_nhds_iff.1 hU' with ⟨ε, hε, hball⟩
    have hp_inv : ((p.1 : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
    rcases exists_pow_lt_of_lt_one hε hp_inv with ⟨N, hN⟩
    let a : ℕ := (PadicInt.toZModPow N y').val
    refine ⟨N, a, fun c hc => ?_⟩
    show ((c : ℤ) • (1 : ℤ_[p.1])) ∈ U'
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast]
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hmod : PadicInt.toZModPow N ((c : ℤ_[p.1]) - y') = 0 := by
      rw [map_sub, map_natCast, sub_eq_zero]
      have h1 : (c : ZMod (p.1 ^ N)) = (a : ZMod (p.1 ^ N)) := by
        rwa [ZMod.natCast_eq_natCast_iff]
      rw [h1, ZMod.natCast_zmod_val]
    have hmem : (c : ℤ_[p.1]) - y' ∈ Ideal.span {(p.1 : ℤ_[p.1]) ^ N} := by
      rw [← PadicInt.ker_toZModPow N]; exact hmod
    have hnorm : ‖(c : ℤ_[p.1]) - y'‖ ≤ (p.1 : ℝ) ^ (-N : ℤ) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ N).2 hmem
    have hpow : (p.1 : ℝ) ^ (-N : ℤ) = ((p.1 : ℝ)⁻¹) ^ N := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    linarith
  | (e : ℕ), y, U, hU => by
    let y' : ZMod (p.1 ^ e) := y
    change U ∈ 𝓝 y' at hU
    refine ⟨e, y'.val, fun c hc => ?_⟩
    show ((c : ℤ) • (1 : ZMod (p.1 ^ e))) ∈ U
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast]
    have h1 : (c : ZMod (p.1 ^ e)) = (y'.val : ZMod (p.1 ^ e)) := by
      rwa [ZMod.natCast_eq_natCast_iff]
    have h2 : (y'.val : ZMod (p.1 ^ e)) = y' := ZMod.natCast_zmod_val y'
    rw [h1, h2]
    exact mem_of_mem_nhds hU

/-- Every procyclic group `Procyclic ν` is topologically generated by a single element. -/
private lemma procyclic_isTopGenBy_one (ν : Nat.Primes → ℕ∞) :
    IsTopGenBy (Procyclic ν) 1 := by
  classical
  let g : Procyclic ν := fun p => primePowerOne p (ν p)
  refine ⟨fun _ => g, ?_⟩
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro y
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨S, t, ht, hSt⟩
  have hspec : ∀ p : Nat.Primes, ∃ M a : ℕ, p ∈ S → ∀ c : ℕ, c ≡ a [MOD p.1 ^ M] →
      (c : ℤ) • g p ∈ t p := by
    intro p
    by_cases hp : p ∈ S
    · rcases primePowerFactor_gen_nhds p (ν p) (y p) (t p) (ht p) with ⟨M, a, hMa⟩
      exact ⟨M, a, fun _ => hMa⟩
    · exact ⟨0, 0, fun hp' => absurd hp' hp⟩
  choose M a hMa using hspec
  rcases finset_crt S M a with ⟨c, hc⟩
  refine ⟨(c : ℤ) • g, ?_, ⟨fun _ => (c : ℤ), by simp⟩⟩
  apply hSt
  intro p hp
  exact hMa p hp c (hc p hp)

private lemma isTopGenBy_of_equiv {G H : Type} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] {d : ℕ} (e : G ≃ₜ+ H) (h : IsTopGenBy G d) :
    IsTopGenBy H d := by
  rcases h with ⟨a, ha⟩
  refine ⟨fun i => e (a i), ?_⟩
  have hcomp : (fun c : Fin d → ℤ => ∑ i, c i • e (a i)) = e ∘ (fun c : Fin d → ℤ => ∑ i, c i • a i) := by
    ext c
    simp [map_sum, map_zsmul]
  rw [hcomp]
  exact DenseRange.comp e.surjective.denseRange ha e.continuous

private lemma isTopGenBy_mono {G : Type} [AddCommGroup G] [TopologicalSpace G]
    {k d : ℕ} (hkd : k ≤ d) (h : IsTopGenBy G k) : IsTopGenBy G d := by
  rcases h with ⟨a, ha⟩
  let a' : Fin d → G := fun i => if hi : i.1 < k then a ⟨i.1, hi⟩ else 0
  refine ⟨a', ?_⟩
  have hsub : Set.range (fun c : Fin k → ℤ => ∑ i, c i • a i) ⊆
      Set.range (fun c : Fin d → ℤ => ∑ i, c i • a' i) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i => if hi : i.1 < k then c ⟨i.1, hi⟩ else 0, ?_⟩
    have hsum : (∑ i : Fin d, (if hi : i.1 < k then c ⟨i.1, hi⟩ else 0) • a' i) =
        ∑ i : Fin k, c i • a i := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin d => i.1 < k)]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 < k),
          (if hi : i.1 < k then c ⟨i.1, hi⟩ else 0) • a' i = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.1 hi).2]
      rw [h2, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hkd⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun i hi => by simp only [a', dif_pos (Finset.mem_filter.1 hi).2])
    exact hsum
  exact ha.mono hsub

private lemma pi_procyclic_isTopGenBy (k : ℕ) (n : Fin k → (Nat.Primes → ℕ∞)) :
    IsTopGenBy ((i : Fin k) → Procyclic (n i)) k := by
  classical
  have h1 : ∀ i : Fin k, ∃ g : Procyclic (n i), DenseRange (fun z : ℤ => z • g) := by
    intro i
    rcases procyclic_isTopGenBy_one (n i) with ⟨a, ha⟩
    refine ⟨a 0, ?_⟩
    have heq : (fun z : ℤ => z • a 0) = (fun c : Fin 1 → ℤ => ∑ j, c j • a j) ∘ (fun z _ => z) := by
      ext z; simp
    rw [heq]
    have hsurj : Function.Surjective (fun z : ℤ => (fun _ : Fin 1 => z)) := fun c => ⟨c 0, by ext j; simp [Fin.eq_zero j]⟩
    exact ha.comp hsurj.denseRange (by continuity)
  choose g hg using h1
  refine ⟨fun i => Pi.single i (g i), ?_⟩
  have heq : (fun c : Fin k → ℤ => ∑ i, c i • Pi.single i (g i)) =
      Pi.map (fun i (z : ℤ) => z • g i) := by
    ext c j p
    simp only [Pi.map, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [heq]
  exact DenseRange.piMap hg

/-! Section 2: Combinatorial equivalence between PrimaryModel and Procyclic products -/

private def continuousAddEquiv_piComm {α β : Type*} {M : α → β → Type*}
    [∀ a b, AddCommGroup (M a b)] [∀ a b, TopologicalSpace (M a b)] :
    ((a : α) → (b : β) → M a b) ≃ₜ+ ((b : β) → (a : α) → M a b) where
  toFun f b a := f a b
  invFun g a b := g b a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun b => continuous_pi fun a =>
    (continuous_apply b).comp (continuous_apply a)
  continuous_invFun := continuous_pi fun a => continuous_pi fun b =>
    (continuous_apply a).comp (continuous_apply b)

private def continuousAddEquiv_piCongrRight {α : Type*} {M N : α → Type*}
    [∀ a, AddCommGroup (M a)] [∀ a, TopologicalSpace (M a)]
    [∀ a, AddCommGroup (N a)] [∀ a, TopologicalSpace (N a)]
    (e : ∀ a, M a ≃ₜ+ N a) :
    ((a : α) → M a) ≃ₜ+ ((a : α) → N a) where
  toFun f a := e a (f a)
  invFun g a := (e a).symm (g a)
  left_inv f := by ext a; exact (e a).left_inv (f a)
  right_inv g := by ext a; exact (e a).right_inv (g a)
  map_add' f₁ f₂ := by ext a; exact map_add (e a) (f₁ a) (f₂ a)
  continuous_toFun := continuous_pi fun a => (e a).continuous.comp (continuous_apply a)
  continuous_invFun := continuous_pi fun a => (e a).continuous_invFun.comp (continuous_apply a)

private noncomputable def primePowerCongr (p : Nat.Primes) {u v : ℕ∞} (h : u = v) :
    PrimePowerFactor p u ≃ₜ+ PrimePowerFactor p v :=
  h ▸ ContinuousAddEquiv.refl _

private lemma primePowerCongr_symm_apply (p : Nat.Primes) {u v : ℕ∞} (h₁ h₂ : u = v)
    (x : PrimePowerFactor p u) :
    (primePowerCongr p h₁).symm (primePowerCongr p h₂ x) = x := by
  subst h₁; rfl

private lemma primePowerCongr_apply_symm (p : Nat.Primes) {u v : ℕ∞} (h₁ h₂ : u = v)
    (y : PrimePowerFactor p v) :
    primePowerCongr p h₁ ((primePowerCongr p h₂).symm y) = y := by
  subst h₁; rfl

/-- Reindex a product of `PrimePowerFactor p` along a bijection preserving exponents. -/
private noncomputable def continuousAddEquiv_primePowerReindex {α β : Type*} (p : Nat.Primes)
    (f : α → ℕ∞) (g : β → ℕ∞) (σ : α ≃ β) (hσ : ∀ a, f a = g (σ a)) :
    ((a : α) → PrimePowerFactor p (f a)) ≃ₜ+ ((b : β) → PrimePowerFactor p (g b)) where
  toFun x b := primePowerCongr p (by rw [hσ (σ.symm b), Equiv.apply_symm_apply]) (x (σ.symm b))
  invFun y a := (primePowerCongr p (hσ a)).symm (y (σ a))
  left_inv x := by
    ext a
    have h : ∀ (a₁ a₂ : α) (_ : a₁ = a₂) (h1 : f a₁ = g (σ a₂)) (h2 : f a₂ = g (σ a₂)),
        (primePowerCongr p h2).symm (primePowerCongr p h1 (x a₁)) = x a₂ := by
      rintro a₁ _ rfl h1 h2; exact primePowerCongr_symm_apply p h2 h1 (x a₁)
    exact h (σ.symm (σ a)) a (σ.symm_apply_apply a) _ (hσ a)
  right_inv y := by
    ext b
    have h : ∀ (b₁ b₂ : β) (_ : b₁ = b₂) (h1 : f (σ.symm b₂) = g b₁) (h2 : f (σ.symm b₂) = g b₂),
        primePowerCongr p h2 ((primePowerCongr p h1).symm (y b₁)) = y b₂ := by
      rintro b₁ _ rfl h1 h2; exact primePowerCongr_apply_symm p h2 h1 (y b₁)
    exact h (σ (σ.symm b)) b (σ.apply_symm_apply b) (hσ (σ.symm b)) _
  map_add' x₁ x₂ := by
    ext b
    exact map_add (primePowerCongr p _) (x₁ (σ.symm b)) (x₂ (σ.symm b))
  continuous_toFun :=
    continuous_pi fun b => (primePowerCongr p _).continuous.comp (continuous_apply (σ.symm b))
  continuous_invFun :=
    continuous_pi fun a => (primePowerCongr p _).continuous_invFun.comp (continuous_apply (σ a))

/-- Drop zero-exponent factors (which are `ZMod 1`, hence subsingletons) from a product. -/
private noncomputable def continuousAddEquiv_primePowerRestrict {α : Type*} (p : Nat.Primes) (f : α → ℕ∞) :
    ((a : α) → PrimePowerFactor p (f a)) ≃ₜ+ ((a : {a : α // f a ≠ 0}) → PrimePowerFactor p (f a.1)) where
  toFun x a := x a.1
  invFun y a := if h : f a = 0 then 0 else y ⟨a, h⟩
  left_inv x := by
    ext a
    by_cases h : f a = 0
    · simp only [dif_pos h]
      have hsub : Subsingleton (PrimePowerFactor p (f a)) := by
        rw [h]; change Subsingleton (ZMod (p.1 ^ 0)); rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · simp [dif_neg h]
  right_inv y := by
    ext a
    simp [dif_neg a.2]
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun a => continuous_apply a.1
  continuous_invFun := by
    refine continuous_pi fun a => ?_
    by_cases h : f a = 0
    · simp only [dif_pos h]; exact continuous_const
    · simp only [dif_neg h]; exact continuous_apply (⟨a, h⟩ : {a : α // f a ≠ 0})

/-- Two finite indexed families with the same multiset of values are related by a bijection. -/
private lemma exists_equiv_of_map_eq {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : α ≃ β, ∀ a, f a = g (σ a) := by
  classical
  have hcard : ∀ c : γ, Fintype.card {a : α // f a = c} = Fintype.card {b : β // g b = c} := by
    intro c
    have hc := congrArg (Multiset.count c) h
    simp only [Multiset.count_map, Fintype.card_subtype] at hc ⊢
    simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hc
  have hfib : ∀ c : γ, Nonempty ({a : α // f a = c} ≃ {b : β // g b = c}) :=
    fun c => ⟨Fintype.equivOfCardEq (hcard c)⟩
  let φ : α ≃ Σ c : γ, {a : α // f a = c} :=
    { toFun := fun a => ⟨f a, ⟨a, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨c, ⟨a, ha⟩⟩ => by subst ha; rfl }
  let ψ : β ≃ Σ c : γ, {b : β // g b = c} :=
    { toFun := fun b => ⟨g b, ⟨b, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨c, ⟨b, hb⟩⟩ => by subst hb; rfl }
  let σ : α ≃ β := (φ.trans (Equiv.sigmaCongrRight fun c => Classical.choice (hfib c))).trans ψ.symm
  refine ⟨σ, fun a => ?_⟩
  simp only [σ, Equiv.trans_apply, φ, ψ, Equiv.coe_fn_mk, Equiv.sigmaCongrRight_apply, Equiv.coe_fn_symm_mk]
  exact ((Classical.choice (hfib (f a)) ⟨a, rfl⟩).2).symm

/-- Flatten `PrimaryFactor p r m` into a finite indexed product of `PrimePowerFactor p`. -/
private abbrev PrimaryIdx (r : ℕ) (m : ℕ+ →₀ ℕ) : Type :=
  Fin r ⊕ Σ e : m.support, Fin (m e.1)

private def primaryExp {r : ℕ} {m : ℕ+ →₀ ℕ} : PrimaryIdx r m → ℕ∞
  | Sum.inl _ => ⊤
  | Sum.inr ⟨e, _⟩ => ((e.1 : ℕ) : ℕ∞)

private noncomputable def primaryFactorEquivIdx (p : Nat.Primes) (r : ℕ) (m : ℕ+ →₀ ℕ) :
    PrimaryFactor p r m ≃ₜ+ ((j : PrimaryIdx r m) → PrimePowerFactor p (primaryExp j)) where
  toFun x j := match j with
    | Sum.inl i => x.1 i
    | Sum.inr ⟨e, i⟩ => x.2 e.1 i
  invFun y := (fun i => y (Sum.inl i), fun e i =>
    if he : e ∈ m.support then y (Sum.inr ⟨⟨e, he⟩, i⟩)
    else Fin.elim0 (by
      have hm0 : m e = 0 := Finsupp.notMem_support_iff.1 he
      exact hm0 ▸ i))
  left_inv x := by
    ext
    · rfl
    · rename_i e i
      have he : e ∈ m.support := Finsupp.mem_support_iff.2 (Nat.pos_of_ne_zero (Fin.pos i).ne').ne'
      simp [he]
  right_inv y := by
    ext j
    cases j with
    | inl i => rfl
    | inr ei =>
      rcases ei with ⟨⟨e, he⟩, i⟩
      simp [he]
  map_add' x₁ x₂ := by
    ext j
    cases j with
    | inl i => rfl
    | inr ei => rfl
  continuous_toFun := by
    refine continuous_pi fun j => ?_
    cases j with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr ei => exact (continuous_apply ei.2).comp ((continuous_apply ei.1.1).comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun i => continuous_apply (Sum.inl i)) ?_
    refine continuous_pi fun e => continuous_pi fun i => ?_
    have he : e ∈ m.support := Finsupp.mem_support_iff.2 (Nat.pos_of_ne_zero (Fin.pos i).ne').ne'
    have hcont : Continuous (fun y : (j : PrimaryIdx r m) → PrimePowerFactor p (primaryExp j) =>
        (y (Sum.inr ⟨⟨e, he⟩, i⟩) : ZMod (p.1 ^ (e : ℕ)))) :=
      continuous_apply (A := fun j : PrimaryIdx r m => PrimePowerFactor p (primaryExp j))
        (Sum.inr ⟨⟨e, he⟩, i⟩)
    exact hcont.congr fun _ => by simp [he]

/-- Every `Fin k → Procyclic (n i)` is topologically isomorphic to a `PrimaryModel r m`
whose counts match the multiplicities of `n · p` at each prime `p`. -/
private lemma pi_procyclic_equiv_primaryModel (k : ℕ) (n : Fin k → (Nat.Primes → ℕ∞)) :
    ∃ (r : Nat.Primes → ℕ) (m : Nat.Primes → (ℕ+ →₀ ℕ)),
      (∀ p, r p = (Finset.univ.filter fun i : Fin k => n i p = ⊤).card) ∧
      (∀ p (e : ℕ+), m p e = (Finset.univ.filter fun i : Fin k => n i p = (e : ℕ)).card) ∧
      Nonempty (((i : Fin k) → Procyclic (n i)) ≃ₜ+ PrimaryModel r m) := by
  classical
  let r : Nat.Primes → ℕ := fun p => (Finset.univ.filter fun i : Fin k => n i p = ⊤).card
  let m : Nat.Primes → (ℕ+ →₀ ℕ) := fun p =>
    Finsupp.onFinset
      ((Finset.univ.filter fun i : Fin k => ∃ e : ℕ+, n i p = (e : ℕ)).image fun i =>
        match n i p with
        | ⊤ => 1
        | (0 : ℕ) => 1
        | ((e + 1 : ℕ) : ℕ∞) => ⟨e + 1, Nat.succ_pos e⟩)
      (fun e => (Finset.univ.filter fun i : Fin k => n i p = (e : ℕ)).card)
      (fun e he => by
        rcases Finset.card_pos.1 (Nat.pos_of_ne_zero he) with ⟨i, hi⟩
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_image]
        refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, e, hi.2⟩, ?_⟩
        rw [hi.2]
        cases h : (e : ℕ) with
        | zero => exact absurd h e.ne_zero
        | succ t => exact Subtype.ext h.symm)
  refine ⟨r, m, fun _ => rfl, fun _ _ => rfl, ?_⟩
  have hfac : ∀ p : Nat.Primes,
      Nonempty (((i : Fin k) → PrimePowerFactor p (n i p)) ≃ₜ+ PrimaryFactor p (r p) (m p)) := by
    intro p
    have hmult :
        Finset.univ.val.map (fun i : {i : Fin k // n i p ≠ 0} => n i.1 p) =
        Finset.univ.val.map (primaryExp (r := r p) (m := m p)) := by
      ext ν
      simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
      cases ν with
      | top =>
        have lhs : (Finset.univ.filter fun i : {i : Fin k // n i p ≠ 0} => ⊤ = n i.1 p).card = r p := by
          change _ = (Finset.univ.filter fun i : Fin k => n i p = ⊤).card
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp_all
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro i hi
            rw [Finset.mem_filter] at hi
            refine ⟨⟨i, by rw [hi.2]; exact WithTop.top_ne_zero⟩, ?_, rfl⟩
            simp [hi.2]
        have rhs : (Finset.univ.filter fun j : PrimaryIdx (r p) (m p) => ⊤ = primaryExp j).card = r p := by
          conv_rhs => rw [← Fintype.card_fin (r p), ← Finset.card_univ]
          refine Finset.card_bij (fun j hj => match j with
            | Sum.inl i => i
            | Sum.inr _ => False.elim (WithTop.top_ne_coe (Finset.mem_filter.1 hj).2)) ?_ ?_ ?_
          · intro j _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ heq
            cases j₁ with
            | inl i₁ =>
              cases j₂ with
              | inl i₂ => exact congrArg Sum.inl heq
              | inr _ => exact False.elim (WithTop.top_ne_coe (Finset.mem_filter.1 hj₂).2)
            | inr _ => exact False.elim (WithTop.top_ne_coe (Finset.mem_filter.1 hj₁).2)
          · intro i _
            exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        rw [lhs, rhs]
      | coe e =>
        cases e with
        | zero =>
          have lhs : (Finset.univ.filter fun i : {i : Fin k // n i p ≠ 0} => (0 : ℕ∞) = n i.1 p).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _; exact Ne.symm i.2
          have rhs : (Finset.univ.filter fun j : PrimaryIdx (r p) (m p) => (0 : ℕ∞) = primaryExp j).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _
            cases j with
            | inl _ => simp [primaryExp]
            | inr ei =>
              intro h
              simp only [primaryExp] at h
              exact ei.1.1.ne_zero (Nat.cast_inj.1 h.symm)
          simp only [Nat.cast_zero]
          rw [lhs, rhs]
        | succ t =>
          let e' : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
          have lhs : (Finset.univ.filter fun i : {i : Fin k // n i p ≠ 0} => ((t + 1 : ℕ) : ℕ∞) = n i.1 p).card =
              m p e' := by
            change _ = (Finset.univ.filter fun i : Fin k => n i p = ((e' : ℕ) : ℕ∞)).card
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi; simp_all [e']
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro i hi
              rw [Finset.mem_filter] at hi
              refine ⟨⟨i, by rw [hi.2]; simp [e']⟩, ?_, rfl⟩
              simp [hi.2, e']
          have rhs : (Finset.univ.filter fun j : PrimaryIdx (r p) (m p) => ((t + 1 : ℕ) : ℕ∞) = primaryExp j).card =
              m p e' := by
            by_cases hmem : e' ∈ (m p).support
            · conv_rhs => rw [← Fintype.card_fin (m p e'), ← Finset.card_univ]
              refine Finset.card_bij
                (fun j hj => match j with
                  | Sum.inl _ => False.elim (WithTop.coe_ne_top (Finset.mem_filter.1 hj).2)
                  | Sum.inr ⟨e₀, i⟩ => cast (by
                      have heq : e₀.1 = e' :=
                        Subtype.ext (Nat.cast_inj.1 (Finset.mem_filter.1 hj).2.symm)
                      rw [heq]) i) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ hj₁ j₂ hj₂ heq
                cases j₁ with
                | inl _ => exact False.elim (WithTop.coe_ne_top (Finset.mem_filter.1 hj₁).2)
                | inr ei₁ =>
                  cases j₂ with
                  | inl _ => exact False.elim (WithTop.coe_ne_top (Finset.mem_filter.1 hj₂).2)
                  | inr ei₂ =>
                    rcases ei₁ with ⟨⟨e₁, he₁⟩, i₁⟩
                    rcases ei₂ with ⟨⟨e₂, he₂⟩, i₂⟩
                    have h1 : e₁ = e' :=
                      Subtype.ext (Nat.cast_inj.1 (Finset.mem_filter.1 hj₁).2.symm)
                    have h2 : e₂ = e' :=
                      Subtype.ext (Nat.cast_inj.1 (Finset.mem_filter.1 hj₂).2.symm)
                    subst h1; subst h2
                    simp only [cast_eq] at heq
                    subst heq; rfl
              · intro i _
                refine ⟨Sum.inr ⟨⟨e', hmem⟩, i⟩, by simp [primaryExp, e'], by simp⟩
            · have hm0 : m p e' = 0 := Finsupp.notMem_support_iff.1 hmem
              rw [hm0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _
              cases j with
              | inl _ => simp [primaryExp]
              | inr ei =>
                intro heq
                simp only [primaryExp, Nat.cast_inj] at heq
                have : ei.1.1 = e' := Subtype.ext heq.symm
                exact hmem (this ▸ ei.1.2)
          rw [lhs, rhs]
    rcases exists_equiv_of_map_eq _ _ hmult with ⟨σ, hσ⟩
    exact ⟨((continuousAddEquiv_primePowerRestrict p (fun i => n i p)).trans
      (continuousAddEquiv_primePowerReindex p _ _ σ hσ)).trans
      (primaryFactorEquivIdx p (r p) (m p)).symm⟩
  exact ⟨continuousAddEquiv_piComm.trans (continuousAddEquiv_piCongrRight fun p => Classical.choice (hfac p))⟩

/-- Conversely, every uniformly `d`-bounded `(r, m)` converts to a canonical supernatural
divisibility chain `(k, n)` with `k ≤ d`, `∀ i, n i ≠ 0`, `Monotone n`, and
`PrimaryModel r m ≃ₜ+ ((i : Fin k) → Procyclic (n i))`. -/
private lemma primaryModel_equiv_pi_procyclic (d : ℕ) (r : Nat.Primes → ℕ)
    (m : Nat.Primes → (ℕ+ →₀ ℕ)) (hb : ∀ p, r p + ∑ e ∈ (m p).support, m p e ≤ d) :
    ∃ (k : ℕ) (n : Fin k → (Nat.Primes → ℕ∞)),
      k ≤ d ∧ (∀ i, n i ≠ 0) ∧ Monotone n ∧
      Nonempty (PrimaryModel r m ≃ₜ+ ((i : Fin k) → Procyclic (n i))) := by
  classical
  let len : Nat.Primes → ℕ := fun p => r p + ∑ e ∈ (m p).support, m p e
  let k : ℕ := Nat.findGreatest (fun t => ∃ p : Nat.Primes, len p = t) d
  have hk_le : k ≤ d := Nat.findGreatest_le d
  have hlen_le : ∀ p, len p ≤ k := fun p => Nat.le_findGreatest (hb p) ⟨p, rfl⟩
  let L : Nat.Primes → List ℕ∞ := fun p =>
    (Finset.univ.val.map (primaryExp (r := r p) (m := m p))).sort (· ≤ ·)
  have hL_len : ∀ p, (L p).length = len p := by
    intro p
    rw [Multiset.length_sort, Multiset.card_map]
    change Fintype.card (PrimaryIdx (r p) (m p)) = len p
    simp [PrimaryIdx, len, Fintype.card_sum, Fintype.card_sigma, Finset.sum_attach]
  have hL_sorted : ∀ p, (L p).Pairwise (· ≤ ·) := fun p => Multiset.pairwise_sort _ _
  have hL_ne_zero : ∀ p, ∀ x ∈ L p, x ≠ 0 := by
    intro p x hx
    rw [Multiset.mem_sort, Multiset.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩
    cases j with
    | inl _ => simp [primaryExp]
    | inr ei => simp [primaryExp, ei.1.1.ne_zero]
  let n : Fin k → (Nat.Primes → ℕ∞) := fun i p =>
    if h : i.1 < k - len p then 0
    else (L p).get ⟨i.1 - (k - len p), by rw [hL_len p]; omega⟩
  refine ⟨k, n, hk_le, ?_, ?_, ?_⟩
  · intro i
    rcases Nat.findGreatest_spec (hb ⟨2, Nat.prime_two⟩)
      (P := fun t => ∃ p : Nat.Primes, len p = t) ⟨⟨2, Nat.prime_two⟩, rfl⟩ with ⟨p₀, hp₀⟩
    have hp₀' : len p₀ = k := hp₀
    intro hi0
    have hval : n i p₀ = 0 := congrFun hi0 p₀
    simp only [n, hp₀', Nat.sub_self, Nat.not_lt_zero, ↓reduceDIte] at hval
    exact hL_ne_zero p₀ _ (List.get_mem _ _) hval
  · intro i₁ i₂ hle p
    change n i₁ p ≤ n i₂ p
    simp only [n]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le
    · omega
    · rcases eq_or_lt_of_le (show i₁.1 - (k - len p) ≤ i₂.1 - (k - len p) by omega) with heq | hlt
      · exact le_of_eq (congrArg (L p).get (Fin.ext heq))
      · exact List.pairwise_iff_get.1 (hL_sorted p) _ _ hlt
  · have hfac : ∀ p : Nat.Primes,
        Nonempty (PrimaryFactor p (r p) (m p) ≃ₜ+ ((i : Fin k) → PrimePowerFactor p (n i p))) := by
      intro p
      have hmult :
          Finset.univ.val.map (primaryExp (r := r p) (m := m p)) =
          Finset.univ.val.map (fun i : {i : Fin k // n i p ≠ 0} => n i.1 p) := by
        have h1 : (L p : Multiset ℕ∞) = Finset.univ.val.map (primaryExp (r := r p) (m := m p)) :=
          Multiset.sort_eq _ _
        rw [← h1]
        have h2 : (L p : Multiset ℕ∞) = Finset.univ.val.map (fun j : Fin (L p).length => (L p).get j) := by
          have hlist : L p = (List.finRange (L p).length).map (L p).get := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
          conv_lhs => rw [hlist]
          rfl
        rw [h2]
        let emb : Fin (L p).length ≃ {i : Fin k // n i p ≠ 0} :=
          { toFun := fun j =>
              ⟨⟨j.1 + (k - len p), by
                  have hj : j.1 < len p := hL_len p ▸ j.2
                  have := hlen_le p
                  omega⟩, by
                simp only [n]
                rw [dif_neg (by omega)]
                exact hL_ne_zero p _ (List.get_mem _ _)⟩
            invFun := fun i =>
              ⟨i.1.1 - (k - len p), by
                have hi : ¬ (i.1.1 < k - len p) := by
                  intro hlt; exact i.2 (by simp [n, dif_pos hlt])
                rw [hL_len p]; omega⟩
            left_inv := fun j => by ext; simp
            right_inv := fun i => by
              have hi : ¬ (i.1.1 < k - len p) := by
                intro hlt; exact i.2 (by simp [n, dif_pos hlt])
              ext; simp; omega }
        have hcompat : ∀ j : Fin (L p).length, (L p).get j = n (emb j).1 p := by
          intro j
          simp only [emb, Equiv.coe_fn_mk, n]
          rw [dif_neg (by omega)]
          congr 1; ext; simp
        calc Finset.univ.val.map (fun j : Fin (L p).length => (L p).get j)
            = Finset.univ.val.map (fun j : Fin (L p).length => n (emb j).1 p) := by
              congr 1; ext j; exact hcompat j
          _ = (Finset.univ.val.map emb).map (fun i : {i : Fin k // n i p ≠ 0} => n i.1 p) := by
              rw [Multiset.map_map]; rfl
          _ = Finset.univ.val.map (fun i : {i : Fin k // n i p ≠ 0} => n i.1 p) := by
              congr 1
              have hmap : Finset.univ.map emb.toEmbedding = Finset.univ := by
                ext x; simp
              simpa [Finset.map_val] using congrArg Finset.val hmap
      rcases exists_equiv_of_map_eq _ _ hmult with ⟨σ, hσ⟩
      exact ⟨((primaryFactorEquivIdx p (r p) (m p)).trans
        (continuousAddEquiv_primePowerReindex p _ _ σ hσ)).trans
        (continuousAddEquiv_primePowerRestrict p (fun i => n i p)).symm⟩
    exact ⟨(continuousAddEquiv_piCongrRight fun p => Classical.choice (hfac p)).trans
      continuousAddEquiv_piComm⟩

/-! Section 3: Uniqueness of primary invariants via `G / p^n G` cardinalities -/

private def mulRange (G : Type*) [AddCommGroup G] (N : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom N : G →+ G).range

private lemma mem_mulRange_iff {G : Type*} [AddCommGroup G] {N : ℕ} {g : G} :
    g ∈ mulRange G N ↔ ∃ x : G, N • x = g :=
  Iff.rfl

private lemma natCard_quot_mulRange_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (N : ℕ) :
    Nat.card (G ⧸ mulRange G N) = Nat.card (H ⧸ mulRange H N) := by
  have hmap : (mulRange G N).map e.toAddMonoidHom = mulRange H N := by
    ext h
    simp only [AddSubgroup.mem_map, mem_mulRange_iff, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by rw [map_nsmul]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨N • e.symm y, ⟨e.symm y, rfl⟩, by rw [map_nsmul, e.apply_symm_apply]⟩
  exact Nat.card_congr (QuotientAddGroup.congr (mulRange G N) (mulRange H N) e hmap).toEquiv

private lemma padicInt_isUnit_natCast_of_not_dvd (q : Nat.Primes) {N : ℕ} (hN : ¬ q.1 ∣ N) :
    IsUnit (N : ℤ_[q.1]) := by
  by_contra hnu
  have hmem : (N : ℤ_[q.1]) ∈ IsLocalRing.maximalIdeal ℤ_[q.1] :=
    (IsLocalRing.mem_maximalIdeal _).2 hnu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at hmem
  exact hN hmem

private lemma primaryFactor_quot_mulRange_card (p : Nat.Primes) (r : ℕ) (m : ℕ+ →₀ ℕ) (n : ℕ) :
    Nat.card (PrimaryFactor p r m ⧸ mulRange (PrimaryFactor p r m) (p.1 ^ n)) =
      p.1 ^ (n * r + ∑ e ∈ m.support, m e * min (e : ℕ) n) := by
  classical
  let Target : Type :=
    (Fin r → ZMod (p.1 ^ n)) × ((e : m.support) → Fin (m e.1) → ZMod (p.1 ^ min (e.1 : ℕ) n))
  let φ : PrimaryFactor p r m →+ Target :=
    { toFun := fun x =>
        (fun i => PadicInt.toZModPow n (x.1 i),
         fun e j => ZMod.castHom (pow_dvd_pow p.1 (min_le_left _ _))
           (ZMod (p.1 ^ min (e.1 : ℕ) n)) (x.2 e.1 j))
      map_zero' := Prod.ext (funext fun _ => map_zero _) (funext fun _ => funext fun _ => map_zero _)
      map_add' := fun _ _ =>
        Prod.ext (funext fun _ => map_add _ _ _) (funext fun _ => funext fun _ => map_add _ _ _) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, v⟩
    have h1 : ∀ i : Fin r, ∃ z : ℤ_[p.1], PadicInt.toZModPow n z = u i := fun i =>
      ⟨((u i).val : ℤ_[p.1]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    choose z hz using h1
    refine ⟨(z, fun e j => if he : e ∈ m.support then ((v ⟨e, he⟩ j).val : ZMod (p.1 ^ (e : ℕ))) else 0), ?_⟩
    refine Prod.ext (funext fun i => hz i) (funext fun e => funext fun j => ?_)
    show ZMod.castHom _ _ (if he : e.1 ∈ m.support then ((v ⟨e.1, he⟩ j).val : ZMod (p.1 ^ (e.1 : ℕ))) else 0) = v e j
    rw [dif_pos e.2, map_natCast, ZMod.natCast_zmod_val]
  have hker : φ.ker = mulRange (PrimaryFactor p r m) (p.1 ^ n) := by
    ext x
    simp only [AddMonoidHom.mem_ker, mem_mulRange_iff]
    constructor
    · intro hx
      have hx1 : ∀ i, PadicInt.toZModPow n (x.1 i) = 0 := fun i => congrFun (congrArg Prod.fst hx) i
      have hx2 : ∀ (e : m.support) (j : Fin (m e.1)),
          ZMod.castHom (pow_dvd_pow p.1 (min_le_left _ _))
            (ZMod (p.1 ^ min (e.1 : ℕ) n)) (x.2 e.1 j) = 0 :=
        fun e j => congrFun (congrFun (congrArg Prod.snd hx) e) j
      have hz : ∀ i : Fin r, ∃ y : ℤ_[p.1], (p.1 ^ n) • y = x.1 i := by
        intro i
        have hmem : x.1 i ∈ Ideal.span {(p.1 : ℤ_[p.1]) ^ n} := by
          rw [← PadicInt.ker_toZModPow n]; exact hx1 i
        rcases Ideal.mem_span_singleton.1 hmem with ⟨y, hy⟩
        exact ⟨y, by rw [hy, nsmul_eq_mul, Nat.cast_pow]⟩
      choose y₁ hy₁ using hz
      have hw : ∀ (e : ℕ+) (j : Fin (m e)), ∃ y : ZMod (p.1 ^ (e : ℕ)), (p.1 ^ n) • y = x.2 e j := by
        intro e j
        have he : e ∈ m.support := Finsupp.mem_support_iff.2 (Nat.pos_of_ne_zero (Fin.pos j).ne').ne'
        have h0 := hx2 ⟨e, he⟩ j
        by_cases hle : (e : ℕ) ≤ n
        · have hmin : min (e : ℕ) n = (e : ℕ) := min_eq_left hle
          have hx0 : x.2 e j = 0 := by
            have hdvd : p.1 ^ (e : ℕ) ∣ (x.2 e j).val := by
              rw [← ZMod.natCast_eq_zero_iff]
              have hcast : ((x.2 e j).val : ZMod (p.1 ^ min (e : ℕ) n)) = 0 := by
                simpa [map_natCast, ZMod.natCast_zmod_val] using h0
              rwa [hmin] at hcast
            rw [← ZMod.natCast_zmod_val (x.2 e j), ZMod.natCast_eq_zero_iff]
            exact hdvd
          exact ⟨0, by simp [hx0]⟩
        · have hmin : min (e : ℕ) n = n := min_eq_right (le_of_not_ge hle)
          have hdvd : p.1 ^ n ∣ (x.2 e j).val := by
            rw [← ZMod.natCast_eq_zero_iff]
            have hcast : ((x.2 e j).val : ZMod (p.1 ^ min (e : ℕ) n)) = 0 := by
              simpa [map_natCast, ZMod.natCast_zmod_val] using h0
            rwa [hmin] at hcast
          rcases hdvd with ⟨t, ht⟩
          refine ⟨(t : ZMod (p.1 ^ (e : ℕ))), ?_⟩
          rw [nsmul_eq_mul, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
      choose y₂ hy₂ using hw
      exact ⟨(y₁, y₂), Prod.ext (funext hy₁) (funext fun e => funext fun j => hy₂ e j)⟩
    · rintro ⟨y, rfl⟩
      rw [map_nsmul]
      refine Prod.ext (funext fun i => ?_) (funext fun e => funext fun j => ?_)
      · show (p.1 ^ n) • (PadicInt.toZModPow n (y.1 i)) = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · have hdvd : p.1 ^ min (e.1 : ℕ) n ∣ p.1 ^ n := pow_dvd_pow p.1 (min_le_right _ _)
        show (p.1 ^ n) • _ = (0 : ZMod (p.1 ^ min (e.1 : ℕ) n))
        rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff (p.1 ^ n) (p.1 ^ min (e.1 : ℕ) n)).2 hdvd,
          zero_mul]
  have heq : (PrimaryFactor p r m ⧸ mulRange (PrimaryFactor p r m) (p.1 ^ n)) ≃+ Target :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
  simp only [Target, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    ZMod.card, Finset.prod_const, Finset.card_univ]
  have hprod : (∏ e : m.support, (p.1 ^ min (e.1 : ℕ) n) ^ m e.1) =
      p.1 ^ ∑ e ∈ m.support, m e * min (e : ℕ) n := by
    calc (∏ e : m.support, (p.1 ^ min (e.1 : ℕ) n) ^ m e.1)
        = ∏ e : m.support, p.1 ^ (m e.1 * min (e.1 : ℕ) n) := by
          refine Finset.prod_congr rfl fun e _ => ?_
          rw [← pow_mul, mul_comm]
      _ = p.1 ^ ∑ e : m.support, m e.1 * min (e.1 : ℕ) n := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = p.1 ^ ∑ e ∈ m.support, m e * min (e : ℕ) n := by
          congr 1
          exact Finset.sum_attach m.support (fun e => m e * min (e : ℕ) n)
  rw [← pow_mul, hprod, ← pow_add]

private lemma primaryModel_quot_mulRange_card (r : Nat.Primes → ℕ) (m : Nat.Primes → (ℕ+ →₀ ℕ))
    (p : Nat.Primes) (n : ℕ) :
    Nat.card (PrimaryModel r m ⧸ mulRange (PrimaryModel r m) (p.1 ^ n)) =
      p.1 ^ (n * r p + ∑ e ∈ (m p).support, m p e * min (e : ℕ) n) := by
  classical
  let proj : PrimaryModel r m →+ PrimaryFactor p (r p) (m p) ⧸
      mulRange (PrimaryFactor p (r p) (m p)) (p.1 ^ n) :=
    (QuotientAddGroup.mk' _).comp (Pi.evalAddMonoidHom (fun q => PrimaryFactor q (r q) (m q)) p)
  have hsurj : Function.Surjective proj := by
    intro qx
    rcases QuotientAddGroup.mk'_surjective _ qx with ⟨x, rfl⟩
    exact ⟨Pi.single p x, by simp [proj]⟩
  have hker : proj.ker = mulRange (PrimaryModel r m) (p.1 ^ n) := by
    ext x
    simp only [AddMonoidHom.mem_ker, proj, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_mulRange_iff]
    constructor
    · rintro ⟨yp, hyp⟩
      have hother : ∀ q : Nat.Primes, q ≠ p →
          ∃ yq : PrimaryFactor q (r q) (m q), (p.1 ^ n) • yq = x q := by
        intro q hqp
        have hndvd : ¬ q.1 ∣ p.1 ^ n := by
          intro hdvd
          have hqp' : q.1 ∣ p.1 := q.2.dvd_of_dvd_pow hdvd
          have heq : q.1 = p.1 := (Nat.prime_dvd_prime_iff_eq q.2 p.2).1 hqp'
          exact hqp (Subtype.ext heq)
        have hu1 : IsUnit ((p.1 ^ n : ℕ) : ℤ_[q.1]) := padicInt_isUnit_natCast_of_not_dvd q hndvd
        rcases hu1 with ⟨u1, hu1⟩
        have hcop : ∀ e : ℕ+, Nat.Coprime (p.1 ^ n) (q.1 ^ (e : ℕ)) := fun e =>
          ((Nat.coprime_primes p.2 q.2).2 (fun h => hqp (Subtype.ext h.symm))).pow _ _
        have hu2 : ∀ e : ℕ+, IsUnit ((p.1 ^ n : ℕ) : ZMod (q.1 ^ (e : ℕ))) := fun e =>
          (ZMod.isUnit_iff_coprime _ _).2 (hcop e)
        refine ⟨(fun i => ((u1⁻¹ : ℤ_[q.1]ˣ) : ℤ_[q.1]) * (x q).1 i,
          fun e j => (((hu2 e).unit⁻¹ : (ZMod (q.1 ^ (e : ℕ)))ˣ) : ZMod (q.1 ^ (e : ℕ))) * (x q).2 e j), ?_⟩
        refine Prod.ext (funext fun i => ?_) (funext fun e => funext fun j => ?_)
        · show (p.1 ^ n) • (((u1⁻¹ : ℤ_[q.1]ˣ) : ℤ_[q.1]) * (x q).1 i) = (x q).1 i
          rw [nsmul_eq_mul, ← hu1, ← mul_assoc, Units.mul_inv, one_mul]
        · show (p.1 ^ n) • ((((hu2 e).unit⁻¹ : (ZMod (q.1 ^ (e : ℕ)))ˣ) : ZMod (q.1 ^ (e : ℕ))) * (x q).2 e j) = (x q).2 e j
          rw [nsmul_eq_mul, ← mul_assoc]
          have hmul : ((p.1 ^ n : ℕ) : ZMod (q.1 ^ (e : ℕ))) *
              (((hu2 e).unit⁻¹ : (ZMod (q.1 ^ (e : ℕ)))ˣ) : ZMod (q.1 ^ (e : ℕ))) = 1 := by
            simpa using Units.mul_inv (hu2 e).unit
          rw [hmul, one_mul]
      refine ⟨fun q => if h : q = p then h ▸ yp else Classical.choose (hother q h), ?_⟩
      funext q
      by_cases h : q = p
      · subst h; simp [hyp]
      · simp only [Pi.smul_apply, dif_neg h]
        exact Classical.choose_spec (hother q h)
    · rintro ⟨y, rfl⟩
      exact ⟨y p, rfl⟩
  have heq := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective proj hsurj)
  rw [Nat.card_congr heq.toEquiv]
  exact primaryFactor_quot_mulRange_card p (r p) (m p) n

private lemma primaryModel_unique {r₁ r₂ : Nat.Primes → ℕ} {m₁ m₂ : Nat.Primes → (ℕ+ →₀ ℕ)}
    (e : PrimaryModel r₁ m₁ ≃+ PrimaryModel r₂ m₂) : r₁ = r₂ ∧ m₁ = m₂ := by
  have hF : ∀ (p : Nat.Primes) (n : ℕ),
      n * r₁ p + ∑ e ∈ (m₁ p).support, m₁ p e * min (e : ℕ) n =
      n * r₂ p + ∑ e ∈ (m₂ p).support, m₂ p e * min (e : ℕ) n := by
    intro p n
    have hcard := natCard_quot_mulRange_congr e (p.1 ^ n)
    rw [primaryModel_quot_mulRange_card, primaryModel_quot_mulRange_card] at hcard
    exact Nat.pow_right_injective p.2.two_le hcard
  have hdiff : ∀ (r : ℕ) (m : ℕ+ →₀ ℕ) (n : ℕ),
      ((n + 1) * r + ∑ e ∈ m.support, m e * min (e : ℕ) (n + 1)) =
      (n * r + ∑ e ∈ m.support, m e * min (e : ℕ) n) +
      (r + ∑ e ∈ m.support.filter (fun e : ℕ+ => n + 1 ≤ (e : ℕ)), m e) := by
    intro r m n
    have hstep : ∀ e : ℕ+, m e * min (e : ℕ) (n + 1) =
        m e * min (e : ℕ) n + if n + 1 ≤ (e : ℕ) then m e else 0 := by
      intro e
      split_ifs with h
      · have h1 : min (e : ℕ) (n + 1) = n + 1 := min_eq_right h
        have h2 : min (e : ℕ) n = n := min_eq_right (by omega)
        rw [h1, h2, mul_add, mul_one]
      · have h1 : min (e : ℕ) (n + 1) = (e : ℕ) := min_eq_left (by omega)
        have h2 : min (e : ℕ) n = (e : ℕ) := min_eq_left (by omega)
        rw [h1, h2, add_zero]
    calc (n + 1) * r + ∑ e ∈ m.support, m e * min (e : ℕ) (n + 1)
        = (n * r + r) + ∑ e ∈ m.support, (m e * min (e : ℕ) n + if n + 1 ≤ (e : ℕ) then m e else 0) := by
          rw [add_mul, one_mul]; congr 1; exact Finset.sum_congr rfl fun e _ => hstep e
      _ = (n * r + r) + ((∑ e ∈ m.support, m e * min (e : ℕ) n) +
            ∑ e ∈ m.support, if n + 1 ≤ (e : ℕ) then m e else 0) := by
          rw [Finset.sum_add_distrib]
      _ = (n * r + ∑ e ∈ m.support, m e * min (e : ℕ) n) +
            (r + ∑ e ∈ m.support.filter (fun e : ℕ+ => n + 1 ≤ (e : ℕ)), m e) := by
          rw [Finset.sum_filter]; ring
  have htail : ∀ (p : Nat.Primes) (n : ℕ),
      r₁ p + ∑ e ∈ (m₁ p).support.filter (fun e : ℕ+ => n + 1 ≤ (e : ℕ)), m₁ p e =
      r₂ p + ∑ e ∈ (m₂ p).support.filter (fun e : ℕ+ => n + 1 ≤ (e : ℕ)), m₂ p e := by
    intro p n
    have h1 := hF p n
    have h2 := hF p (n + 1)
    rw [hdiff (r₁ p) (m₁ p) n, hdiff (r₂ p) (m₂ p) n, h1] at h2
    exact Nat.add_left_cancel h2
  have hr : r₁ = r₂ := by
    funext p
    let N : ℕ := ((m₁ p).support ∪ (m₂ p).support).sup (fun e : ℕ+ => (e : ℕ))
    have h1 := htail p N
    have hempty1 : (m₁ p).support.filter (fun e : ℕ+ => N + 1 ≤ (e : ℕ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he
      have hle : (e : ℕ) ≤ N := Finset.le_sup (f := fun e : ℕ+ => (e : ℕ))
        (Finset.mem_union_left _ he)
      omega
    have hempty2 : (m₂ p).support.filter (fun e : ℕ+ => N + 1 ≤ (e : ℕ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he
      have hle : (e : ℕ) ≤ N := Finset.le_sup (f := fun e : ℕ+ => (e : ℕ))
        (Finset.mem_union_right _ he)
      omega
    rw [hempty1, hempty2, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero] at h1
    exact h1
  refine ⟨hr, ?_⟩
  funext p
  ext e
  have hsplit : ∀ (m : ℕ+ →₀ ℕ),
      ∑ x ∈ m.support.filter (fun x : ℕ+ => (e : ℕ) ≤ (x : ℕ)), m x =
      m e + ∑ x ∈ m.support.filter (fun x : ℕ+ => (e : ℕ) + 1 ≤ (x : ℕ)), m x := by
    intro m
    by_cases he : e ∈ m.support
    · have hpart : m.support.filter (fun x : ℕ+ => (e : ℕ) ≤ (x : ℕ)) =
          insert e (m.support.filter (fun x : ℕ+ => (e : ℕ) + 1 ≤ (x : ℕ))) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxm, hle⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · refine Or.inr ⟨hxm, ?_⟩
            have hne : (x : ℕ) ≠ (e : ℕ) := fun h => hxe (Subtype.ext h)
            omega
        · rintro (rfl | ⟨hxm, hle⟩)
          · exact ⟨he, le_rfl⟩
          · exact ⟨hxm, by omega⟩
      rw [hpart, Finset.sum_insert]
      simp
    · have hm0 : m e = 0 := Finsupp.notMem_support_iff.1 he
      rw [hm0, zero_add]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxm, hle⟩
        refine ⟨hxm, ?_⟩
        have hne : (x : ℕ) ≠ (e : ℕ) := fun h => he (Subtype.ext h ▸ hxm)
        omega
      · rintro ⟨hxm, hle⟩
        exact ⟨hxm, by omega⟩
  have h_e := htail p ((e : ℕ) - 1)
  have h_e1 := htail p (e : ℕ)
  have hepos : (e : ℕ) - 1 + 1 = (e : ℕ) := Nat.sub_add_cancel e.pos
  rw [hepos, hr] at h_e
  rw [hr] at h_e1
  have h_e' := Nat.add_left_cancel h_e
  have h_e1' := Nat.add_left_cancel h_e1
  rw [hsplit (m₁ p), hsplit (m₂ p), h_e1'] at h_e'
  exact Nat.add_right_cancel h_e'

/-- Two monotone functions `Fin k → ℕ∞` with equal fiber counts at every value are equal. -/
private lemma monotone_fin_eq_of_card_filter_eq {k : ℕ} {f g : Fin k → ℕ∞}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ ν : ℕ∞, (Finset.univ.filter fun i => f i = ν).card =
      (Finset.univ.filter fun i => g i = ν).card) : f = g := by
  have hle_card : ∀ ν : ℕ∞, (Finset.univ.filter fun i => f i ≤ ν).card =
      (Finset.univ.filter fun i => g i ≤ ν).card := by
    intro ν
    have hfin : ∀ (u : Fin k → ℕ∞),
        (Finset.univ.filter fun i => u i ≤ ν).card =
        ∑ x ∈ (Finset.univ.image u).filter (· ≤ ν), (Finset.univ.filter fun i => u i = x).card := by
      intro u
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp
      · intro x _ y _ hxy
        exact Finset.disjoint_left.2 fun i hi₁ hi₂ =>
          hxy ((Finset.mem_filter.1 hi₁).2.symm.trans (Finset.mem_filter.1 hi₂).2)
    let U : Finset ℕ∞ := ((Finset.univ.image f) ∪ (Finset.univ.image g)).filter (· ≤ ν)
    have hsum : ∀ (u : Fin k → ℕ∞), (Finset.univ.image u).filter (· ≤ ν) ⊆ U →
        (Finset.univ.filter fun i => u i ≤ ν).card =
        ∑ x ∈ U, (Finset.univ.filter fun i => u i = x).card := by
      intro u hsub
      rw [hfin u]
      refine Finset.sum_subset hsub fun x _ hx => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hux
      apply hx
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨i, Finset.mem_univ _, hux⟩, by
        have hxU : x ∈ U := ‹_›
        exact (Finset.mem_filter.1 hxU).2⟩
    rw [hsum f (Finset.filter_subset_filter _ Finset.subset_union_left),
      hsum g (Finset.filter_subset_filter _ Finset.subset_union_right)]
    exact Finset.sum_congr rfl fun x _ => hcard x
  funext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- f i < g i: count of j with f j ≤ f i is ≥ i.1 + 1, but for g j ≤ f i it is ≤ i.1
    have h1 : i.1 + 1 ≤ (Finset.univ.filter fun j => f j ≤ f i).card := by
      have hsub : Finset.univ.filter (fun j : Fin k => j ≤ i) ⊆
          Finset.univ.filter (fun j : Fin k => f j ≤ f i) :=
        fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hf (Finset.mem_filter.1 hj).2⟩
      have hcard_le : (Finset.univ.filter fun j : Fin k => j ≤ i).card = i.1 + 1 := by
        rw [Finset.card_bij (fun j _ => j.1) (t := Finset.range (i.1 + 1))]
        · simp
        · intro j hj; rw [Finset.mem_range]; have := (Finset.mem_filter.1 hj).2; exact Nat.lt_succ_of_le this
        · intro _ _ _ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ hm⟩, rfl⟩
      exact hcard_le ▸ Finset.card_le_card hsub
    have h2 : (Finset.univ.filter fun j => g j ≤ f i).card ≤ i.1 := by
      have hsub : Finset.univ.filter (fun j : Fin k => g j ≤ f i) ⊆
          Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have : g i ≤ g j := hg (not_lt.1 hge)
        exact not_lt.2 (this.trans hj.2) hlt
      have hcard_lt : (Finset.univ.filter fun j : Fin k => j.1 < i.1).card = i.1 := by
        rw [Finset.card_bij (fun j _ => j.1) (t := Finset.range i.1)]
        · simp
        · intro j hj; exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans hcard_lt.le
    rw [hle_card (f i)] at h1
    omega
  · have h1 : i.1 + 1 ≤ (Finset.univ.filter fun j => g j ≤ g i).card := by
      have hsub : Finset.univ.filter (fun j : Fin k => j ≤ i) ⊆
          Finset.univ.filter (fun j : Fin k => g j ≤ g i) :=
        fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hg (Finset.mem_filter.1 hj).2⟩
      have hcard_le : (Finset.univ.filter fun j : Fin k => j ≤ i).card = i.1 + 1 := by
        rw [Finset.card_bij (fun j _ => j.1) (t := Finset.range (i.1 + 1))]
        · simp
        · intro j hj; rw [Finset.mem_range]; have := (Finset.mem_filter.1 hj).2; exact Nat.lt_succ_of_le this
        · intro _ _ _ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ hm⟩, rfl⟩
      exact hcard_le ▸ Finset.card_le_card hsub
    have h2 : (Finset.univ.filter fun j => f j ≤ g i).card ≤ i.1 := by
      have hsub : Finset.univ.filter (fun j : Fin k => f j ≤ g i) ⊆
          Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have : f i ≤ f j := hf (not_lt.1 hge)
        exact not_lt.2 (this.trans hj.2) hgt
      have hcard_lt : (Finset.univ.filter fun j : Fin k => j.1 < i.1).card = i.1 := by
        rw [Finset.card_bij (fun j _ => j.1) (t := Finset.range i.1)]
        · simp
        · intro j hj; exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans hcard_lt.le
    rw [← hle_card (g i)] at h1
    omega

private lemma pi_procyclic_unique {k₁ k₂ : ℕ}
    {n₁ : Fin k₁ → (Nat.Primes → ℕ∞)} {n₂ : Fin k₂ → (Nat.Primes → ℕ∞)}
    (hn₁0 : ∀ i, n₁ i ≠ 0) (hn₁m : Monotone n₁)
    (hn₂0 : ∀ j, n₂ j ≠ 0) (hn₂m : Monotone n₂)
    (e : ((i : Fin k₁) → Procyclic (n₁ i)) ≃ₜ+ ((j : Fin k₂) → Procyclic (n₂ j))) :
    ∃ h : k₁ = k₂, ∀ i, n₁ i = n₂ (Fin.cast h i) := by
  classical
  rcases pi_procyclic_equiv_primaryModel k₁ n₁ with ⟨r₁, m₁, hr₁, hm₁, ⟨e₁⟩⟩
  rcases pi_procyclic_equiv_primaryModel k₂ n₂ with ⟨r₂, m₂, hr₂, hm₂, ⟨e₂⟩⟩
  have hrm := primaryModel_unique ((e₁.symm.trans e).trans e₂).toAddEquiv
  rcases hrm with ⟨hr, hm⟩
  have hcount_nz : ∀ (p : Nat.Primes) (ν : ℕ∞), ν ≠ 0 →
      (Finset.univ.filter fun i : Fin k₁ => n₁ i p = ν).card =
      (Finset.univ.filter fun j : Fin k₂ => n₂ j p = ν).card := by
    intro p ν hν
    cases ν with
    | top =>
      rw [← hr₁ p, ← hr₂ p, hr]
    | coe c =>
      cases c with
      | zero => exact absurd rfl hν
      | succ t =>
        let e' : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
        have := DFunLike.congr_fun (congrFun hm p) e'
        rw [hm₁, hm₂] at this
        simpa [e'] using this
  have hlen : ∀ p : Nat.Primes,
      (Finset.univ.filter fun i : Fin k₁ => n₁ i p ≠ 0).card =
      (Finset.univ.filter fun j : Fin k₂ => n₂ j p ≠ 0).card := by
    intro p
    let U : Finset ℕ∞ := ((Finset.univ.image fun i => n₁ i p) ∪
      (Finset.univ.image fun j => n₂ j p)).filter (· ≠ 0)
    have hsum : ∀ (k : ℕ) (n : Fin k → (Nat.Primes → ℕ∞)),
        ((Finset.univ.image fun i => n i p).filter (· ≠ 0) ⊆ U) →
        (Finset.univ.filter fun i : Fin k => n i p ≠ 0).card =
        ∑ ν ∈ U, (Finset.univ.filter fun i : Fin k => n i p = ν).card := by
      intro k n hsub
      have h1 : (Finset.univ.filter fun i : Fin k => n i p ≠ 0).card =
          ∑ ν ∈ (Finset.univ.image fun i => n i p).filter (· ≠ 0),
            (Finset.univ.filter fun i : Fin k => n i p = ν).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp
        · intro x _ y _ hxy
          exact Finset.disjoint_left.2 fun i hi₁ hi₂ =>
            hxy ((Finset.mem_filter.1 hi₁).2.symm.trans (Finset.mem_filter.1 hi₂).2)
      rw [h1]
      refine Finset.sum_subset hsub fun ν hνU hν => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hni
      apply hν
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, hni⟩,
        (Finset.mem_filter.1 hνU).2⟩
    rw [hsum k₁ n₁ (Finset.filter_subset_filter _ Finset.subset_union_left),
      hsum k₂ n₂ (Finset.filter_subset_filter _ Finset.subset_union_right)]
    exact Finset.sum_congr rfl fun ν hν => hcount_nz p ν (Finset.mem_filter.1 hν).2
  have hk_le : k₁ ≤ k₂ := by
    by_cases hk1 : k₁ = 0
    · omega
    · have h0 : n₁ ⟨0, Nat.pos_of_ne_zero hk1⟩ ≠ 0 := hn₁0 _
      have hex : ∃ p : Nat.Primes, n₁ ⟨0, Nat.pos_of_ne_zero hk1⟩ p ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (funext hall)
      rcases hex with ⟨p₀, hp₀⟩
      have hall : ∀ i : Fin k₁, n₁ i p₀ ≠ 0 := by
        intro i hi
        have hle := hn₁m (show (⟨0, Nat.pos_of_ne_zero hk1⟩ : Fin k₁) ≤ i from Nat.zero_le i.1) p₀
        rw [hi, nonpos_iff_eq_zero] at hle
        exact hp₀ hle
      have hcard1 : (Finset.univ.filter fun i : Fin k₁ => n₁ i p₀ ≠ 0).card = k₁ := by
        rw [Finset.filter_true_of_mem fun i _ => hall i, Finset.card_univ, Fintype.card_fin]
      rw [← hcard1, hlen p₀]
      exact (Finset.card_filter_le _ _).trans (by simp)
  have hk_ge : k₂ ≤ k₁ := by
    by_cases hk2 : k₂ = 0
    · omega
    · have h0 : n₂ ⟨0, Nat.pos_of_ne_zero hk2⟩ ≠ 0 := hn₂0 _
      have hex : ∃ p : Nat.Primes, n₂ ⟨0, Nat.pos_of_ne_zero hk2⟩ p ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (funext hall)
      rcases hex with ⟨p₀, hp₀⟩
      have hall : ∀ j : Fin k₂, n₂ j p₀ ≠ 0 := by
        intro j hj
        have hle := hn₂m (show (⟨0, Nat.pos_of_ne_zero hk2⟩ : Fin k₂) ≤ j from Nat.zero_le j.1) p₀
        rw [hj, nonpos_iff_eq_zero] at hle
        exact hp₀ hle
      have hcard2 : (Finset.univ.filter fun j : Fin k₂ => n₂ j p₀ ≠ 0).card = k₂ := by
        rw [Finset.filter_true_of_mem fun j _ => hall j, Finset.card_univ, Fintype.card_fin]
      rw [← hcard2, ← hlen p₀]
      exact (Finset.card_filter_le _ _).trans (by simp)
  have hk : k₁ = k₂ := le_antisymm hk_le hk_ge
  subst hk
  refine ⟨rfl, fun i => funext fun p => ?_⟩
  have hfun := monotone_fin_eq_of_card_filter_eq (f := fun i => n₁ i p) (g := fun i => n₂ i p)
    (fun a b hab => hn₁m hab p) (fun a b hab => hn₂m hab p) (fun ν => by
      by_cases hν : ν = 0
      · subst hν
        have hc1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin k₁ => n₁ i p = 0)
        have hc2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin k₁ => n₂ i p = 0)
        have hl := hlen p
        simp only [ne_eq] at hl
        omega
      · exact hcount_nz p ν hν)
  exact congrFun hfun i

/-! Section 4: Primary decomposition of an arbitrary f.g. profinite abelian group -/

section ProfiniteDecomp

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private lemma mulRange_isClosed (N : ℕ) : IsClosed (mulRange G N : Set G) := by
  have hcont : Continuous (fun x : G => N • x) := continuous_nsmul N
  exact (isCompact_range hcont).isClosed

private lemma mulRange_quotient_card_le {d : ℕ} (a : Fin d → G)
    (ha : DenseRange (fun c : Fin d → ℤ => ∑ i, c i • a i))
    (N : ℕ) (hN : 0 < N) :
    Finite (G ⧸ mulRange G N) ∧ Nat.card (G ⧸ mulRange G N) ≤ N ^ d := by
  classical
  let f : (Fin d → Fin N) → G := fun c => ∑ i, (c i).1 • a i
  let T : Set G := ⋃ c : Fin d → Fin N, (fun g => f c + g) '' (mulRange G N : Set G)
  have hT_closed : IsClosed T := by
    refine isClosed_iUnion_of_finite fun c => ?_
    have heq : (fun g => f c + g) '' (mulRange G N : Set G) =
        (fun g => g - f c) ⁻¹' (mulRange G N : Set G) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨g, hg, rfl⟩
        simpa [add_sub_cancel_left] using hg
      · intro hx
        exact ⟨x - f c, hx, by abel⟩
    rw [heq]
    exact (mulRange_isClosed N).preimage (continuous_id.sub continuous_const)
  have hsub : Set.range (fun c : Fin d → ℤ => ∑ i, c i • a i) ⊆ T := by
    rintro _ ⟨c, rfl⟩
    have hN' : (N : ℤ) ≠ 0 := by omega
    let r : Fin d → Fin N := fun i =>
      ⟨(c i % (N : ℤ)).toNat, by
        have h1 : 0 ≤ c i % (N : ℤ) := Int.emod_nonneg (c i) hN'
        have h2 : c i % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos (c i) (by omega)
        omega⟩
    refine Set.mem_iUnion.2 ⟨r, N • (∑ i, (c i / (N : ℤ)) • a i), ⟨_, rfl⟩, ?_⟩
    dsimp only [f]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiv : (((r i).1 : ℤ) + (N : ℤ) * (c i / (N : ℤ))) = c i := by
      have h1 : 0 ≤ c i % (N : ℤ) := Int.emod_nonneg (c i) hN'
      have h2 : ((r i).1 : ℤ) = c i % (N : ℤ) := Int.toNat_of_nonneg h1
      rw [h2, add_comm]
      exact EuclideanDomain.div_add_mod (c i) (N : ℤ)
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, ← add_zsmul, hdiv]
  have hT_univ : T = Set.univ := by
    have h1 := closure_mono hsub
    rw [ha.closure_eq, hT_closed.closure_eq] at h1
    exact Set.univ_subset_iff.1 h1
  let ψ : (Fin d → Fin N) → (G ⧸ mulRange G N) := fun c => QuotientAddGroup.mk (f c)
  have hψ : Function.Surjective ψ := by
    intro q
    rcases QuotientAddGroup.mk_surjective q with ⟨x, rfl⟩
    have hx : x ∈ T := hT_univ ▸ Set.mem_univ x
    rcases Set.mem_iUnion.1 hx with ⟨c, g, hg, hcg⟩
    refine ⟨c, ?_⟩
    show QuotientAddGroup.mk (f c) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq, ← hcg]
    simpa [neg_add_cancel_left] using hg
  have : Finite (G ⧸ mulRange G N) := Finite.of_surjective ψ hψ
  refine ⟨inferInstance, ?_⟩
  have hle := Nat.card_le_card_of_surjective ψ hψ
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hle

private lemma mulRange_isOpen {d : ℕ} (a : Fin d → G)
    (ha : DenseRange (fun c : Fin d → ℤ => ∑ i, c i • a i))
    (N : ℕ) (hN : 0 < N) : IsOpen (mulRange G N : Set G) := by
  have : Finite (G ⧸ mulRange G N) := (mulRange_quotient_card_le a ha N hN).1
  rw [← isClosed_compl_iff]
  have hcompl : (mulRange G N : Set G)ᶜ =
      ⋃ q : {q : G ⧸ mulRange G N // q ≠ 0},
        (fun g => g - Quotient.out q.1) ⁻¹' (mulRange G N : Set G) := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro hx
      refine ⟨⟨QuotientAddGroup.mk x, by rwa [ne_eq, QuotientAddGroup.eq_zero_iff]⟩, ?_⟩
      have h1 : QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x : G ⧸ mulRange G N)) =
          QuotientAddGroup.mk x := Quotient.out_eq _
      rw [QuotientAddGroup.eq] at h1
      simpa [sub_eq_add_neg, add_comm] using h1
    · rintro ⟨⟨q, hq⟩, hx⟩ hx0
      apply hq
      have h1 : QuotientAddGroup.mk (x - Quotient.out q) = (0 : G ⧸ mulRange G N) :=
        (QuotientAddGroup.eq_zero_iff _).2 hx
      rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff _).2 hx0, zero_sub,
        neg_eq_zero] at h1
      simpa [Quotient.out_eq] using h1
  rw [hcompl]
  exact isClosed_iUnion_of_finite fun _ => (mulRange_isClosed N).preimage (continuous_id.sub continuous_const)

private def mulRangeProj (G : Type) [AddCommGroup G] (p : Nat.Primes) (k : ℕ) :
    (G ⧸ mulRange G (p.1 ^ (k + 1))) →+ (G ⧸ mulRange G (p.1 ^ k)) :=
  QuotientAddGroup.map (mulRange G (p.1 ^ (k + 1))) (mulRange G (p.1 ^ k)) (AddMonoidHom.id G) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨p.1 • x, by simp [nsmulAddMonoidHom, ← mul_nsmul, pow_succ']⟩)

private def ProP (G : Type) [AddCommGroup G] (p : Nat.Primes) :
    AddSubgroup ((k : ℕ) → G ⧸ mulRange G (p.1 ^ k)) where
  carrier := {x | ∀ k, mulRangeProj G p k (x (k + 1)) = x k}
  add_mem' hx hy k := by simp [map_add, hx k, hy k]
  zero_mem' k := by simp
  neg_mem' hx k := by simp [map_neg, hx k]

private lemma proP_compat_le {G : Type} [AddCommGroup G] {p : Nat.Primes}
    (x : ProP G p) {k m : ℕ} (hkm : k ≤ m) (g : G) (hg : QuotientAddGroup.mk g = x.1 m) :
    QuotientAddGroup.mk g = x.1 k := by
  induction hkm with
  | refl => exact hg
  | @step m' _ ih =>
    apply ih
    rw [← x.2 m', ← hg]
    rfl

private def toProP (G : Type) [AddCommGroup G] :
    G →+ ((p : Nat.Primes) → ↥(ProP G p)) where
  toFun g p := ⟨fun k => QuotientAddGroup.mk g, fun _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma finset_gcd_eq_one_linear_comb {α : Type*} (S : Finset α) (f : α → ℕ)
    (hgcd : S.gcd f = 1) :
    ∃ c : α → ℤ, ∑ x ∈ S, c x * (f x : ℤ) = 1 := by
  classical
  have hgen : ∀ (T : Finset α), ∃ c : α → ℤ, ∑ x ∈ T, c x * (f x : ℤ) = ((T.gcd f : ℕ) : ℤ) := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      rcases ih with ⟨c₀, hc₀⟩
      rw [Finset.gcd_insert]
      let u := Nat.gcdA (f a) (s.gcd f)
      let v := Nat.gcdB (f a) (s.gcd f)
      have huv : (Nat.gcd (f a) (s.gcd f) : ℤ) = (f a : ℤ) * u + ((s.gcd f : ℕ) : ℤ) * v :=
        Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
      refine ⟨fun x => if x = a then u else v * c₀ x, ?_⟩
      rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hsum : ∑ x ∈ s, (if x = a then u else v * c₀ x) * (f x : ℤ) =
          v * ∑ x ∈ s, c₀ x * (f x : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        rw [if_neg hne, mul_assoc]
      rw [hsum, hc₀]
      change u * (f a : ℤ) + v * ((s.gcd f : ℕ) : ℤ) = (Nat.gcd (f a) (s.gcd f) : ℤ)
      linarith
  rcases hgen S with ⟨c, hc⟩
  exact ⟨c, by rw [hc, hgcd]; rfl⟩

private lemma toProP_injective : Function.Injective (toProP G) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hg0
  have hU_exists : ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ g ∉ U := by
    rcases t2_separation hg0 with ⟨U, V, hUo, _, hgU, h0V, hdisj⟩
    exact ⟨V, ‹IsOpen V›, h0V, fun hgV => Set.disjoint_left.1 hdisj hgU hgV⟩
  rcases hU_exists with ⟨U, hUo, h0U, hgU⟩
  rcases ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero hUo h0U with ⟨H, hHU⟩
  have hgH : g ∉ H.toAddSubgroup := fun h => hgU (hHU h)
  have : Finite (G ⧸ H.toAddSubgroup) := AddSubgroup.quotient_finite_of_isOpen H.toAddSubgroup H.isOpen
  let N : ℕ := Nat.card (G ⧸ H.toAddSubgroup)
  have hN_pos : 0 < N := Nat.card_pos
  have hN_mem : ∀ y : G, N • y ∈ H.toAddSubgroup := by
    intro y
    rw [← QuotientAddGroup.eq_zero_iff]
    change N • (QuotientAddGroup.mk y : G ⧸ H.toAddSubgroup) = 0
    have hdvd : addOrderOf (QuotientAddGroup.mk y : G ⧸ H.toAddSubgroup) ∣ N :=
      addOrderOf_dvd_natCard _
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
  have hN_ne_one : N ≠ 1 := fun h1 => hgH (by simpa [h1] using hN_mem g)
  let m : ℕ → ℕ := fun p => N / p ^ (N.factorization p)
  have hgcd : N.primeFactors.gcd m = 1 := by
    by_contra hne
    rcases Nat.exists_prime_and_dvd hne with ⟨q, hq, hqdvd⟩
    rcases Nat.exists_prime_and_dvd hN_ne_one with ⟨p₀, hp₀, hp₀dvd⟩
    have hp₀mem : p₀ ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hp₀, hp₀dvd, hN_pos.ne'⟩
    have hqN : q ∣ N :=
      (hqdvd.trans (Finset.gcd_dvd hp₀mem)).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd N p₀))
    have hqmem : q ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqN, hN_pos.ne'⟩
    have hqmq : q ∣ N / q ^ (N.factorization q) := hqdvd.trans (Finset.gcd_dvd hqmem)
    have hpow : q ^ (N.factorization q + 1) ∣ N := by
      rw [pow_succ]
      have hmul := Nat.mul_dvd_mul_left (q ^ N.factorization q) hqmq
      rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd N q)] at hmul
    have hle := (hq.pow_dvd_iff_le_factorization hN_pos.ne').1 hpow
    omega
  rcases finset_gcd_eq_one_linear_comb N.primeFactors m hgcd with ⟨c, hc⟩
  have hmg : ∀ p ∈ N.primeFactors, m p • g ∈ H.toAddSubgroup := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.1 hp).1
    have h0 : QuotientAddGroup.mk g = (0 : G ⧸ mulRange G (p ^ (N.factorization p))) := by
      have h1 := congrArg (fun f : (q : Nat.Primes) → ↥(ProP G q) => (f ⟨p, hp_prime⟩).1 (N.factorization p)) hg
      exact h1
    rw [QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨y, hy⟩
    simp only [nsmulAddMonoidHom_apply] at hy
    rw [← hy, ← mul_nsmul, Nat.mul_div_cancel' (Nat.ordProj_dvd N p)]
    exact hN_mem y
  have hsum_mem : (∑ p ∈ N.primeFactors, c p • (m p • g)) ∈ H.toAddSubgroup :=
    H.toAddSubgroup.sum_mem fun p hp => H.toAddSubgroup.zsmul_mem (hmg p hp) (c p)
  have heq : (∑ p ∈ N.primeFactors, c p • (m p • g)) = g := by
    have : ∀ p ∈ N.primeFactors, c p • (m p • g) = (c p * (m p : ℤ)) • g := fun p _ => by
      rw [← natCast_zsmul, smul_smul]
    rw [Finset.sum_congr rfl this, ← Finset.sum_smul, hc, one_zsmul]
  exact hgH (heq ▸ hsum_mem)

private lemma toProP_topEquiv {d : ℕ} (a : Fin d → G)
    (ha : DenseRange (fun c : Fin d → ℤ => ∑ i, c i • a i)) :
    (∀ p : Nat.Primes, CompactSpace ↥(ProP G p) ∧ T2Space ↥(ProP G p)) ∧
    ∃ e : G ≃ₜ+ ((p : Nat.Primes) → ↥(ProP G p)), ∀ g, e g = toProP G g := by
  classical
  have hopen : ∀ (p : Nat.Primes) (k : ℕ), IsOpen (mulRange G (p.1 ^ k) : Set G) :=
    fun p k => mulRange_isOpen a ha (p.1 ^ k) (pow_pos p.2.pos k)
  have : ∀ (p : Nat.Primes) (k : ℕ), DiscreteTopology (G ⧸ mulRange G (p.1 ^ k)) :=
    fun p k => QuotientAddGroup.discreteTopology (hopen p k)
  have : ∀ (p : Nat.Primes) (k : ℕ), Finite (G ⧸ mulRange G (p.1 ^ k)) :=
    fun p k => (mulRange_quotient_card_le a ha (p.1 ^ k) (pow_pos p.2.pos k)).1
  have hclosed : ∀ p : Nat.Primes, IsClosed (ProP G p : Set ((k : ℕ) → G ⧸ mulRange G (p.1 ^ k))) := by
    intro p
    have heq : (ProP G p : Set ((k : ℕ) → G ⧸ mulRange G (p.1 ^ k))) =
        ⋂ k : ℕ, {x | mulRangeProj G p k (x (k + 1)) = x k} := by
      ext x; simp [ProP]
    rw [heq]
    refine isClosed_iInter fun k => isClosed_eq ?_ (continuous_apply k)
    exact continuous_of_discreteTopology.comp (continuous_apply (k + 1))
  have : ∀ p : Nat.Primes, CompactSpace ↥(ProP G p) :=
    fun p => isCompact_iff_compactSpace.1 (hclosed p).isCompact
  have : ∀ p : Nat.Primes, T2Space ↥(ProP G p) := fun _ => inferInstance
  have hcont : Continuous (toProP G) :=
    continuous_pi fun p => (continuous_pi fun _ => QuotientAddGroup.continuous_mk).subtype_mk _
  have hdense : DenseRange (toProP G) := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro y
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    rcases hU with ⟨S, t, ht, hSt⟩
    have hK : ∀ p ∈ S, ∃ K : ℕ, ∀ x : ↥(ProP G p), x.1 K = (y p).1 K → x ∈ t p := by
      intro p _
      have htp : t p ∈ 𝓝 (y p) := ht p
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at htp
      rcases htp with ⟨V, hV, hVt⟩
      rw [nhds_pi, Filter.mem_pi'] at hV
      rcases hV with ⟨F, s, hs, hFs⟩
      let K : ℕ := F.sup id
      refine ⟨K, fun x hxK => ?_⟩
      apply hVt
      apply hFs
      intro k hk
      have hxk : x.1 k = (y p).1 k := by
        have hle : k ≤ K := Finset.le_sup (f := id) hk
        rcases QuotientAddGroup.mk_surjective (x.1 K) with ⟨g, hg⟩
        have h1 := proP_compat_le x hle g hg
        have h2 := proP_compat_le (y p) hle g (hg.trans hxK)
        exact h1.symm.trans h2
      rw [hxk]
      exact mem_of_mem_nhds (hs k)
    have hK' : ∀ p : Nat.Primes, ∃ K : ℕ, p ∈ S → ∀ x : ↥(ProP G p), x.1 K = (y p).1 K → x ∈ t p := by
      intro p
      by_cases hp : p ∈ S
      · rcases hK p hp with ⟨K, hK⟩
        exact ⟨K, fun _ => hK⟩
      · exact ⟨0, fun hp' => absurd hp' hp⟩
    choose K hKspec using hK'
    choose rep hrep using fun p : Nat.Primes => QuotientAddGroup.mk_surjective ((y p).1 (K p))
    have hcrt : ∀ p : Nat.Primes, ∃ e : ℕ, p ∈ S →
        e ≡ 1 [MOD p.1 ^ K p] ∧ ∀ q ∈ S, q ≠ p → e ≡ 0 [MOD q.1 ^ K q] := by
      intro p
      by_cases hp : p ∈ S
      · rcases finset_crt S K (fun q => if q = p then 1 else 0) with ⟨e, he⟩
        refine ⟨e, fun _ => ⟨?_, ?_⟩⟩
        · simpa using he p hp
        · intro q hq hqp; simpa [hqp] using he q hq
      · exact ⟨0, fun hp' => absurd hp' hp⟩
    choose e he using hcrt
    let g : G := ∑ p ∈ S, e p • rep p
    refine ⟨toProP G g, ?_, ⟨g, rfl⟩⟩
    apply hSt
    intro q hq
    apply hKspec q hq
    show QuotientAddGroup.mk g = (y q).1 (K q)
    rw [← hrep q, eq_comm, QuotientAddGroup.eq]
    have hdecomp : -rep q + g =
        (((e q : ℤ) - 1) • rep q) + ∑ p ∈ S.erase q, e p • rep p := by
      have h1 : g = e q • rep q + ∑ p ∈ S.erase q, e p • rep p := by
        simp only [g]
        rw [← Finset.add_sum_erase _ _ hq]
      rw [h1, ← add_assoc]
      congr 1
      rw [sub_zsmul, one_zsmul, natCast_zsmul]
      abel
    rw [hdecomp]
    refine (mulRange G (q.1 ^ K q)).add_mem ?_ ((mulRange G (q.1 ^ K q)).sum_mem fun p hp => ?_)
    · have h1' := (he q hq).1
      have hdvd : ((q.1 ^ K q : ℕ) : ℤ) ∣ (e q : ℤ) - 1 := by
        have hmod : (1 : ℤ) ≡ (e q : ℤ) [ZMOD ((q.1 ^ K q : ℕ) : ℤ)] :=
          (Int.natCast_modEq_iff.2 h1').symm
        exact Int.modEq_iff_dvd.1 hmod
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t • rep q, ?_⟩
      show (q.1 ^ K q) • (t • rep q) = ((e q : ℤ) - 1) • rep q
      rw [← natCast_zsmul, smul_smul, ← ht]
    · have hpS : p ∈ S := Finset.mem_of_mem_erase hp
      have hpq : q ≠ p := (Finset.ne_of_mem_erase hp).symm
      have h0' := (he p hpS).2 q hq hpq
      have hdvd : q.1 ^ K q ∣ e p := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h0')
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t • rep p, ?_⟩
      show (q.1 ^ K q) • (t • rep p) = e p • rep p
      rw [← mul_nsmul, mul_comm, ← ht]
  have hsurj : Function.Surjective (toProP G) := by
    have hcl : IsClosed (Set.range (toProP G)) := (isCompact_range hcont).isClosed
    have huniv : Set.range (toProP G) = Set.univ := by
      rw [← hcl.closure_eq, hdense.closure_eq]
    exact Set.range_eq_univ.1 huniv
  have hbij : Function.Bijective (toProP G) := ⟨toProP_injective, hsurj⟩
  let e_add : G ≃+ ((p : Nat.Primes) → ↥(ProP G p)) := AddEquiv.ofBijective (toProP G) hbij
  let e_top : G ≃ₜ ((p : Nat.Primes) → ↥(ProP G p)) :=
    hcont.homeoOfEquivCompactToT2 (f := e_add.toEquiv)
  exact ⟨fun p => ⟨inferInstance, inferInstance⟩,
    ⟨{ toAddEquiv := e_add
       continuous_toFun := e_top.continuous_toFun
       continuous_invFun := e_top.continuous_invFun }, fun _ => rfl⟩⟩

end ProfiniteDecomp

/-! Section 5: `ℤ_[p]`-module structure and classification of `ProP G p` -/

private lemma nsmul_eq_of_modEq_mulRange {G : Type} [AddCommGroup G] {p : Nat.Primes} {k a b : ℕ}
    (h : a ≡ b [MOD p.1 ^ k]) (x : G ⧸ mulRange G (p.1 ^ k)) : a • x = b • x := by
  rcases QuotientAddGroup.mk_surjective x with ⟨g, rfl⟩
  rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
  have hdvd : ((p.1 ^ k : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) :=
    Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 h)
  rcases hdvd with ⟨t, ht⟩
  refine ⟨t • g, ?_⟩
  show (p.1 ^ k) • (t • g) = -(a • g) + b • g
  rw [← natCast_zsmul, smul_smul, ← ht, sub_zsmul, natCast_zsmul, natCast_zsmul]
  abel

private noncomputable def quotPadicSMul (G : Type) [AddCommGroup G] (p : Nat.Primes) (k : ℕ) :
    SMul ℤ_[p.1] (G ⧸ mulRange G (p.1 ^ k)) where
  smul z x := (PadicInt.toZModPow k z).val • x

private noncomputable def quotPadicModule (G : Type) [AddCommGroup G] (p : Nat.Primes) (k : ℕ) :
    Module ℤ_[p.1] (G ⧸ mulRange G (p.1 ^ k)) := by
  letI := quotPadicSMul G p k
  exact
    { one_smul := fun x => by
        show (PadicInt.toZModPow (p := p.1) k 1).val • x = x
        rw [map_one]
        have hmod : (1 : ZMod (p.1 ^ k)).val ≡ 1 [MOD p.1 ^ k] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [nsmul_eq_of_modEq_mulRange hmod, one_nsmul]
      mul_smul := fun z₁ z₂ x => by
        show (PadicInt.toZModPow (p := p.1) k (z₁ * z₂)).val • x =
          (PadicInt.toZModPow (p := p.1) k z₁).val • ((PadicInt.toZModPow (p := p.1) k z₂).val • x)
        rw [map_mul, ← mul_nsmul, Nat.mul_comm ((PadicInt.toZModPow (p := p.1) k z₂).val)]
        have hmod : ((PadicInt.toZModPow (p := p.1) k z₁) * (PadicInt.toZModPow (p := p.1) k z₂)).val ≡
            (PadicInt.toZModPow (p := p.1) k z₁).val * (PadicInt.toZModPow (p := p.1) k z₂).val [MOD p.1 ^ k] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact nsmul_eq_of_modEq_mulRange hmod x
      smul_zero := fun _ => nsmul_zero _
      smul_add := fun _ _ _ => nsmul_add _ _ _
      add_smul := fun z₁ z₂ x => by
        show (PadicInt.toZModPow (p := p.1) k (z₁ + z₂)).val • x =
          (PadicInt.toZModPow (p := p.1) k z₁).val • x + (PadicInt.toZModPow (p := p.1) k z₂).val • x
        rw [map_add, ← add_nsmul]
        have hmod : ((PadicInt.toZModPow (p := p.1) k z₁) + (PadicInt.toZModPow (p := p.1) k z₂)).val ≡
            (PadicInt.toZModPow (p := p.1) k z₁).val + (PadicInt.toZModPow (p := p.1) k z₂).val [MOD p.1 ^ k] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact nsmul_eq_of_modEq_mulRange hmod x
      zero_smul := fun x => by
        show (PadicInt.toZModPow (p := p.1) k 0).val • x = 0
        simp }

private lemma padicInt_continuous_toZModPow (p : Nat.Primes) (k : ℕ) :
    Continuous (PadicInt.toZModPow k : ℤ_[p.1] → ZMod (p.1 ^ k)) := by
  rw [continuous_discrete_rng]
  intro y
  rw [Metric.isOpen_iff]
  intro z hz
  refine ⟨(p.1 : ℝ) ^ (-k : ℤ), zpow_pos (by exact_mod_cast p.2.pos) (-k : ℤ), fun w hw => ?_⟩
  have hmem : w - z ∈ Ideal.span {(p.1 : ℤ_[p.1]) ^ k} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (w - z) k).1 (le_of_lt (by simpa [dist_eq_norm] using hw))
  rw [← PadicInt.ker_toZModPow k, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
  rw [hmem, hz]

private noncomputable def proPPadicModule (G : Type) [AddCommGroup G] (p : Nat.Primes) :
    Module ℤ_[p.1] ↥(ProP G p) := by
  letI : ∀ k, Module ℤ_[p.1] (G ⧸ mulRange G (p.1 ^ k)) := quotPadicModule G p
  let S : Submodule ℤ_[p.1] ((k : ℕ) → G ⧸ mulRange G (p.1 ^ k)) :=
    { toAddSubmonoid := (ProP G p).toAddSubmonoid
      smul_mem' := fun z x hx k => by
        have hsmul : ∀ m (y : G ⧸ mulRange G (p.1 ^ m)),
            z • y = (PadicInt.toZModPow m z).val • y := fun _ _ => rfl
        rw [Pi.smul_apply, Pi.smul_apply, hsmul, hsmul, map_nsmul, hx k]
        have hmod : (PadicInt.toZModPow (k + 1) z).val ≡ (PadicInt.toZModPow k z).val [MOD p.1 ^ k] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
            ZMod.natCast_val, PadicInt.cast_toZModPow k (k + 1) (Nat.le_succ k) z]
        exact nsmul_eq_of_modEq_mulRange hmod (x k) }
  exact inferInstanceAs (Module ℤ_[p.1] S)

section ProPClassify

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private lemma proPPadic_continuousSMul {d : ℕ} (a : Fin d → G)
    (ha : DenseRange (fun c : Fin d → ℤ => ∑ i, c i • a i)) (p : Nat.Primes) :
    @ContinuousSMul ℤ_[p.1] ↥(ProP G p) (proPPadicModule G p).toSMul _ _ := by
  letI : Module ℤ_[p.1] ↥(ProP G p) := proPPadicModule G p
  have hopen : ∀ k : ℕ, IsOpen (mulRange G (p.1 ^ k) : Set G) :=
    fun k => mulRange_isOpen a ha (p.1 ^ k) (pow_pos p.2.pos k)
  have : ∀ k : ℕ, DiscreteTopology (G ⧸ mulRange G (p.1 ^ k)) :=
    fun k => QuotientAddGroup.discreteTopology (hopen k)
  constructor
  refine (continuous_pi fun k => ?_).subtype_mk _
  have h2 : Continuous (fun zx : ℤ_[p.1] × ↥(ProP G p) => zx.2.1 k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  exact (continuous_of_discreteTopology
      (f := fun u : ZMod (p.1 ^ k) × (G ⧸ mulRange G (p.1 ^ k)) => u.1.val • u.2)).comp
    (((padicInt_continuous_toZModPow p k).comp continuous_fst).prodMk h2)

private lemma primaryFactor_torsion_discrete (p : Nat.Primes) (m : ℕ+ →₀ ℕ) :
    DiscreteTopology ((e : ℕ+) → Fin (m e) → ZMod (p.1 ^ (e : ℕ))) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have heq : ({x} : Set ((e : ℕ+) → Fin (m e) → ZMod (p.1 ^ (e : ℕ)))) =
      ⋂ e ∈ m.support, (fun y : (e : ℕ+) → Fin (m e) → ZMod (p.1 ^ (e : ℕ)) => y e) ⁻¹' {x e} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro rfl _ _; rfl
    · intro h
      ext e j
      have he : e ∈ m.support := Finsupp.mem_support_iff.2 (Nat.pos_of_ne_zero (Fin.pos j).ne').ne'
      exact congrFun (h e he) j
  rw [heq]
  exact isOpen_biInter_finset fun e _ =>
    (isOpen_discrete ({x e} : Set (Fin (m e) → ZMod (p.1 ^ (e : ℕ))))).preimage (continuous_apply e)

private def zmodPowCongr (p : Nat.Primes) {a b : ℕ} (h : a = b) :
    ZMod (p.1 ^ a) ≃+ ZMod (p.1 ^ b) :=
  h ▸ AddEquiv.refl _

private lemma proP_classify {d : ℕ} (a : Fin d → G)
    (ha : DenseRange (fun c : Fin d → ℤ => ∑ i, c i • a i)) (p : Nat.Primes) :
    ∃ (r : ℕ) (m : ℕ+ →₀ ℕ),
      r + ∑ e ∈ m.support, m e ≤ d ∧
      Nonempty (↥(ProP G p) ≃ₜ+ PrimaryFactor p r m) := by
  classical
  rcases toProP_topEquiv a ha with ⟨hCT, ⟨eG, heG⟩⟩
  have : CompactSpace ↥(ProP G p) := (hCT p).1
  have : T2Space ↥(ProP G p) := (hCT p).2
  letI : Module ℤ_[p.1] ↥(ProP G p) := proPPadicModule G p
  have : ContinuousSMul ℤ_[p.1] ↥(ProP G p) := proPPadic_continuousSMul a ha p
  -- Step 1: Show `↥(ProP G p)` is finitely generated as a `ℤ_[p.1]`-module by `b i = toProP G (a i) p`
  let b : Fin d → ↥(ProP G p) := fun i => toProP G (a i) p
  let ψ : (Fin d → ℤ_[p.1]) →ₗ[ℤ_[p.1]] ↥(ProP G p) :=
    { toFun := fun z => ∑ i, z i • b i
      map_add' := fun z₁ z₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z => by simp [Finset.smul_sum, smul_smul] }
  have hψ_cont : Continuous ψ := by
    change Continuous (fun z : Fin d → ℤ_[p.1] => ∑ i : Fin d, z i • b i)
    exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hψ_surj : Function.Surjective ψ := by
    have hcl : IsClosed (Set.range ψ) := (isCompact_range hψ_cont).isClosed
    have hproj_surj : Function.Surjective (fun g : G => toProP G g p) := fun x => by
      rcases eG.surjective (Pi.single p x) with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      dsimp only
      rw [← heG g]
      simpa using congrFun hg p
    have hproj_cont : Continuous (fun g : G => toProP G g p) := by
      have heq : (fun g : G => toProP G g p) = fun g => eG g p := funext fun g => (heG g).symm ▸ rfl
      rw [heq]
      exact (continuous_apply p).comp eG.continuous
    have hdense : DenseRange (fun c : Fin d → ℤ => toProP G (∑ i, c i • a i) p) :=
      DenseRange.comp hproj_surj.denseRange ha hproj_cont
    have hsub : Set.range (fun c : Fin d → ℤ => toProP G (∑ i, c i • a i) p) ⊆ Set.range ψ := by
      rintro _ ⟨c, rfl⟩
      refine ⟨fun i => (c i : ℤ_[p.1]), ?_⟩
      show ∑ i, (c i : ℤ_[p.1]) • toProP G (a i) p = toProP G (∑ i, c i • a i) p
      have hzc : ∀ (k : ℤ) (x : ↥(ProP G p)), (k : ℤ_[p.1]) • x = k • x := fun k x => by
        rw [← zsmul_one, smul_assoc, one_smul]
      simp only [hzc, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
    have huniv : Set.range ψ = Set.univ := by
      have h1 := closure_mono hsub
      rw [hdense.closure_eq, hcl.closure_eq] at h1
      exact Set.univ_subset_iff.1 h1
    exact Set.range_eq_univ.1 huniv
  have : Module.Finite ℤ_[p.1] ↥(ProP G p) := Module.Finite.of_surjective ψ hψ_surj
  -- Step 2: Apply Mathlib's PID structure theorem
  rcases Module.equiv_free_prod_directSum (R := ℤ_[p.1]) (M := ↥(ProP G p)) with
    ⟨r, ι, hι, π, hπ, exp, ⟨e_pid⟩⟩
  letI := hι
  -- Each quotient `ℤ_[p] ⧸ (π i ^ exp i)` is additively isomorphic to `ZMod (p ^ exp i)`
  have hquot : ∀ i : ι, Nonempty ((ℤ_[p.1] ⧸ Ideal.span {π i ^ exp i}) ≃+ ZMod (p.1 ^ exp i)) := by
    intro i
    have hassoc : Associated (π i) (p.1 : ℤ_[p.1]) :=
      IsDiscreteValuationRing.associated_of_irreducible ℤ_[p.1] (hπ i) PadicInt.irreducible_p
    have hassoc_pow : Associated (π i ^ exp i) ((p.1 : ℤ_[p.1]) ^ exp i) := by
      rcases hassoc with ⟨u, hu⟩
      exact ⟨u ^ exp i, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
    have hspan : Ideal.span {π i ^ exp i} = Ideal.span {(p.1 : ℤ_[p.1]) ^ exp i} :=
      Ideal.span_singleton_eq_span_singleton.2 hassoc_pow
    let f_mod : ℤ_[p.1] →+ ZMod (p.1 ^ exp i) := (PadicInt.toZModPow (p := p.1) (exp i)).toAddMonoidHom
    have hsurj_mod : Function.Surjective f_mod :=
      fun z => ⟨(z.val : ℤ_[p.1]), by
        show PadicInt.toZModPow (p := p.1) (exp i) (z.val : ℤ_[p.1]) = z
        rw [map_natCast, ZMod.natCast_zmod_val]⟩
    have hker_mod : f_mod.ker = (Ideal.span {π i ^ exp i}).toAddSubgroup := by
      rw [hspan, ← PadicInt.ker_toZModPow (exp i)]
      rfl
    exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hker_mod.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f_mod hsurj_mod))⟩
  let eq_i := fun i => Classical.choice (hquot i)
  -- Collect positive exponents into `m : ℕ+ →₀ ℕ`
  let m : ℕ+ →₀ ℕ :=
    Finsupp.onFinset
      ((Finset.univ.filter fun i : ι => 0 < exp i).image fun i =>
        match exp i with
        | 0 => 1
        | t + 1 => ⟨t + 1, Nat.succ_pos t⟩)
      (fun e : ℕ+ => (Finset.univ.filter fun i : ι => exp i = (e : ℕ)).card)
      (fun e he => by
        rcases Finset.card_pos.1 (Nat.pos_of_ne_zero he) with ⟨i, hi⟩
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_image]
        refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2 ▸ e.pos⟩, ?_⟩
        rw [hi.2]
        cases h : (e : ℕ) with
        | zero => exact absurd h e.ne_zero
        | succ t => exact Subtype.ext h.symm)
  -- Build additive equivalence between `⨁ i, ℤ_[p] ⧸ (π i ^ exp i)` and `(e : ℕ+) → Fin (m e) → ZMod (p^e)`
  have htors_equiv :
      Nonempty ((⨁ i : ι, ℤ_[p.1] ⧸ Ideal.span {π i ^ exp i}) ≃+
        ((e : ℕ+) → Fin (m e) → ZMod (p.1 ^ (e : ℕ)))) := by
    have e1 : (⨁ i : ι, ℤ_[p.1] ⧸ Ideal.span {π i ^ exp i}) ≃+
        ((i : ι) → ZMod (p.1 ^ exp i)) :=
      (DirectSum.addEquivProd _).trans (AddEquiv.piCongrRight eq_i)
    -- Drop `exp i = 0` factors (which are `ZMod 1`, trivial)
    let e2 : ((i : ι) → ZMod (p.1 ^ exp i)) ≃+
        ((i : {i : ι // 0 < exp i}) → ZMod (p.1 ^ exp i.1)) :=
      { toFun := fun f i => f i.1
        invFun := fun g i => if h : 0 < exp i then g ⟨i, h⟩ else 0
        left_inv := fun f => by
          ext i
          by_cases h : 0 < exp i
          · simp [dif_pos h]
          · simp only [dif_neg h]
            have h0 : exp i = 0 := by omega
            have hsub : Subsingleton (ZMod (p.1 ^ exp i)) := by rw [h0, pow_zero]; infer_instance
            exact Subsingleton.elim _ _
        right_inv := fun g => by ext i; simp [dif_pos i.2]
        map_add' := fun _ _ => rfl }
    -- Group `{i : ι // 0 < exp i}` by `exp i`
    have hfib : ∀ e : ℕ+, Nonempty ({i : ι // exp i = (e : ℕ)} ≃ Fin (m e)) := fun e => by
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simp only [Fintype.card_subtype, Fintype.card_fin]
      rfl
    let σe := fun e => Classical.choice (hfib e)
    let e3 : ((i : {i : ι // 0 < exp i}) → ZMod (p.1 ^ exp i.1)) ≃+
        ((e : ℕ+) → Fin (m e) → ZMod (p.1 ^ (e : ℕ))) :=
      { toFun := fun g e j =>
          let i := (σe e).symm j
          zmodPowCongr p i.2 (g ⟨i.1, by rw [i.2]; exact e.pos⟩)
        invFun := fun h i =>
          let e : ℕ+ := ⟨exp i.1, i.2⟩
          h e (σe e ⟨i.1, rfl⟩)
        left_inv := fun g => by
          ext i
          let e : ℕ+ := ⟨exp i.1, i.2⟩
          have h1 : (σe e).symm (σe e ⟨i.1, rfl⟩) = ⟨i.1, rfl⟩ := (σe e).symm_apply_apply _
          have aux : ∀ (x : {u : ι // exp u = e.1}), x = ⟨i.1, rfl⟩ →
              zmodPowCongr p x.2 (g ⟨x.1, by rw [x.2]; exact e.pos⟩) = g i := by
            rintro _ rfl; rfl
          exact aux _ h1
        right_inv := fun h => by
          ext e j
          have aux : ∀ (e' : ℕ+) (he : e' = e) (i : ι) (hi : exp i = e'.1)
              (_ : (σe e).symm j = ⟨i, hi.trans (congrArg PNat.val he)⟩),
              zmodPowCongr p (congrArg PNat.val he) (h e' (σe e' ⟨i, hi⟩)) = h e j := by
            rintro e' rfl i hi hσ
            change h e' (σe e' ⟨i, hi⟩) = h e' j
            rw [← hσ, Equiv.apply_symm_apply]
          exact aux ⟨exp ((σe e).symm j).1, by rw [((σe e).symm j).2]; exact e.pos⟩
            (Subtype.ext ((σe e).symm j).2) ((σe e).symm j).1 rfl rfl
        map_add' := fun g₁ g₂ => by
          ext e j
          exact map_add (zmodPowCongr p _) _ _ }
    exact ⟨(e1.trans e2).trans e3⟩
  rcases htors_equiv with ⟨e_tors⟩
  -- Combine free + torsion parts into an additive equivalence `e_full : PrimaryFactor p r m ≃+ ↥(ProP G p)`
  let e_free : (Fin r → ℤ_[p.1]) ≃ₗ[ℤ_[p.1]] (Fin r →₀ ℤ_[p.1]) :=
    (Finsupp.linearEquivFunOnFinite ℤ_[p.1] ℤ_[p.1] (Fin r)).symm
  let e_full : PrimaryFactor p r m ≃+ ↥(ProP G p) :=
    (AddEquiv.prodCongr e_free.toAddEquiv e_tors.symm).trans e_pid.symm.toAddEquiv
  -- Step 3: Prove `e_full` is continuous, hence a `ContinuousAddEquiv` (compact → T2)
  have he_cont : Continuous e_full := by
    have hsplit : (e_full : PrimaryFactor p r m → ↥(ProP G p)) =
        fun x => (∑ i : Fin r, x.1 i • e_pid.symm (Finsupp.single i 1, 0)) +
          e_pid.symm (0, e_tors.symm x.2) := by
      funext x
      have h1 : e_full x = e_pid.symm (e_free x.1, 0) + e_pid.symm (0, e_tors.symm x.2) := by
        change e_pid.symm (e_free x.1, e_tors.symm x.2) = _
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [h1]
      congr 1
      have hfree : (e_free x.1, (0 : ⨁ i : ι, ℤ_[p.1] ⧸ Ideal.span {π i ^ exp i})) =
          ∑ i : Fin r, x.1 i • (Finsupp.single i (1 : ℤ_[p.1]), 0) := by
        refine Prod.ext ?_ ?_
        · ext j
          simp only [Prod.fst_sum, Prod.smul_fst, Finsupp.coe_finsetSum, Finsupp.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
          simp [e_free]
        · simp [Prod.snd_sum]
      rw [hfree, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul e_pid.symm (x.1 i) _
    rw [hsplit]
    have : DiscreteTopology ((e : ℕ+) → Fin (m e) → ZMod (p.1 ^ (e : ℕ))) :=
      primaryFactor_torsion_discrete p m
    refine Continuous.add ?_
      ((continuous_of_discreteTopology
        (f := fun w : ((e : ℕ+) → Fin (m e) → ZMod (p.1 ^ (e : ℕ))) =>
          e_pid.symm (0, e_tors.symm w))).comp continuous_snd)
    exact continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul continuous_const
  have : CompactSpace (PrimaryFactor p r m) := inferInstance
  let e_homeo : PrimaryFactor p r m ≃ₜ ↥(ProP G p) :=
    he_cont.homeoOfEquivCompactToT2 (f := e_full.toEquiv)
  let e_top : ↥(ProP G p) ≃ₜ+ PrimaryFactor p r m :=
    ({ toAddEquiv := e_full
       continuous_toFun := e_homeo.continuous_toFun
       continuous_invFun := e_homeo.continuous_invFun } : PrimaryFactor p r m ≃ₜ+ ↥(ProP G p)).symm
  -- Step 4: Rank bound `r + ∑ e ∈ m.support, m e ≤ d` via `Nat.card (G / pG) ≤ p ^ d`
  have hbound : r + ∑ e ∈ m.support, m e ≤ d := by
    have hcard_fac : Nat.card (PrimaryFactor p r m ⧸ mulRange (PrimaryFactor p r m) p.1) =
        p.1 ^ (r + ∑ e ∈ m.support, m e) := by
      have h1 := primaryFactor_quot_mulRange_card p r m 1
      simp only [pow_one, one_mul] at h1
      have hmin : ∀ e ∈ m.support, m e * min (e : ℕ) 1 = m e := fun e _ => by
        rw [min_eq_right e.pos, mul_one]
      rw [Finset.sum_congr rfl hmin] at h1
      exact h1
    have hcard_pro : Nat.card (↥(ProP G p) ⧸ mulRange ↥(ProP G p) p.1) =
        p.1 ^ (r + ∑ e ∈ m.support, m e) := by
      rw [natCard_quot_mulRange_congr e_top.toAddEquiv p.1, hcard_fac]
    have hsurj_q : Function.Surjective
        (QuotientAddGroup.map (mulRange G p.1) (mulRange ↥(ProP G p) p.1)
          ((Pi.evalAddMonoidHom _ p).comp (toProP G)) (by
            rintro _ ⟨x, rfl⟩
            exact ⟨toProP G x p, by simp [map_nsmul]⟩)) := by
      intro qx
      rcases QuotientAddGroup.mk_surjective qx with ⟨x, rfl⟩
      rcases eG.surjective (Pi.single p x) with ⟨g, hg⟩
      refine ⟨QuotientAddGroup.mk g, ?_⟩
      change QuotientAddGroup.mk (toProP G g p) = QuotientAddGroup.mk x
      congr 1
      rw [← heG g]
      simpa using congrFun hg p
    have : Finite (G ⧸ mulRange G p.1) := (mulRange_quotient_card_le a ha p.1 p.2.pos).1
    have hle1 : Nat.card (↥(ProP G p) ⧸ mulRange ↥(ProP G p) p.1) ≤
        Nat.card (G ⧸ mulRange G p.1) :=
      Nat.card_le_card_of_surjective _ hsurj_q
    have hle2 : Nat.card (G ⧸ mulRange G p.1) ≤ p.1 ^ d :=
      (mulRange_quotient_card_le a ha p.1 p.2.pos).2
    have hpow : p.1 ^ (r + ∑ e ∈ m.support, m e) ≤ p.1 ^ d := hcard_pro ▸ hle1.trans hle2
    exact (Nat.pow_le_pow_iff_right p.2.one_lt).1 hpow
  exact ⟨r, m, hbound, ⟨e_top⟩⟩

end ProPClassify

/-! Section 6: Assemble the full theorem -/

theorem main_proof :
    (∀ (G : Type) [AddCommGroup G] [TopologicalSpace G]
      [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (d : ℕ), IsTopGenBy G d →
      (∃ (r : Nat.Primes → ℕ) (m : Nat.Primes → (ℕ+ →₀ ℕ)),
        (∀ p, r p + ∑ e ∈ (m p).support, m p e ≤ d) ∧
        Nonempty (G ≃ₜ+ PrimaryModel r m)) ∧
      (∃ (k : ℕ) (n : Fin k → (Nat.Primes → ℕ∞)),
        k ≤ d ∧ (∀ i, n i ≠ 0) ∧ Monotone n ∧
        Nonempty (G ≃ₜ+ ((i : Fin k) → Procyclic (n i))))) ∧
    (∀ (d : ℕ) (r : Nat.Primes → ℕ) (m : Nat.Primes → (ℕ+ →₀ ℕ)),
      (∀ p, r p + ∑ e ∈ (m p).support, m p e ≤ d) →
      IsTopologicalAddGroup (PrimaryModel r m) ∧
      CompactSpace (PrimaryModel r m) ∧
      T2Space (PrimaryModel r m) ∧
      TotallyDisconnectedSpace (PrimaryModel r m) ∧
      IsTopGenBy (PrimaryModel r m) d) ∧
    (∀ (k : ℕ) (n : Fin k → (Nat.Primes → ℕ∞)),
      IsTopologicalAddGroup ((i : Fin k) → Procyclic (n i)) ∧
      CompactSpace ((i : Fin k) → Procyclic (n i)) ∧
      T2Space ((i : Fin k) → Procyclic (n i)) ∧
      TotallyDisconnectedSpace ((i : Fin k) → Procyclic (n i)) ∧
      IsTopGenBy ((i : Fin k) → Procyclic (n i)) k) ∧
    (∀ (r₁ r₂ : Nat.Primes → ℕ) (m₁ m₂ : Nat.Primes → (ℕ+ →₀ ℕ)),
      Nonempty (PrimaryModel r₁ m₁ ≃ₜ+ PrimaryModel r₂ m₂) ↔ r₁ = r₂ ∧ m₁ = m₂) ∧
    (∀ (k₁ k₂ : ℕ) (n₁ : Fin k₁ → (Nat.Primes → ℕ∞)) (n₂ : Fin k₂ → (Nat.Primes → ℕ∞)),
      (∀ i, n₁ i ≠ 0) → Monotone n₁ →
      (∀ j, n₂ j ≠ 0) → Monotone n₂ →
      (Nonempty (((i : Fin k₁) → Procyclic (n₁ i)) ≃ₜ+ ((j : Fin k₂) → Procyclic (n₂ j))) ↔
        ∃ h : k₁ = k₂, ∀ i, n₁ i = n₂ (Fin.cast h i))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ d ⟨a, ha⟩
    rcases toProP_topEquiv a ha with ⟨_, ⟨eG, _⟩⟩
    choose r m hbm he using fun p : Nat.Primes => proP_classify a ha p
    have ePrim : G ≃ₜ+ PrimaryModel r m :=
      eG.trans (continuousAddEquiv_piCongrRight fun p => Classical.choice (he p))
    rcases primaryModel_equiv_pi_procyclic d r m hbm with ⟨k, n, hkd, hn0, hnm, ⟨eSup⟩⟩
    exact ⟨⟨r, m, hbm, ⟨ePrim⟩⟩, ⟨k, n, hkd, hn0, hnm, ⟨ePrim.trans eSup⟩⟩⟩
  · intro d r m hbm
    rcases primaryModel_topological_props r m with ⟨h1, h2, h3, h4⟩
    rcases primaryModel_equiv_pi_procyclic d r m hbm with ⟨k, n, hkd, _, _, ⟨eSup⟩⟩
    have hgen : IsTopGenBy (PrimaryModel r m) d :=
      isTopGenBy_mono hkd (isTopGenBy_of_equiv eSup.symm (pi_procyclic_isTopGenBy k n))
    exact ⟨h1, h2, h3, h4, hgen⟩
  · intro k n
    rcases pi_procyclic_topological_props k n with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4, pi_procyclic_isTopGenBy k n⟩
  · intro r₁ r₂ m₁ m₂
    constructor
    · rintro ⟨e⟩; exact primaryModel_unique e.toAddEquiv
    · rintro ⟨rfl, rfl⟩; exact ⟨ContinuousAddEquiv.refl _⟩
  · intro k₁ k₂ n₁ n₂ hn₁0 hn₁m hn₂0 hn₂m
    constructor
    · rintro ⟨e⟩; exact pi_procyclic_unique hn₁0 hn₁m hn₂0 hn₂m e
    · rintro ⟨h, hne⟩
      subst h
      have heq : n₁ = n₂ := funext fun i => by simpa using hne i
      subst heq
      exact ⟨ContinuousAddEquiv.refl _⟩

end OMA.P_mo_437070_c3

theorem OMA.solution : type_of% @OMA.S_mo_437070_c3.main :=
  OMA.P_mo_437070_c3.main_proof
