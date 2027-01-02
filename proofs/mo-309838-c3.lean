import OMAStatements.S_mo_309838_c3

/-!
Proof of `OMA.S_mo_309838_c3.main`.

The reduction from `X → Y` to `G × H` acting on `X → Y / K` under `compat` follows
`mo-309838-c2`. We further show that this pullback relation equals the orbit relation
of `combinedGroup G H K X Y`, factor the fixed-point count of each `(g, h)` over the
cycles of `g` on `X`, express `|Fix_{Y/K}(h^r)|` both as the average over `k ∈ K` of
`|{y ∈ Y | k • (h^r • y) = y}|` via orbit-stabilizer and as the Harary-Palmer divisor
sum over the cycles of `recolorPerm compat h` on `Y / K`.
-/

namespace OMA.P_mo_309838_c3

open OMA.S_mo_309838_c3

abbrev Colors (K Y : Type) [Group K] [MulAction K Y] :=
  Quotient (MulAction.orbitRel K Y)

/-- `recolorPerm compat` as a group homomorphism `H →* Equiv.Perm (Colors K Y)`. -/
def recolorHom {H K Y : Type} [Group H] [Group K] [MulAction H Y] [MulAction K Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b)) :
    H →* Equiv.Perm (Colors K Y) where
  toFun := recolorPerm compat
  map_one' := by
    ext c
    induction c using Quotient.inductionOn with
    | _ y => exact congrArg (Quotient.mk _) (one_smul H y)
  map_mul' h₁ h₂ := by
    ext c
    induction c using Quotient.inductionOn with
    | _ y => exact congrArg (Quotient.mk _) (mul_smul h₁ h₂ y)

lemma recolorPerm_mk {H K Y : Type} [Group H] [Group K] [MulAction H Y] [MulAction K Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b))
    (h : H) (y : Y) :
    recolorPerm compat h (Quotient.mk (MulAction.orbitRel K Y) y) =
      Quotient.mk (MulAction.orbitRel K Y) (h • y) :=
  rfl

lemma recolorPerm_pow {H K Y : Type} [Group H] [Group K] [MulAction H Y] [MulAction K Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b))
    (h : H) (n : ℕ) :
    (recolorPerm compat h) ^ n = recolorPerm compat (h ^ n) :=
  (map_pow (recolorHom compat) h n).symm

/-- Induced `MulAction` of `G × H` on `X → Colors K Y`. -/
def ghAction {G H K X Y : Type} [Group G] [Group H] [Group K]
    [MulAction G X] [MulAction H Y] [MulAction K Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b)) :
    MulAction (G × H) (X → Colors K Y) where
  smul p c x := recolorPerm compat p.2 (c (p.1⁻¹ • x))
  one_smul c := by
    funext x
    change recolorPerm compat (1 : H) (c ((1 : G)⁻¹ • x)) = c x
    rw [inv_one, one_smul]
    exact congrFun (congrArg DFunLike.coe (recolorHom compat).map_one) (c x)
  mul_smul p q c := by
    funext x
    change recolorPerm compat (p.2 * q.2) (c ((p.1 * q.1)⁻¹ • x)) =
      recolorPerm compat p.2 (recolorPerm compat q.2 (c (q.1⁻¹ • p.1⁻¹ • x)))
    rw [mul_inv_rev, mul_smul]
    exact congrFun (congrArg DFunLike.coe ((recolorHom compat).map_mul p.2 q.2)) _

/-- Orbit equivalence relation of `combinedGroup` matches the one-step relation and
pulls back the `G × H`-orbit relation on `X → Colors K Y`. -/
lemma combinedGroup_orbitRel_iff {G H K X Y : Type} [Group G] [Group H] [Group K]
    [MulAction G X] [MulAction H Y] [MulAction K Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b)) :
    letI := ghAction (G := G) (X := X) compat
    let π : (X → Y) → (X → Colors K Y) := fun f x => Quotient.mk _ (f x)
    (∀ f t : X → Y,
      MulAction.orbitRel (combinedGroup G H K X Y) (X → Y) f t ↔
        MulAction.orbitRel (G × H) (X → Colors K Y) (π f) (π t)) ∧
    (∀ f t : X → Y,
      MulAction.orbitRel (G × H) (X → Colors K Y) (π f) (π t) ↔
        ∃ (g : G) (h : H) (k : X → K), ∀ x, t x = k x • (h • f (g⁻¹ • x))) := by
  let := ghAction (G := G) (X := X) compat
  let π : (X → Y) → (X → Colors K Y) := fun f x => Quotient.mk _ (f x)
  let S := MulAction.orbitRel (G × H) (X → Colors K Y)
  have hS_iff : ∀ f t : X → Y,
      S (π f) (π t) ↔
        ∃ (g : G) (h : H) (k : X → K), ∀ x, t x = k x • (h • f (g⁻¹ • x)) := by
    intro f t
    refine Iff.trans (show S (π f) (π t) ↔ S (π t) (π f) from ⟨S.symm, S.symm⟩) ?_
    change (∃ p : G × H, p • π f = π t) ↔ _
    constructor
    · rintro ⟨⟨g, h⟩, e⟩
      have he : ∀ x, ∃ k : K, k • (h • f (g⁻¹ • x)) = t x := by
        intro x
        exact Quotient.exact (show Quotient.mk (MulAction.orbitRel K Y) (t x) =
          Quotient.mk _ (h • f (g⁻¹ • x)) from (congrFun e x).symm)
      choose k hk using he
      exact ⟨g, h, k, fun x => (hk x).symm⟩
    · rintro ⟨g, h, k, hk⟩
      refine ⟨(g, h), ?_⟩
      funext x
      change Quotient.mk (MulAction.orbitRel K Y) (h • f (g⁻¹ • x)) =
        Quotient.mk _ (t x)
      symm
      apply Quotient.sound
      exact ⟨k x, (hk x).symm⟩
  have hcomb : ∀ σ ∈ combinedGroup G H K X Y, ∀ f : X → Y, S (π f) (π (σ f)) := by
    intro σ hσ
    refine Subgroup.closure_induction (p := fun σ _ => ∀ f : X → Y, S (π f) (π (σ f)))
      ?_ ?_ ?_ ?_ hσ
    · rintro σ ⟨g, h, k, rfl⟩ f
      exact (hS_iff f (combinedPerm g h k f)).2 ⟨g, h, k, fun _ => rfl⟩
    · intro f
      exact S.refl (π f)
    · intro σ₁ σ₂ _ _ h₁ h₂ f
      exact S.trans (h₂ f) (h₁ (σ₂ f))
    · intro σ _ h f
      exact S.symm (by simpa using h (σ⁻¹ f))
  refine ⟨?_, hS_iff⟩
  intro f t
  constructor
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    exact S.symm (hcomb σ hσ t)
  · intro hft
    rcases (hS_iff f t).1 hft with ⟨g, h, k, hk⟩
    have hmem : combinedPerm g h k ∈ combinedGroup G H K X Y :=
      Subgroup.subset_closure ⟨g, h, k, rfl⟩
    have heq : (⟨combinedPerm g h k, hmem⟩ : combinedGroup G H K X Y) • f = t := by
      funext x
      exact (hk x).symm
    exact (MulAction.orbitRel (combinedGroup G H K X Y) (X → Y)).symm ⟨⟨combinedPerm g h k, hmem⟩, heq⟩

/-- Length of the cycle of a permutation `σ` containing `a`, defined via `Quotient`. -/
noncomputable def cycleLen {α : Type} (σ : Equiv.Perm α)
    (c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) : ℕ :=
  Nat.card {a : α // Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) α) a = c}

lemma perm_zpow_apply_eq_self_iff {α : Type} [Fintype α] (σ : Equiv.Perm α) (a : α) :
    let p := Function.minimalPeriod σ a
    0 < p ∧
    (∀ n : ℕ, (σ ^ n) a = a ↔ p ∣ n) ∧
    (∀ m : ℤ, (σ ^ m) a = a ↔ (p : ℤ) ∣ m) := by
  have hord : 0 < orderOf σ := orderOf_pos σ
  have hper : Function.IsPeriodicPt σ (orderOf σ) a := by
    change (σ^[orderOf σ]) a = a
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hp_pos : 0 < Function.minimalPeriod σ a :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf σ, hord, hper⟩
  have hnat : ∀ n : ℕ, (σ ^ n) a = a ↔ Function.minimalPeriod σ a ∣ n := by
    intro n
    rw [Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  refine ⟨hp_pos, hnat, ?_⟩
  intro m
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, hnat n]
    exact Int.ofNat_dvd.symm
  | negSucc n =>
    have hneg : (σ ^ Int.negSucc n) a = a ↔ (σ ^ (n + 1)) a = a := by
      rw [zpow_negSucc]
      constructor
      · intro h
        have := congrArg (⇑(σ ^ (n + 1))) h
        simpa using this.symm
      · intro h
        have := congrArg (⇑((σ ^ (n + 1))⁻¹)) h
        simpa using this.symm
    rw [hneg, hnat (n + 1), Int.negSucc_eq, ← Nat.cast_succ, dvd_neg, Int.ofNat_dvd]

lemma cycleLen_eq_minimalPeriod {α : Type} [Fintype α] (σ : Equiv.Perm α) (a : α) :
    cycleLen σ (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) α) a) =
      Function.minimalPeriod σ a := by
  classical
  let O := MulAction.orbitRel (Subgroup.zpowers σ) α
  let p := Function.minimalPeriod σ a
  obtain ⟨hp_pos, _, hzpow⟩ := perm_zpow_apply_eq_self_iff σ a
  have hmem_orb : ∀ m : ℤ, Quotient.mk O ((σ ^ m) a) = Quotient.mk O a := by
    intro m
    exact Quotient.sound ⟨⟨σ ^ m, ⟨m, rfl⟩⟩, rfl⟩
  let φ : Fin p → {x : α // Quotient.mk O x = Quotient.mk O a} :=
    fun i => ⟨(σ ^ (i : ℕ)) a, by rw [← zpow_natCast]; exact hmem_orb (i : ℤ)⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have heq : (σ ^ (i : ℕ)) a = (σ ^ (j : ℕ)) a := congrArg Subtype.val hij
      have hdiff : (σ ^ ((i : ℤ) - (j : ℤ))) a = a := by
        rw [show (i : ℤ) - (j : ℤ) = -(j : ℤ) + (i : ℤ) by ring, zpow_add, zpow_neg,
          Equiv.Perm.mul_apply, zpow_natCast, zpow_natCast, heq]
        simp
      have hdvd : (p : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := (hzpow _).1 hdiff
      have hlt : |(i : ℤ) - (j : ℤ)| < (p : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      have hzero : (i : ℤ) - (j : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
      exact Fin.ext (by omega)
    · rintro ⟨x, hx⟩
      rcases Quotient.exact hx with ⟨⟨τ, ⟨m, rfl⟩⟩, hτ⟩
      have hxm : (σ ^ m) a = x := hτ
      have hpz : (0 : ℤ) < (p : ℤ) := by omega
      have hmod_nonneg : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (by omega)
      have hmod_lt : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m hpz
      let r : ℕ := (m % (p : ℤ)).toNat
      have hr_lt : r < p := by omega
      have hr_cast : (r : ℤ) = m % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      have hdvd : (p : ℤ) ∣ (m - (r : ℤ)) := by
        rw [hr_cast]
        refine ⟨m / (p : ℤ), ?_⟩
        have := Int.mul_ediv_add_emod m (p : ℤ)
        omega
      have hfix : (σ ^ (m - (r : ℤ))) a = a := (hzpow _).2 hdvd
      refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
      change (σ ^ r) a = x
      rw [← hxm, ← zpow_natCast]
      have hstep : (σ ^ m) a = (σ ^ (r : ℤ)) ((σ ^ (m - (r : ℤ))) a) := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
      rw [hstep, hfix]
  change Nat.card {x : α // Quotient.mk O x = Quotient.mk O a} = p
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

lemma cycleLen_pos_and_le {α : Type} [Fintype α] (σ : Equiv.Perm α)
    (c : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) :
    1 ≤ cycleLen σ c ∧ cycleLen σ c ≤ Fintype.card α := by
  classical
  let O := MulAction.orbitRel (Subgroup.zpowers σ) α
  obtain ⟨a, rfl⟩ := Quotient.exists_rep c
  rw [cycleLen_eq_minimalPeriod]
  obtain ⟨hp_pos, _, _⟩ := perm_zpow_apply_eq_self_iff σ a
  refine ⟨hp_pos, ?_⟩
  rw [← cycleLen_eq_minimalPeriod]
  change Nat.card {x : α // Quotient.mk O x = Quotient.mk O a} ≤ Fintype.card α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

lemma zpow_apply_eq_of_dvd {Z : Type} (τ : Equiv.Perm Z) {z : Z} {r : ℕ}
    (hfix : (τ ^ r) z = z) {m₁ m₂ : ℤ} (hdvd : (r : ℤ) ∣ (m₁ - m₂)) :
    (τ ^ m₁) z = (τ ^ m₂) z := by
  rcases hdvd with ⟨q, hq⟩
  have hpow_z : ∀ k : ℤ, ((τ ^ r) ^ k) z = z := by
    intro k
    have hnat : ∀ n : ℕ, ((τ ^ r) ^ n) z = z := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hnat n
    | negSucc n =>
      rw [zpow_negSucc]
      have := congrArg (⇑(((τ ^ r) ^ (n + 1))⁻¹)) (hnat (n + 1))
      simpa using this.symm
  have h1 : m₁ = m₂ + (r : ℤ) * q := by omega
  rw [h1, zpow_add, zpow_mul, Equiv.Perm.mul_apply, zpow_natCast, hpow_z q]

/-- Power-group fixed-point factorization over cycles of `σ` on `X`. -/
lemma card_fixed_functions_eq_prod {X Z : Type} [Fintype X] [Fintype Z]
    (σ : Equiv.Perm X) (τ : Equiv.Perm Z) :
    Nat.card {c : X → Z // ∀ x, τ (c (σ⁻¹ x)) = c x} =
      ∏ r ∈ Finset.Icc 1 (Fintype.card X),
        (Nat.card {z : Z // (τ ^ r) z = z}) ^ permCycleCount σ r := by
  classical
  let O := MulAction.orbitRel (Subgroup.zpowers σ) X
  let : Fintype (Quotient O) := Fintype.ofFinite (Quotient O)
  let : ∀ c : Quotient O, Fintype {z : Z // (τ ^ cycleLen σ c) z = z} :=
    fun _ => Fintype.ofFinite _
  -- Helper: from `∀ x, τ (c (σ⁻¹ x)) = c x`, get `c ((σ ^ m) x) = (τ ^ m) (c x)`
  have hiter : ∀ (c : X → Z), (∀ x, τ (c (σ⁻¹ x)) = c x) →
      ∀ (m : ℤ) (x : X), c ((σ ^ m) x) = (τ ^ m) (c x) := by
    intro c hc m x
    have hstep : ∀ y, c (σ y) = τ (c y) := by
      intro y
      have := hc (σ y)
      simpa using this.symm
    have hnat : ∀ (n : ℕ) (y : X), c ((σ ^ n) y) = (τ ^ n) (c y) := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ n ih =>
        intro y
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, pow_succ', Equiv.Perm.mul_apply]
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
      exact hnat n x
    | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc]
      have hnat_inv : ∀ (k : ℕ) (y : X), c (((σ ^ k)⁻¹) y) = ((τ ^ k)⁻¹) (c y) := by
        intro k y
        have h1 := hnat k (((σ ^ k)⁻¹) y)
        have h2 : (σ ^ k) (((σ ^ k)⁻¹) y) = y := by simp
        rw [h2] at h1
        have h3 := congrArg (⇑((τ ^ k)⁻¹)) h1
        simpa using h3.symm
      exact hnat_inv (n + 1) x
  -- For each x, pick m(x) : ℤ such that (σ ^ m(x)) (Quotient.mk O x).out = x
  have hex_m : ∀ x : X, ∃ m : ℤ, (σ ^ m) (Quotient.mk O x).out = x := by
    intro x
    have hq : Quotient.mk O x = Quotient.mk O (Quotient.mk O x).out :=
      (Quotient.out_eq (Quotient.mk O x)).symm
    rcases Quotient.exact hq with ⟨⟨ρ, ⟨m, rfl⟩⟩, hρ⟩
    exact ⟨m, hρ⟩
  choose mx hmx using hex_m
  -- Equivalence between fixed functions and choices of fixed points per cycle
  let e : {c : X → Z // ∀ x, τ (c (σ⁻¹ x)) = c x} ≃
      (∀ C : Quotient O, {z : Z // (τ ^ cycleLen σ C) z = z}) := {
    toFun := fun ⟨c, hc⟩ C =>
      ⟨c C.out, by
        have hcl : cycleLen σ C = Function.minimalPeriod σ C.out := by
          conv_lhs => rw [← Quotient.out_eq C]
          exact cycleLen_eq_minimalPeriod σ C.out
        have hfix_x : (σ ^ cycleLen σ C) C.out = C.out := by
          obtain ⟨_, hnat, _⟩ := perm_zpow_apply_eq_self_iff σ C.out
          rw [hnat, hcl]
        have h1 := hiter c hc (cycleLen σ C : ℤ) C.out
        rw [zpow_natCast, zpow_natCast, hfix_x] at h1
        exact h1.symm⟩
    invFun := fun v =>
      ⟨fun x => (τ ^ mx x) (v (Quotient.mk O x)).1, by
        intro x
        let C := Quotient.mk O x
        have hC_inv : Quotient.mk O (σ⁻¹ x) = C := by
          apply Quotient.sound
          exact ⟨⟨σ⁻¹, ⟨-1, by simp⟩⟩, rfl⟩
        have hcl : cycleLen σ C = Function.minimalPeriod σ C.out := by
          conv_lhs => rw [← Quotient.out_eq C]
          exact cycleLen_eq_minimalPeriod σ C.out
        have h_eq : (σ ^ (1 + mx (σ⁻¹ x))) C.out = (σ ^ mx x) C.out := by
          rw [zpow_one_add, Equiv.Perm.mul_apply, hmx x]
          have h1 := hmx (σ⁻¹ x)
          rw [hC_inv] at h1
          have : σ ((σ ^ mx (σ⁻¹ x)) C.out) = σ (σ⁻¹ x) := congrArg σ h1
          simpa using this
        have h_diff : (σ ^ (1 + mx (σ⁻¹ x) - mx x)) C.out = C.out := by
          rw [show 1 + mx (σ⁻¹ x) - mx x = -(mx x) + (1 + mx (σ⁻¹ x)) by ring,
            zpow_add, zpow_neg, Equiv.Perm.mul_apply, h_eq]
          simp
        obtain ⟨_, _, hzpow⟩ := perm_zpow_apply_eq_self_iff σ C.out
        have hdvd : (cycleLen σ C : ℤ) ∣ (1 + mx (σ⁻¹ x) - mx x) := by
          rw [hcl]
          exact (hzpow _).1 h_diff
        have hv : (τ ^ (1 + mx (σ⁻¹ x))) (v C).1 = (τ ^ mx x) (v C).1 :=
          zpow_apply_eq_of_dvd τ (v C).2 hdvd
        change τ ((τ ^ mx (σ⁻¹ x)) (v (Quotient.mk O (σ⁻¹ x))).1) = (τ ^ mx x) (v C).1
        rw [hC_inv, ← hv, zpow_one_add, Equiv.Perm.mul_apply]⟩
    left_inv := by
      rintro ⟨c, hc⟩
      apply Subtype.ext
      funext x
      change (τ ^ mx x) (c (Quotient.mk O x).out) = c x
      rw [← hiter c hc (mx x) (Quotient.mk O x).out, hmx x]
    right_inv := by
      intro v
      funext C
      apply Subtype.ext
      change (τ ^ mx C.out) (v (Quotient.mk O C.out)).1 = (v C).1
      have hq : Quotient.mk O C.out = C := Quotient.out_eq C
      have hcl : cycleLen σ C = Function.minimalPeriod σ C.out := by
        conv_lhs => rw [← Quotient.out_eq C]
        exact cycleLen_eq_minimalPeriod σ C.out
      have h_mx : (σ ^ mx C.out) C.out = C.out := by
        have h1 := hmx C.out
        rwa [hq] at h1
      obtain ⟨_, _, hzpow⟩ := perm_zpow_apply_eq_self_iff σ C.out
      have hdvd : (cycleLen σ C : ℤ) ∣ (mx C.out - 0) := by
        rw [sub_zero, hcl]
        exact (hzpow _).1 h_mx
      have hv := zpow_apply_eq_of_dvd τ (v C).2 hdvd
      rw [zpow_zero, Equiv.Perm.coe_one, id_eq] at hv
      rw [hq, hv]
  }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hmaps : ∀ C ∈ (Finset.univ : Finset (Quotient O)),
      cycleLen σ C ∈ Finset.Icc 1 (Fintype.card X) := by
    intro C _
    rw [Finset.mem_Icc]
    exact cycleLen_pos_and_le σ C
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hcongr : ∀ C ∈ Finset.univ.filter (fun C : Quotient O => cycleLen σ C = r),
      Fintype.card {z : Z // (τ ^ cycleLen σ C) z = z} =
        Nat.card {z : Z // (τ ^ r) z = z} := by
    intro C hC
    have hr : cycleLen σ C = r := (Finset.mem_filter.1 hC).2
    rw [← Nat.card_eq_fintype_card, hr]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  congr 1
  change (Finset.univ.filter (fun C : Quotient O => cycleLen σ C = r)).card =
    Nat.card {C : Quotient O // cycleLen σ C = r}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Orbit-stabilizer identity relating joint fixed points on `Y` to `h^r`-fixed `K`-orbits. -/
lemma sum_card_joint_fixed_eq {H K Y : Type} [Group H] [Group K] [Fintype K]
    [MulAction H Y] [MulAction K Y] [Fintype Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b))
    (h : H) (r : ℕ) :
    ∑ k : K, Nat.card {y : Y // k • (h ^ r • y) = y} =
      Fintype.card K * Nat.card {c : Colors K Y // ((recolorPerm compat h) ^ r) c = c} := by
  classical
  let : Fintype (Colors K Y) := Fintype.ofFinite (Colors K Y)
  have hstep1 : ∑ k : K, Nat.card {y : Y // k • (h ^ r • y) = y} =
      ∑ y : Y, Nat.card {k : K // k • (h ^ r • y) = y} := by
    calc
      ∑ k : K, Nat.card {y : Y // k • (h ^ r • y) = y}
        = ∑ k : K, ∑ y : Y, if k • (h ^ r • y) = y then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      _ = ∑ y : Y, ∑ k : K, if k • (h ^ r • y) = y then 1 else 0 := Finset.sum_comm
      _ = ∑ y : Y, Nat.card {k : K // k • (h ^ r • y) = y} := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [hstep1]
  have hfiber := (Finset.sum_fiberwise (s := (Finset.univ : Finset Y))
    (g := fun y => Quotient.mk (MulAction.orbitRel K Y) y)
    (f := fun y => Nat.card {k : K // k • (h ^ r • y) = y})).symm
  rw [hfiber]
  have horb_sum : ∀ c : Colors K Y,
      ∑ y ∈ Finset.univ.filter (fun y : Y => Quotient.mk (MulAction.orbitRel K Y) y = c),
        Nat.card {k : K // k • (h ^ r • y) = y} =
      if ((recolorPerm compat h) ^ r) c = c then Fintype.card K else 0 := by
    intro c
    by_cases hc : ((recolorPerm compat h) ^ r) c = c
    · rw [if_pos hc]
      let y₀ : Y := c.out
      have hy₀ : Quotient.mk (MulAction.orbitRel K Y) y₀ = c := Quotient.out_eq c
      have hterm : ∀ y ∈ Finset.univ.filter
          (fun y : Y => Quotient.mk (MulAction.orbitRel K Y) y = c),
          Nat.card {k : K // k • (h ^ r • y) = y} =
            Fintype.card (MulAction.stabilizer K y₀) := by
        intro y hy
        have hyc : Quotient.mk (MulAction.orbitRel K Y) y = c := (Finset.mem_filter.1 hy).2
        have hfix_q : Quotient.mk (MulAction.orbitRel K Y) (h ^ r • y) =
            Quotient.mk (MulAction.orbitRel K Y) y := by
          rw [← recolorPerm_mk compat (h ^ r) y, ← recolorPerm_pow, hyc, hc]
        rcases Quotient.exact hfix_q.symm with ⟨k₀, hk₀⟩
        change k₀ • (h ^ r • y) = y at hk₀
        have e1 : {k : K // k • (h ^ r • y) = y} ≃ MulAction.stabilizer K y := {
          toFun := fun ⟨k, hk⟩ => ⟨k * k₀⁻¹, by
            change (k * k₀⁻¹) • y = y
            rw [mul_smul]
            have hinv : k₀⁻¹ • y = h ^ r • y := by
              conv_lhs => rw [← hk₀]
              exact inv_smul_smul k₀ (h ^ r • y)
            rw [hinv, hk]⟩
          invFun := fun ⟨u, hu⟩ => ⟨u * k₀, by
            change u • y = y at hu
            rw [mul_smul, hk₀, hu]⟩
          left_inv := fun ⟨k, _⟩ => Subtype.ext (inv_mul_cancel_right k k₀)
          right_inv := fun ⟨u, _⟩ => Subtype.ext (mul_inv_cancel_right u k₀)
        }
        have hsame_orb : Quotient.mk (MulAction.orbitRel K Y) y =
            Quotient.mk (MulAction.orbitRel K Y) y₀ := by rw [hyc, hy₀]
        rcases Quotient.exact hsame_orb with ⟨k₁, hk₁⟩
        change k₁ • y₀ = y at hk₁
        have e2 : MulAction.stabilizer K y ≃ MulAction.stabilizer K y₀ := {
          toFun := fun ⟨u, hu⟩ => ⟨k₁⁻¹ * u * k₁, by
            change u • y = y at hu
            change (k₁⁻¹ * u * k₁) • y₀ = y₀
            rw [mul_smul, mul_smul, hk₁, hu, ← hk₁, inv_smul_smul]⟩
          invFun := fun ⟨v, hv⟩ => ⟨k₁ * v * k₁⁻¹, by
            change v • y₀ = y₀ at hv
            change (k₁ * v * k₁⁻¹) • y = y
            rw [mul_smul, mul_smul, ← hk₁, inv_smul_smul, hv]⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (by group)
          right_inv := fun ⟨v, _⟩ => Subtype.ext (by group)
        }
        rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hcard_filt :
          (Finset.univ.filter (fun y : Y => Quotient.mk (MulAction.orbitRel K Y) y = c)).card =
            Fintype.card (MulAction.orbit K y₀) := by
        rw [← Fintype.card_subtype]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun y => ?_)
        rw [← hy₀, Quotient.eq]
        rfl
      rw [hcard_filt]
      exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group K y₀
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyc : Quotient.mk (MulAction.orbitRel K Y) y = c := (Finset.mem_filter.1 hy).2
      have : IsEmpty {k : K // k • (h ^ r • y) = y} := by
        refine ⟨fun ⟨k, hk⟩ => hc ?_⟩
        rw [← hyc, recolorPerm_pow, recolorPerm_mk]
        symm
        exact Quotient.sound ⟨k, hk⟩
      exact Nat.card_eq_fintype_card.trans Fintype.card_eq_zero
  rw [Finset.sum_congr rfl (fun c _ => horb_sum c), Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Harary-Palmer divisor-sum identity for `|Fix_Z(τ^r)|` in terms of `permCycleCount τ s`. -/
lemma card_fixed_pow_eq_sum_divisors {Z : Type} [Fintype Z]
    (τ : Equiv.Perm Z) {r : ℕ} (hr : 1 ≤ r) :
    Nat.card {z : Z // (τ ^ r) z = z} =
      ∑ s ∈ r.divisors, s * permCycleCount τ s := by
  classical
  let O := MulAction.orbitRel (Subgroup.zpowers τ) Z
  let : Fintype (Quotient O) := Fintype.ofFinite (Quotient O)
  have h1 : Nat.card {z : Z // (τ ^ r) z = z} =
      ∑ z : Z, if cycleLen τ (Quotient.mk O z) ∈ r.divisors then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨_, hnat, _⟩ := perm_zpow_apply_eq_self_iff τ z
    have hiff : (τ ^ r) z = z ↔ cycleLen τ (Quotient.mk O z) ∈ r.divisors := by
      rw [hnat, ← cycleLen_eq_minimalPeriod, Nat.mem_divisors]
      exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
    simp [hiff]
  rw [h1]
  have hfiber := (Finset.sum_fiberwise (s := (Finset.univ : Finset Z))
    (g := fun z => Quotient.mk O z)
    (f := fun z => if cycleLen τ (Quotient.mk O z) ∈ r.divisors then 1 else 0)).symm
  rw [hfiber]
  have hinner : ∀ C : Quotient O,
      ∑ z ∈ Finset.univ.filter (fun z : Z => Quotient.mk O z = C),
        (if cycleLen τ (Quotient.mk O z) ∈ r.divisors then 1 else 0) =
      if cycleLen τ C ∈ r.divisors then cycleLen τ C else 0 := by
    intro C
    have hcongr : ∀ z ∈ Finset.univ.filter (fun z : Z => Quotient.mk O z = C),
        (if cycleLen τ (Quotient.mk O z) ∈ r.divisors then 1 else 0) =
          if cycleLen τ C ∈ r.divisors then 1 else 0 := by
      intro z hz
      rw [(Finset.mem_filter.1 hz).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    split_ifs
    · rw [mul_one]
      change (Finset.univ.filter (fun z : Z => Quotient.mk O z = C)).card =
        Nat.card {x : Z // Quotient.mk O x = C}
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    · simp
  rw [Finset.sum_congr rfl (fun C _ => hinner C), ← Finset.sum_filter]
  have hmaps : ∀ C ∈ Finset.univ.filter (fun C : Quotient O => cycleLen τ C ∈ r.divisors),
      cycleLen τ C ∈ r.divisors := by
    intro C hC
    exact (Finset.mem_filter.1 hC).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hfilt : (Finset.univ.filter (fun C : Quotient O => cycleLen τ C ∈ r.divisors)).filter
      (fun C : Quotient O => cycleLen τ C = s) =
      Finset.univ.filter (fun C : Quotient O => cycleLen τ C = s) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rwa [h], h⟩⟩
  rw [hfilt]
  have hcongr : ∀ C ∈ Finset.univ.filter (fun C : Quotient O => cycleLen τ C = s),
      cycleLen τ C = s := fun _ hC => (Finset.mem_filter.1 hC).2
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  change (Finset.univ.filter (fun C : Quotient O => cycleLen τ C = s)).card =
    Nat.card {C : Quotient O // cycleLen τ C = s}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end OMA.P_mo_309838_c3

open OMA.S_mo_309838_c3 OMA.P_mo_309838_c3

theorem OMA.solution : type_of% @OMA.S_mo_309838_c3.main := by
  classical
  intro G H K X Y _ _ _ _ _ _ _ _ _ _ _ compat
  let := ghAction (G := G) (X := X) compat
  let : Fintype (Colors K Y) := Fintype.ofFinite (Colors K Y)
  obtain ⟨horb_eq, hS_iff⟩ := combinedGroup_orbitRel_iff (G := G) (X := X) compat
  -- Conjunct 1
  have h1 : ∀ f t : X → Y,
      MulAction.orbitRel (combinedGroup G H K X Y) (X → Y) f t ↔
        ∃ (g : G) (h : H) (k : X → K), ∀ x, t x = k x • (h • f (g⁻¹ • x)) :=
    fun f t => (horb_eq f t).trans (hS_iff f t)
  -- Helper identity in ℚ for the substitution value
  have hK_ne : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG_ne : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH_ne : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsub : ∀ (h : H) (r : ℕ),
      ((Fintype.card K : ℚ)⁻¹) *
        ∑ k : K, (Nat.card {y : Y // k • (h ^ r • y) = y} : ℚ) =
      (Nat.card {c : Colors K Y // ((recolorPerm compat h) ^ r) c = c} : ℚ) := by
    intro h r
    have hnat := sum_card_joint_fixed_eq compat h r
    have hq : (∑ k : K, (Nat.card {y : Y // k • (h ^ r • y) = y} : ℚ)) =
        (Fintype.card K : ℚ) *
          (Nat.card {c : Colors K Y // ((recolorPerm compat h) ^ r) c = c} : ℚ) := by
      exact_mod_cast hnat
    rw [hq, inv_mul_cancel_left₀ hK_ne]
  -- Conjunct 3
  have h3 : ∀ (h : H) (r : ℕ), 1 ≤ r →
      ((Fintype.card K : ℚ)⁻¹) *
        ∑ k : K, (Nat.card {y : Y // k • (h ^ r • y) = y} : ℚ) =
      ∑ s ∈ r.divisors, (s * permCycleCount (recolorPerm compat h) s : ℚ) := by
    intro h r hr
    rw [hsub h r]
    have hdiv := card_fixed_pow_eq_sum_divisors (recolorPerm compat h) hr
    exact_mod_cast hdiv
  -- Conjunct 2: reduce Quotient (orbitRel combinedGroup) to Quotient (orbitRel (G × H))
  let π : (X → Y) → (X → Colors K Y) := fun f x => Quotient.mk _ (f x)
  let R := MulAction.orbitRel (combinedGroup G H K X Y) (X → Y)
  let S := MulAction.orbitRel (G × H) (X → Colors K Y)
  let m : Quotient R → Quotient S := Quotient.map π (fun f t hft => (horb_eq f t).1 hft)
  have hmbij : Function.Bijective m := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ f =>
        induction b using Quotient.inductionOn with
        | _ t =>
          intro e
          exact Quotient.sound ((horb_eq f t).2 (Quotient.exact e))
    · intro a
      induction a using Quotient.inductionOn with
      | _ c =>
        refine ⟨Quotient.mk R (fun x => (c x).out), ?_⟩
        change Quotient.mk S (π _) = Quotient.mk S c
        exact congrArg (Quotient.mk S) (funext fun x => Quotient.out_eq (c x))
  have hcard_eq : Nat.card (Quotient R) = Nat.card (Quotient S) :=
    Nat.card_congr (Equiv.ofBijective m hmbij)
  let : Fintype (Quotient S) := Fintype.ofFinite (Quotient S)
  let : ∀ p : G × H, Fintype (MulAction.fixedBy (X → Colors K Y) p) :=
    fun _ => Fintype.ofFinite _
  have hburnside :
      Nat.card (Quotient R) * (Fintype.card G * Fintype.card H) =
        ∑ h : H, ∑ g : G,
          ∏ r ∈ Finset.Icc 1 (Fintype.card X),
            (Nat.card {c : Colors K Y // ((recolorPerm compat h) ^ r) c = c}) ^
              permCycleCount (MulAction.toPerm (β := X) g) r := by
    rw [hcard_eq, ← Fintype.card_prod, Nat.card_eq_fintype_card,
      ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    rw [← Nat.card_eq_fintype_card]
    have efix : MulAction.fixedBy (X → Colors K Y) (g, h) ≃
        {c : X → Colors K Y //
          ∀ x, recolorPerm compat h (c ((MulAction.toPerm (β := X) g)⁻¹ x)) = c x} :=
      Equiv.subtypeEquivRight fun c => funext_iff
    rw [Nat.card_congr efix]
    exact card_fixed_functions_eq_prod (MulAction.toPerm (β := X) g) (recolorPerm compat h)
  have h2 :
      (Nat.card (Quotient R) : ℚ) =
        ((Fintype.card H : ℚ)⁻¹) * ∑ h : H,
          MvPolynomial.eval
            (fun r => ((Fintype.card K : ℚ)⁻¹) *
              ∑ k : K, (Nat.card {y : Y // k • (h ^ r • y) = y} : ℚ))
            (cycleIndex G X) := by
    have hq :
        (Nat.card (Quotient R) : ℚ) * ((Fintype.card G : ℚ) * (Fintype.card H : ℚ)) =
          ∑ h : H, ∑ g : G,
            ∏ r ∈ Finset.Icc 1 (Fintype.card X),
              (Nat.card {c : Colors K Y // ((recolorPerm compat h) ^ r) c = c} : ℚ) ^
                permCycleCount (MulAction.toPerm (β := X) g) r := by
      exact_mod_cast hburnside
    have heval : ∀ h : H,
        MvPolynomial.eval
          (fun r => ((Fintype.card K : ℚ)⁻¹) *
            ∑ k : K, (Nat.card {y : Y // k • (h ^ r • y) = y} : ℚ))
          (cycleIndex G X) =
        ((Fintype.card G : ℚ)⁻¹) * ∑ g : G,
          ∏ r ∈ Finset.Icc 1 (Fintype.card X),
            (Nat.card {c : Colors K Y // ((recolorPerm compat h) ^ r) c = c} : ℚ) ^
              permCycleCount (MulAction.toPerm (β := X) g) r := by
      intro h
      unfold cycleIndex
      rw [MvPolynomial.smul_eq_C_mul]
      simp only [map_mul, MvPolynomial.eval_C, map_sum, map_prod, map_pow, MvPolynomial.eval_X,
        hsub]
    simp_rw [heval, ← Finset.mul_sum]
    have hmul :
        (Nat.card (Quotient R) : ℚ) =
          ((Fintype.card H : ℚ)⁻¹) * (((Fintype.card G : ℚ)⁻¹) *
            ((Nat.card (Quotient R) : ℚ) * ((Fintype.card G : ℚ) * (Fintype.card H : ℚ)))) := by
      field_simp
    rw [hmul, hq]
  exact ⟨h1, h2, h3⟩
