import OMAStatements.S_mo_473827_c3

/-!
Complete proof of `OMA.S_mo_473827_c3.main`, settling all parts of MathOverflow 473827
(`https://mathoverflow.net/questions/473827`):

1. Hopf algebra classification over any field `k` of characteristic zero:
   `B_n(d)` admits a Hopf algebra structure iff `n ≤ 1 ∨ (n = 2 ∧ d ≠ 0)`.
   - Sufficiency uses the trivial algebra for `n ≤ 1` and the three orthogonal idempotents
     `p0 = d⁻¹ e0`, `p1 = (1 + s0)/2 - d⁻¹ e0`, `p2 = (1 - s0)/2` giving `B_2(d) ≃ k^3`
     with its `ZMod 3`-dual Hopf structure for `n = 2, d ≠ 0`.
   - Necessity for `(n = 2 ∧ d = 0)` and `(3 ≤ n ∧ d ≠ 1)` uses the odd dimension
     `(2n - 1)!!` of `B_n(d)`, the fact that `B_n(d)` has exactly two `k`-algebra characters
     (trivial and sign on permutations, zero on non-permutations), and the Galois trace
     identity on the winding involution `R_χ`.
   - Necessity for `3 ≤ n ∧ d = 1` constructs a nonzero left integral via the finite-dimensional
     Hopf module projection, twists it by the winding automorphism of the all-ones character
     to obtain a nonzero element fixed on the left by both `e0` and `e1`, and derives a
     contradiction from disjoint diagram supports.

2. Universal bialgebra existence whenever `n!` is invertible in a commutative ring `R`:
   the alternating central idempotent `p_- = (n!)⁻¹ ∑ σ, sgn(σ) diag(σ)` satisfies
   `p_- * a = a * p_- = signChar(a) • p_-` and yields an explicit counital coassociative
   comultiplication on `B_n(d)`.

3. Right `B_n(1)`-comodule algebra structure on every `B_n(t)` via diagonal comultiplication
   `d ↦ d ⊗ d` and `ε(d) = 1` on Brauer diagrams, building on the `B_n(1)`-comodule algebra
   idea from `mo-473827-c2`.
-/

open OMA.S_mo_473827_c3
open scoped TensorProduct

namespace OMA.P_mo_473827_c3


open OMA.S_mo_473827_c3
open scoped TensorProduct

section ContractionProofs

variable {V : Type*}

lemma stepRel_symm {α β : V → V} (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    {x y : V} (h : stepRel α β x y) : stepRel α β y x := by
  rcases h with rfl | rfl
  · left; exact (hα x).symm
  · right; exact (hβ x).symm

lemma zpow_conj_invol {α β : V → V} (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x) :
    let g : Equiv.Perm V := involPerm β hβ * involPerm α hα
    ∀ (k : ℤ) (x : V), β ((g ^ k) x) = (g ^ (-k)) (β x) := by
  intro g k
  have h1 : ∀ x, β (g x) = g⁻¹ (β x) := by
    intro x; change β (β (α x)) = α (β (β x)); rw [hβ, hβ]
  have h1' : ∀ x, β (g⁻¹ x) = g (β x) := fun _ => rfl
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, h1, ← Equiv.Perm.mul_apply,
      ← zpow_sub_one, neg_add, sub_eq_add_neg]
  | pred n ih =>
    intro x
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih, h1', ← Equiv.Perm.mul_apply,
      ← zpow_add_one, neg_sub, sub_eq_add_neg, add_comm]

lemma alpha_zpow_ext {α β : V → V} (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    {x : V} (hx : β x = x) (k : ℤ) :
    let g : Equiv.Perm V := involPerm β hβ * involPerm α hα
    α ((g ^ k) x) = (g ^ (-(k + 1))) x := by
  intro g
  have hstep : ∀ y, α y = β (g y) := by
    intro y; change α y = β (β (α y)); rw [hβ]
  rw [hstep, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm 1 k,
    zpow_conj_invol hα hβ (k + 1) x, hx]

variable [Fintype V] [DecidableEq V]

lemma mem_periodicPts_perm (g : Equiv.Perm V) (x : V) : x ∈ Function.periodicPts g := by
  refine ⟨orderOf g, orderOf_pos g, ?_⟩
  change (g ^ orderOf g) x = x
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]

lemma perm_pow_minimalPeriod (g : Equiv.Perm V) (x : V) :
    (g ^ Function.minimalPeriod g x) x = x := by
  have h : (g : V → V)^[Function.minimalPeriod g x] x = x :=
    Function.iterate_minimalPeriod (f := g) (x := x)
  rwa [← Equiv.Perm.coe_pow] at h

lemma minimalPeriod_pos_perm (g : Equiv.Perm V) (x : V) :
    0 < Function.minimalPeriod g x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm g x)

lemma minimalPeriod_even_of_ext {α β : V → V}
    (hα : ∀ x, α (α x) = x) (hα_ne : ∀ x, α x ≠ x) (hβ : ∀ x, β (β x) = x)
    {x : V} (hx : β x = x) :
    let g : Equiv.Perm V := involPerm β hβ * involPerm α hα
    Even (Function.minimalPeriod g x) := by
  intro g
  set p := Function.minimalPeriod g x
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rcases hodd with ⟨r, hr⟩
  have hfix : α ((g ^ r) x) = (g ^ r) x := by
    have h1 := alpha_zpow_ext hα hβ hx (r : ℤ)
    simp only [zpow_natCast] at h1
    rw [h1]
    have hpz : (g ^ (p : ℤ)) x = x := by
      rw [zpow_natCast]; exact perm_pow_minimalPeriod g x
    have heq : (-((r : ℤ) + 1) : ℤ) + (p : ℤ) = (r : ℤ) := by omega
    calc (g ^ (-((r : ℤ) + 1))) x
        = (g ^ (-((r : ℤ) + 1))) ((g ^ (p : ℤ)) x) := by rw [hpz]
      _ = (g ^ (-((r : ℤ) + 1) + (p : ℤ))) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
      _ = (g ^ (r : ℤ)) x := by rw [heq]
      _ = (g ^ r) x := by rw [zpow_natCast]
  exact hα_ne _ hfix

lemma contractFun_mem_ext {α β : V → V}
    (hα : ∀ x, α (α x) = x) (hα_ne : ∀ x, α x ≠ x) (hβ : ∀ x, β (β x) = x)
    {x : V} (hx : β x = x) :
    β (contractFun α β hα hβ x) = contractFun α β hα hβ x := by
  dsimp only [contractFun]
  set g : Equiv.Perm V := involPerm β hβ * involPerm α hα
  set p := Function.minimalPeriod g x
  have heven : Even p := minimalPeriod_even_of_ext hα hα_ne hβ hx
  rcases heven with ⟨r, hr⟩
  have hr2 : p / 2 = r := by omega
  rw [hr2]
  have h1 := zpow_conj_invol hα hβ (r : ℤ) x
  simp only [zpow_natCast, hx] at h1
  rw [h1]
  have hpz : (g ^ (p : ℤ)) x = x := by
    rw [zpow_natCast]; exact perm_pow_minimalPeriod g x
  have heq : (-(r : ℤ)) + (p : ℤ) = (r : ℤ) := by omega
  calc (g ^ (-(r : ℤ))) x
      = (g ^ (-(r : ℤ))) ((g ^ (p : ℤ)) x) := by rw [hpz]
    _ = (g ^ (-(r : ℤ) + (p : ℤ))) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
    _ = (g ^ (r : ℤ)) x := by rw [heq]
    _ = (g ^ r) x := by rw [zpow_natCast]

lemma contractFun_invol {α β : V → V}
    (hα : ∀ x, α (α x) = x) (hα_ne : ∀ x, α x ≠ x) (hβ : ∀ x, β (β x) = x)
    {x : V} (hx : β x = x) :
    contractFun α β hα hβ (contractFun α β hα hβ x) = x := by
  dsimp only [contractFun]
  set g : Equiv.Perm V := involPerm β hβ * involPerm α hα
  set p := Function.minimalPeriod g x
  have hmp : Function.minimalPeriod g ((g ^ (p / 2)) x) = p := by
    have hiff : ∀ t : ℕ, Function.IsPeriodicPt g t ((g ^ (p / 2)) x) ↔
        Function.IsPeriodicPt g t x := fun t => by
      change (g : _ → _)^[t] ((g ^ (p / 2)) x) = (g ^ (p / 2)) x ↔ (g : _ → _)^[t] x = x
      rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
        Equiv.Perm.mul_apply, (g ^ (p / 2)).injective.eq_iff]
    apply Nat.dvd_antisymm
    · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
        ((hiff p).mpr (Function.isPeriodicPt_minimalPeriod g x))
    · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
        ((hiff _).mp (Function.isPeriodicPt_minimalPeriod g ((g ^ (p / 2)) x)))
  rw [hmp, ← Equiv.Perm.mul_apply, ← pow_add]
  have heven : Even p := minimalPeriod_even_of_ext hα hα_ne hβ hx
  rcases heven with ⟨r, hr⟩
  have hsum : p / 2 + p / 2 = p := by omega
  rw [hsum]
  exact perm_pow_minimalPeriod g x

lemma contractFun_ne {α β : V → V}
    (hα : ∀ x, α (α x) = x) (hα_ne : ∀ x, α x ≠ x) (hβ : ∀ x, β (β x) = x)
    {x : V} (hx : β x = x) :
    contractFun α β hα hβ x ≠ x := by
  dsimp only [contractFun]
  set g : Equiv.Perm V := involPerm β hβ * involPerm α hα
  set p := Function.minimalPeriod g x
  have hpos : 0 < p := minimalPeriod_pos_perm g x
  have heven : Even p := minimalPeriod_even_of_ext hα hα_ne hβ hx
  rcases heven with ⟨r, hr⟩
  have hrpos : 0 < p / 2 := by omega
  intro h
  have hiter : (g : V → V)^[p / 2] x = x := by rwa [← Equiv.Perm.coe_pow]
  have hdvd : p ∣ p / 2 := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hiter
  exact absurd (Nat.le_of_dvd hrpos hdvd) (by omega)

lemma equivRel_zpow_g {α β : V → V}
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x) (x : V) (k : ℤ) :
    let g : Equiv.Perm V := involPerm β hβ * involPerm α hα
    equivRel α β x ((g ^ k) x) := by
  intro g
  induction k using Int.induction_on with
  | zero => simp [equivRel, Relation.EqvGen.refl]
  | succ n ih =>
    have hstep : (g ^ ((n : ℤ) + 1)) x = β (α ((g ^ (n : ℤ)) x)) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    rw [hstep]
    refine Relation.EqvGen.trans _ _ _ ih ?_
    refine Relation.EqvGen.trans _ (α ((g ^ (n : ℤ)) x)) _
      (Relation.EqvGen.rel _ _ (Or.inl rfl))
      (Relation.EqvGen.rel _ _ (Or.inr rfl))
  | pred n ih =>
    have hstep : (g ^ (-(n : ℤ) - 1)) x = α (β ((g ^ (-(n : ℤ))) x)) := by
      rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]; rfl
    rw [hstep]
    refine Relation.EqvGen.trans _ _ _ ih ?_
    refine Relation.EqvGen.trans _ (β ((g ^ (-(n : ℤ))) x)) _
      (Relation.EqvGen.rel _ _ (Or.inr rfl))
      (Relation.EqvGen.rel _ _ (Or.inl rfl))

lemma equivRel_of_ext_iff {α β : V → V}
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    {x : V} (hx : β x = x) (y : V) :
    let g : Equiv.Perm V := involPerm β hβ * involPerm α hα
    equivRel α β x y ↔ ∃ k : ℤ, (g ^ k) x = y := by
  intro g
  constructor
  · intro h
    have hinv : ∀ a b, equivRel α β a b →
        ((∃ k : ℤ, (g ^ k) x = a) ↔ (∃ k : ℤ, (g ^ k) x = b)) := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        have hdir : ∀ u v, stepRel α β u v →
            (∃ k : ℤ, (g ^ k) x = u) → (∃ k : ℤ, (g ^ k) x = v) := by
          rintro u v (rfl | rfl) ⟨k, rfl⟩
          · exact ⟨-(k + 1), (alpha_zpow_ext hα hβ hx k).symm⟩
          · exact ⟨-k, by rw [zpow_conj_invol hα hβ k x, hx]⟩
        exact ⟨hdir u v huv, hdir v u (stepRel_symm hα hβ huv)⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hinv x y h).mp ⟨0, by simp⟩
  · rintro ⟨k, rfl⟩
    exact equivRel_zpow_g hα hβ x k

lemma contractFun_iff_equivRel {α β : V → V}
    (hα : ∀ x, α (α x) = x) (hα_ne : ∀ x, α x ≠ x) (hβ : ∀ x, β (β x) = x)
    {x y : V} (hx : β x = x) (hy : β y = y) :
    y = contractFun α β hα hβ x ↔ y ≠ x ∧ equivRel α β x y := by
  set g : Equiv.Perm V := involPerm β hβ * involPerm α hα
  set p := Function.minimalPeriod g x
  have hpos : 0 < p := minimalPeriod_pos_perm g x
  constructor
  · rintro rfl
    refine ⟨contractFun_ne hα hα_ne hβ hx, ?_⟩
    exact (equivRel_of_ext_iff hα hβ hx _).mpr
      ⟨((p / 2 : ℕ) : ℤ), by dsimp only [contractFun, g, p]; rw [zpow_natCast]⟩
  · rintro ⟨hne, heqv⟩
    rcases (equivRel_of_ext_iff hα hβ hx y).mp heqv with ⟨k, rfl⟩
    have hpz : (g ^ (p : ℤ)) x = x := by
      rw [zpow_natCast]; exact perm_pow_minimalPeriod g x
    have hpnz : (g ^ (-(p : ℤ))) x = x := by
      calc (g ^ (-(p : ℤ))) x = (g ^ (-(p : ℤ))) ((g ^ (p : ℤ)) x) := by rw [hpz]
        _ = (g ^ (-(p : ℤ) + (p : ℤ))) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = x := by simp
    have hp_mul : ∀ q : ℤ, (g ^ ((p : ℤ) * q)) x = x := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hpz, ih]
      | pred n ih =>
        rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply]
        have : (g ^ (p : ℤ))⁻¹ x = x := by simpa [zpow_neg] using hpnz
        rw [this, ih]
    set r : ℕ := (k % (p : ℤ)).toNat
    have hr_nonneg : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by omega)
    have hr_lt : r < p := by
      have h1 : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    have hr_cast : (r : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hkr : (g ^ k) x = (g ^ r) x := by
      have hd : k = k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)) := by
        linarith [Int.emod_add_mul_ediv k (p : ℤ)]
      calc (g ^ k) x = (g ^ (k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)))) x := by rw [← hd]
        _ = (g ^ (k % (p : ℤ))) ((g ^ ((p : ℤ) * (k / (p : ℤ)))) x) := by
          rw [zpow_add, Equiv.Perm.mul_apply]
        _ = (g ^ (r : ℤ)) x := by rw [hp_mul, ← hr_cast]
        _ = (g ^ r) x := by rw [zpow_natCast]
    rw [hkr] at hy hne ⊢
    have h2r : (g ^ (2 * r)) x = x := by
      have hconj := zpow_conj_invol hα hβ (r : ℤ) x
      simp only [zpow_natCast, hx] at hconj
      calc (g ^ (2 * r)) x = (g ^ (r + r)) x := by ring_nf
        _ = (g ^ r) ((g ^ r) x) := by rw [pow_add, Equiv.Perm.mul_apply]
        _ = (g ^ r) (β ((g ^ r) x)) := by rw [hy]
        _ = (g ^ (r : ℤ)) ((g ^ (-(r : ℤ))) x) := by rw [hconj, zpow_natCast]
        _ = (g ^ ((r : ℤ) + (-(r : ℤ)))) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = x := by simp
    have hdvd : p ∣ 2 * r := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (by
      change (g : V → V)^[2 * r] x = x; rwa [← Equiv.Perm.coe_pow])
    have hr_ne : r ≠ 0 := by
      intro hr0; rw [hr0] at hne; exact hne (by simp)
    have hr_eq : r = p / 2 := by
      rcases hdvd with ⟨q, hq⟩
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
      have hq1 : q = 1 := by nlinarith
      subst hq1; omega
    rw [hr_eq]
    rfl

lemma loopCount_congr_fun {α β β' : V → V} (h : β = β') :
    loopCount α β = loopCount α β' := by
  subst h; rfl

lemma equivRel_transport {W : Type*}
    (e : V ≃ W) {α β : V → V} {α' β' : W → W}
    (hαe : ∀ x, α' (e x) = e (α x)) (hβe : ∀ x, β' (e x) = e (β x))
    (x y : V) :
    equivRel α β x y ↔ equivRel α' β' (e x) (e y) := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (hαe u).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (hβe u).symm)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    have hinv : ∀ u v : W, equivRel α' β' u v → equivRel α β (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | rel s t hst =>
        rcases hst with rfl | rfl
        · have hs : e.symm (α' s) = α (e.symm s) := by
            apply e.injective; rw [e.apply_symm_apply, ← hαe, e.apply_symm_apply]
          exact Relation.EqvGen.rel _ _ (Or.inl hs)
        · have hs : e.symm (β' s) = β (e.symm s) := by
            apply e.injective; rw [e.apply_symm_apply, ← hβe, e.apply_symm_apply]
          exact Relation.EqvGen.rel _ _ (Or.inr hs)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    simpa using hinv (e x) (e y) h

lemma contractFun_transport {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) {α β : V → V} {α' β' : W → W}
    (hα : ∀ x, α (α x) = x) (hα_ne : ∀ x, α x ≠ x) (hβ : ∀ x, β (β x) = x)
    (hα' : ∀ x, α' (α' x) = x) (hα'_ne : ∀ x, α' x ≠ x) (hβ' : ∀ x, β' (β' x) = x)
    (hαe : ∀ x, α' (e x) = e (α x)) (hβe : ∀ x, β' (e x) = e (β x))
    {x : V} (hx : β x = x) :
    e (contractFun α β hα hβ x) = contractFun α' β' hα' hβ' (e x) := by
  have hx' : β' (e x) = e x := by rw [hβe, hx]
  have hy : β (contractFun α β hα hβ x) = contractFun α β hα hβ x :=
    contractFun_mem_ext hα hα_ne hβ hx
  have hy' : β' (e (contractFun α β hα hβ x)) = e (contractFun α β hα hβ x) := by
    rw [hβe, hy]
  refine (contractFun_iff_equivRel hα' hα'_ne hβ' hx' hy').mpr ⟨?_, ?_⟩
  · intro h; exact contractFun_ne hα hα_ne hβ hx (e.injective h)
  · exact (equivRel_transport e hαe hβe x _).mp
      ((contractFun_iff_equivRel hα hα_ne hβ hx hy).mp rfl).2

lemma loopCount_transport {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) {α β : V → V} {α' β' : W → W}
    (hαe : ∀ x, α' (e x) = e (α x)) (hβe : ∀ x, β' (e x) = e (β x)) :
    loopCount α β = loopCount α' β' := by
  unfold loopCount
  apply Nat.card_congr
  refine Equiv.ofBijective (fun c => ⟨Quotient.liftOn c.1
      (fun z => Quotient.mk (orbitSetoid α' β') (e z))
      (fun _ _ h => Quotient.sound ((equivRel_transport e hαe hβe _ _).mp h)), by
        rcases Quotient.exists_rep c.1 with ⟨a, ha⟩
        rw [← ha]; intro z hz hfz
        have hae : equivRel α β a (e.symm z) :=
          (equivRel_transport e hαe hβe a (e.symm z)).mpr (by rw [e.apply_symm_apply]; exact Quotient.exact hz.symm)
        have hfb : β (e.symm z) = e.symm z := by
          apply e.injective; rw [← hβe, e.apply_symm_apply, hfz]
        exact c.2 (e.symm z) (by rw [← ha]; exact Quotient.sound (Relation.EqvGen.symm _ _ hae)) hfb⟩)
    ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
    have hv := congrArg Subtype.val h
    apply Subtype.ext
    rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨b, rfl⟩
    exact Quotient.sound ((equivRel_transport e hαe hβe a b).mpr (Quotient.exact hv))
  · rintro ⟨q, hq⟩
    rcases Quotient.exists_rep q with ⟨w, rfl⟩
    refine ⟨⟨Quotient.mk (orbitSetoid α β) (e.symm w), fun z hz hfz => ?_⟩, ?_⟩
    · have heq : equivRel α' β' w (e z) := by
        simpa using (equivRel_transport e hαe hβe (e.symm w) z).mp
          (Relation.EqvGen.symm _ _ (Quotient.exact hz))
      exact hq (e z) (Quotient.sound (Relation.EqvGen.symm _ _ heq))
        (by rw [hβe, hfz])
    · apply Subtype.ext; simp

lemma two_step_contraction {α β₁ β₂ : V → V}
    (hα : ∀ x, α (α x) = x) (hα_ne : ∀ x, α x ≠ x)
    (hβ₁ : ∀ x, β₁ (β₁ x) = x) (hβ₂ : ∀ x, β₂ (β₂ x) = x)
    (hdisj : ∀ x, β₁ x ≠ x → β₂ x = x) :
    let β := fun x => β₁ (β₂ x)
    have hβ : ∀ x, β (β x) = x := by
      intro x
      change β₁ (β₂ (β₁ (β₂ x))) = x
      by_cases h1 : β₁ x = x
      · by_cases h2 : β₂ x = x
        · rw [h2, h1, h2, h1]
        · have h12 : β₁ (β₂ x) = β₂ x := by
            by_contra hne; exact h2 ((hβ₂ x).symm.trans (hdisj (β₂ x) hne)).symm
          rw [h12, hβ₂, h1]
      · have h2 : β₂ x = x := hdisj x h1
        have h21 : β₂ (β₁ x) = β₁ x := hdisj (β₁ x) (by intro h; exact h1 ((hβ₁ x).symm.trans h).symm)
        rw [h2, h21, hβ₁]
    let V₁ := { x : V // β₁ x = x }
    let α₁ : V₁ → V₁ := fun x => ⟨contractFun α β₁ hα hβ₁ x.1, contractFun_mem_ext hα hα_ne hβ₁ x.2⟩
    have hα₁ : ∀ x, α₁ (α₁ x) = x := fun x => Subtype.ext (contractFun_invol hα hα_ne hβ₁ x.2)
    have hα₁_ne : ∀ x, α₁ x ≠ x := fun x h => contractFun_ne hα hα_ne hβ₁ x.2 (congrArg Subtype.val h)
    let β₂' : V₁ → V₁ := fun x => ⟨β₂ x.1, by
      by_cases h2 : β₂ x.1 = x.1
      · rw [h2]; exact x.2
      · by_contra hne; exact h2 ((hβ₂ x.1).symm.trans (hdisj (β₂ x.1) hne)).symm⟩
    have hβ₂' : ∀ x, β₂' (β₂' x) = x := fun x => Subtype.ext (hβ₂ x.1)
    (∀ (x : V₁), β₂' x = x →
      (contractFun α₁ β₂' hα₁ hβ₂' x).1 = contractFun α β hα hβ x.1) ∧
    loopCount α β = loopCount α β₁ + loopCount α₁ β₂' := by
  intro β hβ V₁ α₁ hα₁ hα₁_ne β₂' hβ₂'
  have hβ_comm : ∀ x, β₁ (β₂ x) = β₂ (β₁ x) := by
    intro x
    by_cases h1 : β₁ x = x
    · by_cases h2 : β₂ x = x
      · rw [h2, h1, h2]
      · have h12 : β₁ (β₂ x) = β₂ x := by
          by_contra hne; exact h2 ((hβ₂ x).symm.trans (hdisj (β₂ x) hne)).symm
        rw [h1, h12]
    · have h2 : β₂ x = x := hdisj x h1
      have h21 : β₂ (β₁ x) = β₁ x := hdisj (β₁ x) (by intro h; exact h1 ((hβ₁ x).symm.trans h).symm)
      rw [h2, h21]
  have hβ_fix : ∀ x, β x = x ↔ β₁ x = x ∧ β₂ x = x := by
    intro x; constructor
    · intro h
      change β₁ (β₂ x) = x at h
      by_cases h1 : β₁ x = x
      · refine ⟨h1, ?_⟩
        by_contra h2
        have h12 : β₁ (β₂ x) = β₂ x := by
          by_contra hne; exact h2 ((hβ₂ x).symm.trans (hdisj (β₂ x) hne)).symm
        exact h2 (by rw [h12] at h; exact h)
      · exfalso
        have h2 : β₂ x = x := hdisj x h1
        exact h1 (by rw [h2] at h; exact h)
    · rintro ⟨h1, h2⟩; change β₁ (β₂ x) = x; rw [h2, h1]
  have hlift1 : ∀ a b, equivRel α β₁ a b → equivRel α β a b := by
    intro a b hab
    induction hab with
    | rel s t hst =>
      rcases hst with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · by_cases hs : β₁ s = s
        · rw [hs]; exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inr (by simp [β, hdisj s hs]))
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hrel_sub : ∀ x y : V₁, equivRel α₁ β₂' x y ↔ equivRel α β x.1 y.1 := by
    intro x y
    constructor
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact hlift1 _ _ ((contractFun_iff_equivRel hα hα_ne hβ₁ u.2
            (contractFun_mem_ext hα hα_ne hβ₁ u.2)).mp rfl).2
        · exact Relation.EqvGen.rel _ _ (Or.inr (by simp [β, β₂', hβ_comm, u.2]))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      have hcompat : ∀ a b : V, equivRel α β a b →
          (∀ u v : V₁, equivRel α β₁ a u.1 → equivRel α β₁ b v.1 → equivRel α₁ β₂' u v) ∧
          ((∃ u : V₁, equivRel α β₁ a u.1) ↔ (∃ v : V₁, equivRel α β₁ b v.1)) := by
        intro a b hab
        induction hab with
        | rel s t hst =>
          have hstep : ∀ s t, stepRel α β s t →
              (∀ u v : V₁, equivRel α β₁ s u.1 → equivRel α β₁ t v.1 → equivRel α₁ β₂' u v) ∧
              ((∃ u : V₁, equivRel α β₁ s u.1) → (∃ v : V₁, equivRel α β₁ t v.1)) := by
            rintro s t (rfl | rfl)
            · have hst1 : equivRel α β₁ s (α s) := Relation.EqvGen.rel _ _ (Or.inl rfl)
              refine ⟨fun u v hsu htv => ?_, fun ⟨u, hsu⟩ => ⟨u, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hst1) hsu⟩⟩
              have huv1 : equivRel α β₁ u.1 v.1 :=
                Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsu) (Relation.EqvGen.trans _ _ _ hst1 htv)
              by_cases heq : v = u
              · subst heq; exact Relation.EqvGen.refl _
              · have hcf := (contractFun_iff_equivRel hα hα_ne hβ₁ u.2 v.2).mpr
                  ⟨fun h => heq (Subtype.ext h), huv1⟩
                rw [show v = α₁ u from Subtype.ext hcf]
                exact Relation.EqvGen.rel _ _ (Or.inl rfl)
            · by_cases hs1 : β₁ s = s
              · have hβs : β s = β₂ s := by dsimp only [β]; rw [hβ_comm, hs1]
                have ht1 : β₁ (β s) = β s := by
                  rw [hβs]
                  by_cases h2 : β₂ s = s
                  · rw [h2]; exact hs1
                  · by_contra hne; exact h2 ((hβ₂ s).symm.trans (hdisj (β₂ s) hne)).symm
                let s' : V₁ := ⟨s, hs1⟩
                let t' : V₁ := ⟨β s, ht1⟩
                have ht'_eq : t' = β₂' s' := Subtype.ext hβs
                refine ⟨fun u v hsu htv => ?_, fun _ => ⟨t', Relation.EqvGen.refl _⟩⟩
                have h1 : equivRel α₁ β₂' u s' := by
                  by_cases heq : u = s'
                  · subst heq; exact Relation.EqvGen.refl _
                  · have hcf := (contractFun_iff_equivRel hα hα_ne hβ₁ u.2 s'.2).mpr
                      ⟨fun h => heq (Subtype.ext h.symm), Relation.EqvGen.symm _ _ hsu⟩
                    rw [show s' = α₁ u from Subtype.ext hcf]
                    exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                have h2 : equivRel α₁ β₂' s' t' := by
                  rw [ht'_eq]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                have h3 : equivRel α₁ β₂' t' v := by
                  by_cases heq : v = t'
                  · subst heq; exact Relation.EqvGen.refl _
                  · have hcf := (contractFun_iff_equivRel hα hα_ne hβ₁ t'.2 v.2).mpr
                      ⟨fun h => heq (Subtype.ext h), htv⟩
                    rw [show v = α₁ t' from Subtype.ext hcf]
                    exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
              · have h2s : β₂ s = s := hdisj s hs1
                have hβs : β s = β₁ s := by dsimp only [β]; rw [h2s]
                have hst1 : equivRel α β₁ s (β s) := by
                  rw [hβs]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                refine ⟨fun u v hsu htv => ?_, fun ⟨u, hsu⟩ => ⟨u, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hst1) hsu⟩⟩
                have huv1 : equivRel α β₁ u.1 v.1 :=
                  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsu) (Relation.EqvGen.trans _ _ _ hst1 htv)
                by_cases heq : v = u
                · subst heq; exact Relation.EqvGen.refl _
                · have hcf := (contractFun_iff_equivRel hα hα_ne hβ₁ u.2 v.2).mpr
                    ⟨fun h => heq (Subtype.ext h), huv1⟩
                  rw [show v = α₁ u from Subtype.ext hcf]
                  exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          have hf := hstep s t hst
          have hb := hstep t s (stepRel_symm hα hβ hst)
          exact ⟨hf.1, ⟨hf.2, hb.2⟩⟩
        | refl _ =>
          refine ⟨fun u v hsu hsv => ?_, Iff.rfl⟩
          have huv1 := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsu) hsv
          by_cases heq : v = u
          · subst heq; exact Relation.EqvGen.refl _
          · have hcf := (contractFun_iff_equivRel hα hα_ne hβ₁ u.2 v.2).mpr
              ⟨fun h => heq (Subtype.ext h), huv1⟩
            rw [show v = α₁ u from Subtype.ext hcf]
            exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        | symm _ _ _ ih =>
          exact ⟨fun u v htu hsv => Relation.EqvGen.symm _ _ (ih.1 v u hsv htu), ih.2.symm⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          refine ⟨fun u v hsu hwv => ?_, ih1.2.trans ih2.2⟩
          obtain ⟨m, htm⟩ := ih1.2.mp ⟨u, hsu⟩
          exact Relation.EqvGen.trans _ _ _ (ih1.1 u m hsu htm) (ih2.1 m v htm hwv)
      exact (hcompat x.1 y.1 h).1 x y (Relation.EqvGen.refl _) (Relation.EqvGen.refl _)
  constructor
  · intro x hx2
    have hxf : β x.1 = x.1 := (hβ_fix x.1).mpr ⟨x.2, congrArg Subtype.val hx2⟩
    set y : V₁ := contractFun α₁ β₂' hα₁ hβ₂' x
    have hy2 : β₂' y = y := contractFun_mem_ext hα₁ hα₁_ne hβ₂' hx2
    have hyf : β y.1 = y.1 := (hβ_fix y.1).mpr ⟨y.2, congrArg Subtype.val hy2⟩
    have hne : y.1 ≠ x.1 := fun h => contractFun_ne hα₁ hα₁_ne hβ₂' hx2 (Subtype.ext h)
    have heq : equivRel α β x.1 y.1 :=
      (hrel_sub x y).mp ((contractFun_iff_equivRel hα₁ hα₁_ne hβ₂' hx2 hy2).mp rfl).2
    exact (contractFun_iff_equivRel hα hα_ne hβ hxf hyf).mpr ⟨hne, heq⟩
  · unfold loopCount
    let L := { c : Quotient (orbitSetoid α β) // ∀ z, Quotient.mk (orbitSetoid α β) z = c → β z ≠ z }
    let L₁ := { c : Quotient (orbitSetoid α β₁) // ∀ z, Quotient.mk (orbitSetoid α β₁) z = c → β₁ z ≠ z }
    let L₂ := { c : Quotient (orbitSetoid α₁ β₂') // ∀ z, Quotient.mk (orbitSetoid α₁ β₂') z = c → β₂' z ≠ z }
    haveI : Finite L₁ := inferInstance
    haveI : Finite L₂ := inferInstance
    rw [← Nat.card_sum]
    apply Nat.card_congr
    have hback1 : ∀ a b, (∀ z, equivRel α β₁ a z → β₁ z ≠ z) → equivRel α β a b → equivRel α β₁ a b := by
      intro a b hno hab
      have hinv : ∀ s t, equivRel α β s t → (equivRel α β₁ a s ↔ equivRel α β₁ a t) := by
        intro s t hst
        induction hst with
        | rel u v huv =>
          have hd : ∀ u v, stepRel α β u v → equivRel α β₁ a u → equivRel α β₁ a v := by
            rintro u v (rfl | rfl) hau
            · exact Relation.EqvGen.trans _ _ _ hau (Relation.EqvGen.rel _ _ (Or.inl rfl))
            · have hu1 : β₁ u ≠ u := hno u hau
              have hβu : β u = β₁ u := by simp [β, hdisj u hu1]
              rw [hβu]
              exact Relation.EqvGen.trans _ _ _ hau (Relation.EqvGen.rel _ _ (Or.inr rfl))
          exact ⟨hd u v huv, hd v u (stepRel_symm hα hβ huv)⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hinv a b hab).mp (Relation.EqvGen.refl _)
    refine Equiv.symm (Equiv.ofBijective (fun x : L₁ ⊕ L₂ => match x with
      | Sum.inl c => ⟨Quotient.liftOn c.1 (fun z => Quotient.mk (orbitSetoid α β) z)
          (fun _ _ h => Quotient.sound (hlift1 _ _ h)), by
            rcases Quotient.exists_rep c.1 with ⟨a, ha⟩
            rw [← ha]; intro z hz
            have hab : equivRel α β a z := Quotient.exact hz.symm
            have hno : ∀ w, equivRel α β₁ a w → β₁ w ≠ w := fun w haw =>
              c.2 w (by rw [← ha]; exact Quotient.sound (Relation.EqvGen.symm _ _ haw))
            have h1 : β₁ z ≠ z := hno z (hback1 a z hno hab)
            intro hfz; exact h1 ((hβ_fix z).mp hfz).1⟩
      | Sum.inr c => ⟨Quotient.liftOn c.1 (fun z => Quotient.mk (orbitSetoid α β) z.1)
          (fun _ _ h => Quotient.sound ((hrel_sub _ _).mp h)), by
            rcases Quotient.exists_rep c.1 with ⟨a, ha⟩
            rw [← ha]; intro z hz hfz
            have hz1 : β₁ z = z := ((hβ_fix z).mp hfz).1
            have hz2 : β₂ z = z := ((hβ_fix z).mp hfz).2
            let z' : V₁ := ⟨z, hz1⟩
            have hab : equivRel α β a.1 z'.1 := Quotient.exact hz.symm
            have hrel' : equivRel α₁ β₂' a z' := (hrel_sub a z').mpr hab
            exact c.2 z' (by rw [← ha]; exact Quotient.sound (Relation.EqvGen.symm _ _ hrel'))
              (Subtype.ext hz2)⟩) ⟨?_, ?_⟩)
    · intro x y hxy
      have hval := congrArg Subtype.val hxy
      rcases x with ⟨q₁, hq₁⟩ | ⟨q₂, hq₂⟩ <;> rcases y with ⟨r₁, hr₁⟩ | ⟨r₂, hr₂⟩
      · apply congrArg Sum.inl; apply Subtype.ext
        rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩
        rcases Quotient.exists_rep r₁ with ⟨b, rfl⟩
        have hno : ∀ w, equivRel α β₁ a w → β₁ w ≠ w := fun w haw =>
          hq₁ w (Quotient.sound (Relation.EqvGen.symm _ _ haw))
        exact Quotient.sound (hback1 a b hno (Quotient.exact hval))
      · exfalso
        rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩
        rcases Quotient.exists_rep r₂ with ⟨b, rfl⟩
        have hno : ∀ w, equivRel α β₁ a w → β₁ w ≠ w := fun w haw =>
          hq₁ w (Quotient.sound (Relation.EqvGen.symm _ _ haw))
        exact hno b.1 (hback1 a b.1 hno (Quotient.exact hval)) b.2
      · exfalso
        rcases Quotient.exists_rep q₂ with ⟨a, rfl⟩
        rcases Quotient.exists_rep r₁ with ⟨b, rfl⟩
        have hno : ∀ w, equivRel α β₁ b w → β₁ w ≠ w := fun w hbw =>
          hr₁ w (Quotient.sound (Relation.EqvGen.symm _ _ hbw))
        exact hno a.1 (hback1 b a.1 hno (Relation.EqvGen.symm _ _ (Quotient.exact hval))) a.2
      · apply congrArg Sum.inr; apply Subtype.ext
        rcases Quotient.exists_rep q₂ with ⟨a, rfl⟩
        rcases Quotient.exists_rep r₂ with ⟨b, rfl⟩
        exact Quotient.sound ((hrel_sub a b).mpr (Quotient.exact hval))
    · rintro ⟨q, hq⟩
      rcases Quotient.exists_rep q with ⟨a, rfl⟩
      by_cases hmeet : ∃ u : V₁, equivRel α β a u.1
      · rcases hmeet with ⟨u, hau⟩
        refine ⟨Sum.inr ⟨Quotient.mk (orbitSetoid α₁ β₂') u, fun z hz hzf => ?_⟩, ?_⟩
        · have huz : equivRel α β u.1 z.1 := (hrel_sub u z).mp (Relation.EqvGen.symm _ _ (Quotient.exact hz))
          exact hq z.1 (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hau huz)))
            ((hβ_fix z.1).mpr ⟨z.2, congrArg Subtype.val hzf⟩)
        · apply Subtype.ext; exact Quotient.sound (Relation.EqvGen.symm _ _ hau)
      · refine ⟨Sum.inl ⟨Quotient.mk (orbitSetoid α β₁) a, fun z hz hz1 => ?_⟩, ?_⟩
        · exact hmeet ⟨⟨z, hz1⟩, hlift1 _ _ (Relation.EqvGen.symm _ _ (Quotient.exact hz))⟩
        · apply Subtype.ext; rfl

lemma equivRel_disjoint_component {W : Type*} [Fintype W] [DecidableEq W]
    {α₁ β₁ : V → V} {α₂ : W → W} :
    let α : V ⊕ W → V ⊕ W := Sum.map α₁ α₂
    let β : V ⊕ W → V ⊕ W := Sum.map β₁ id
    (∀ x y : V, equivRel α β (Sum.inl x) (Sum.inl y) ↔ equivRel α₁ β₁ x y) ∧
    (∀ (x : V) (y : W), ¬ equivRel α β (Sum.inl x) (Sum.inr y)) ∧
    loopCount α β = loopCount α₁ β₁ := by
  intro α β
  have hno_cross : ∀ a b : V ⊕ W, equivRel α β a b → (a.isLeft ↔ b.isLeft) := by
    intro a b hab
    induction hab with
    | rel u v huv => rcases huv with rfl | rfl <;> cases u <;> simp [α, β]
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hleft : ∀ x y : V, equivRel α β (Sum.inl x) (Sum.inl y) ↔ equivRel α₁ β₁ x y := by
    intro x y
    constructor
    · intro h
      have hgen : ∀ a b : V ⊕ W, equivRel α β a b →
          ∀ (x y : V), a = Sum.inl x → b = Sum.inl y → equivRel α₁ β₁ x y := by
        intro a b hab
        induction hab with
        | rel u v huv =>
          intro x' y' hx' hy'; subst hx'
          rcases huv with rfl | rfl
          · cases hy'; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          · cases hy'; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        | refl _ => intro x' y' hx' hy'; subst hx'; cases hy'; exact Relation.EqvGen.refl _
        | symm _ _ _ ih => intro x' y' hx' hy'; exact Relation.EqvGen.symm _ _ (ih y' x' hy' hx')
        | trans u v _ huv _ ih1 ih2 =>
          intro x' y' hx' hy'
          have hv : v.isLeft = true := by
            have := (hno_cross u v huv).mp (by simp [hx']); simpa using this
          cases v with
          | inl z => exact Relation.EqvGen.trans _ _ _ (ih1 x' z hx' rfl) (ih2 z y' rfl hy')
          | inr z => simp at hv
      exact hgen _ _ h x y rfl rfl
    · intro h
      induction h with
      | rel _ _ huv =>
        rcases huv with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  refine ⟨hleft, fun x y h => by simpa using (hno_cross _ _ h).mp (by simp), ?_⟩
  unfold loopCount
  apply Nat.card_congr
  refine Equiv.symm (Equiv.ofBijective (fun c => ⟨Quotient.liftOn c.1
      (fun z => Quotient.mk (orbitSetoid α β) (Sum.inl z))
      (fun _ _ h => Quotient.sound ((hleft _ _).mpr h)), by
        rcases c with ⟨q, hq⟩
        rcases Quotient.exists_rep q with ⟨a, rfl⟩
        intro z hz hfz
        cases z with
        | inl z' =>
          have haz : equivRel α₁ β₁ a z' := (hleft a z').mp (Quotient.exact hz.symm)
          have hfz' : β₁ z' = z' := by simpa [β] using hfz
          exact hq z' (Quotient.sound (Relation.EqvGen.symm _ _ haz)) hfz'
        | inr w =>
          have := (hno_cross _ _ (Quotient.exact hz.symm)).mp (by simp)
          simp at this⟩) ⟨?_, ?_⟩)
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
    have hv := congrArg Subtype.val h
    apply Subtype.ext
    rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨b, rfl⟩
    exact Quotient.sound ((hleft a b).mp (Quotient.exact hv))
  · rintro ⟨q, hq⟩
    rcases Quotient.exists_rep q with ⟨z, rfl⟩
    cases z with
    | inl a =>
      refine ⟨⟨Quotient.mk (orbitSetoid α₁ β₁) a, fun x hx hfx => ?_⟩, ?_⟩
      · have hax : equivRel α β (Sum.inl a) (Sum.inl x) :=
          (hleft a x).mpr (Relation.EqvGen.symm _ _ (Quotient.exact hx))
        exact hq (Sum.inl x) (Quotient.sound (Relation.EqvGen.symm _ _ hax)) (by simp [β, hfx])
      · apply Subtype.ext; rfl
    | inr w => exfalso; exact hq (Sum.inr w) rfl (by simp [β])

end ContractionProofs

section DiagramModel

lemma BrauerDiagram_ext {n : ℕ} {d₁ d₂ : BrauerDiagram n} (h : d₁.toFun = d₂.toFun) : d₁ = d₂ := by
  cases d₁; cases d₂; cases h; rfl

instance instDecidableEqBrauerDiagram (n : ℕ) : DecidableEq (BrauerDiagram n) :=
  fun d₁ d₂ => decidable_of_iff (d₁.toFun = d₂.toFun) ⟨BrauerDiagram_ext, congrArg BrauerDiagram.toFun⟩

instance instFintypeBrauerDiagram (n : ℕ) : Fintype (BrauerDiagram n) :=
  Fintype.ofEquiv { f : Fin n ⊕ Fin n → Fin n ⊕ Fin n // (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) }
    { toFun := fun f => ⟨f.1, f.2.1, f.2.2⟩
      invFun := fun d => ⟨d.toFun, d.invol, d.no_fixed⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma α₂_invol {n : ℕ} (d₁ d₂ : BrauerDiagram n) (p : Bool × (Fin n ⊕ Fin n)) :
    α₂ d₁ d₂ (α₂ d₁ d₂ p) = p := by
  rcases p with ⟨b, x⟩; cases b <;> simp [α₂, d₁.invol, d₂.invol]

lemma α₂_ne {n : ℕ} (d₁ d₂ : BrauerDiagram n) (p : Bool × (Fin n ⊕ Fin n)) :
    α₂ d₁ d₂ p ≠ p := by
  rcases p with ⟨b, x⟩; cases b <;> simp [α₂, d₁.no_fixed, d₂.no_fixed]

lemma β₂_invol {n : ℕ} (p : Bool × (Fin n ⊕ Fin n)) : β₂ (β₂ p) = p := by
  rcases p with ⟨b, x⟩; cases b <;> cases x <;> rfl

lemma β₂_extEmbed {n : ℕ} (x : Fin n ⊕ Fin n) : β₂ (extEmbed x) = extEmbed x := by
  cases x <;> rfl

lemma extEmbed_snd_of_fix {n : ℕ} {p : Bool × (Fin n ⊕ Fin n)} (hp : β₂ p = p) :
    extEmbed p.2 = p := by
  rcases p with ⟨b, x⟩; cases b <;> cases x <;> simp [β₂, extEmbed] at hp ⊢

lemma comp_toFun_eq {n : ℕ} (d₁ d₂ : BrauerDiagram n) (x y : Fin n ⊕ Fin n)
    (hne : y ≠ x) (heqv : equivRel (α₂ d₁ d₂) β₂ (extEmbed x) (extEmbed y)) :
    (BrauerDiagram.comp d₁ d₂).toFun x = y := by
  have hne' : extEmbed y ≠ extEmbed x := fun h => hne (by
    cases x <;> cases y <;> simp [extEmbed] at h ⊢; all_goals exact h)
  have hcf := (contractFun_iff_equivRel (α₂_invol d₁ d₂) (α₂_ne d₁ d₂) β₂_invol
    (β₂_extEmbed x) (β₂_extEmbed y)).mpr ⟨hne', heqv⟩
  change (contractFun (α₂ d₁ d₂) β₂ _ _ (extEmbed x)).2 = y
  rw [← hcf]
  cases y <;> rfl

lemma loops_eq_zero_of_all_reach_ext {n : ℕ} (d₁ d₂ : BrauerDiagram n)
    (h : ∀ p : Bool × (Fin n ⊕ Fin n), ∃ q, equivRel (α₂ d₁ d₂) β₂ p q ∧ β₂ q = q) :
    BrauerDiagram.loops d₁ d₂ = 0 := by
  unfold BrauerDiagram.loops loopCount
  have hEmpty : IsEmpty { c : Quotient (orbitSetoid (α₂ d₁ d₂) β₂) //
      ∀ z, Quotient.mk (orbitSetoid (α₂ d₁ d₂) β₂) z = c → β₂ z ≠ z } := by
    refine ⟨fun c => ?_⟩
    rcases Quotient.exists_rep c.1 with ⟨p, hp⟩
    rcases h p with ⟨q, hpq, hq⟩
    exact c.2 q (by rw [← hp]; exact Quotient.sound (Relation.EqvGen.symm _ _ hpq)) hq
  exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

lemma id_comp_and_loops {n : ℕ} (d : BrauerDiagram n) :
    BrauerDiagram.comp (BrauerDiagram.id n) d = d ∧
    BrauerDiagram.loops (BrauerDiagram.id n) d = 0 := by
  constructor
  · apply BrauerDiagram_ext; funext x
    apply comp_toFun_eq _ _ x (d.toFun x) (d.no_fixed x)
    cases x with
    | inl i =>
      have h13 : equivRel (α₂ (BrauerDiagram.id n) d) β₂ (false, Sum.inl i) (true, d.toFun (Sum.inl i)) :=
        Relation.EqvGen.trans _ (false, Sum.inr i) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.trans _ (true, Sum.inl i) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      cases hd : d.toFun (Sum.inl i) with
      | inl j =>
        rw [hd] at h13
        exact Relation.EqvGen.trans _ _ _ h13
          (Relation.EqvGen.trans _ (false, Sum.inr j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      | inr j => rw [hd] at h13; exact h13
    | inr i =>
      have h1 : equivRel (α₂ (BrauerDiagram.id n) d) β₂ (true, Sum.inr i) (true, d.toFun (Sum.inr i)) :=
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      cases hd : d.toFun (Sum.inr i) with
      | inl j =>
        rw [hd] at h1
        exact Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ (false, Sum.inr j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      | inr j => rw [hd] at h1; exact h1
  · apply loops_eq_zero_of_all_reach_ext
    rintro ⟨b, x⟩
    cases b with
    | false =>
      cases x with
      | inl i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
      | inr i => exact ⟨(false, Sum.inl i), Relation.EqvGen.rel _ _ (Or.inl rfl), rfl⟩
    | true =>
      cases x with
      | inl i =>
        exact ⟨(false, Sum.inl i),
          Relation.EqvGen.trans _ (false, Sum.inr i) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)), rfl⟩
      | inr i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩

lemma comp_id_and_loops {n : ℕ} (d : BrauerDiagram n) :
    BrauerDiagram.comp d (BrauerDiagram.id n) = d ∧
    BrauerDiagram.loops d (BrauerDiagram.id n) = 0 := by
  constructor
  · apply BrauerDiagram_ext; funext x
    apply comp_toFun_eq _ _ x (d.toFun x) (d.no_fixed x)
    cases x with
    | inl i =>
      have h1 : equivRel (α₂ d (BrauerDiagram.id n)) β₂ (false, Sum.inl i) (false, d.toFun (Sum.inl i)) :=
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      cases hd : d.toFun (Sum.inl i) with
      | inl j => rw [hd] at h1; exact h1
      | inr j =>
        rw [hd] at h1
        exact Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ (true, Sum.inl j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    | inr i =>
      have h13 : equivRel (α₂ d (BrauerDiagram.id n)) β₂ (true, Sum.inr i) (false, d.toFun (Sum.inr i)) :=
        Relation.EqvGen.trans _ (true, Sum.inl i) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.trans _ (false, Sum.inr i) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      cases hd : d.toFun (Sum.inr i) with
      | inl j => rw [hd] at h13; exact h13
      | inr j =>
        rw [hd] at h13
        exact Relation.EqvGen.trans _ _ _ h13
          (Relation.EqvGen.trans _ (true, Sum.inl j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  · apply loops_eq_zero_of_all_reach_ext
    rintro ⟨b, x⟩
    cases b with
    | false =>
      cases x with
      | inl i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
      | inr i =>
        exact ⟨(true, Sum.inr i),
          Relation.EqvGen.trans _ (true, Sum.inl i) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl)), rfl⟩
    | true =>
      cases x with
      | inl i => exact ⟨(true, Sum.inr i), Relation.EqvGen.rel _ _ (Or.inl rfl), rfl⟩
      | inr i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩

lemma comp_assoc_and_loops {n : ℕ} (d₁ d₂ d₃ : BrauerDiagram n) :
    BrauerDiagram.comp (BrauerDiagram.comp d₁ d₂) d₃ =
      BrauerDiagram.comp d₁ (BrauerDiagram.comp d₂ d₃) ∧
    BrauerDiagram.loops d₁ d₂ + BrauerDiagram.loops (BrauerDiagram.comp d₁ d₂) d₃ =
      BrauerDiagram.loops d₂ d₃ + BrauerDiagram.loops d₁ (BrauerDiagram.comp d₂ d₃) := by
  let V3 := Fin 3 × (Fin n ⊕ Fin n)
  let α3 : V3 → V3 := fun p => match p.1 with
    | ⟨0, _⟩ => (⟨0, by decide⟩, d₁.toFun p.2)
    | ⟨1, _⟩ => (⟨1, by decide⟩, d₂.toFun p.2)
    | ⟨2, _⟩ => (⟨2, by decide⟩, d₃.toFun p.2)
  have hα3 : ∀ p, α3 (α3 p) = p := by
    rintro ⟨k, x⟩; fin_cases k <;> simp [α3, d₁.invol, d₂.invol, d₃.invol]
  have hα3_ne : ∀ p, α3 p ≠ p := by
    rintro ⟨k, x⟩ h
    fin_cases k
    · exact d₁.no_fixed x (congrArg Prod.snd h)
    · exact d₂.no_fixed x (congrArg Prod.snd h)
    · exact d₃.no_fixed x (congrArg Prod.snd h)
  let β31 : V3 → V3 := fun p => match p with
    | (⟨0, _⟩, Sum.inr i) => (⟨1, by decide⟩, Sum.inl i)
    | (⟨1, _⟩, Sum.inl i) => (⟨0, by decide⟩, Sum.inr i)
    | q => q
  let β32 : V3 → V3 := fun p => match p with
    | (⟨1, _⟩, Sum.inr i) => (⟨2, by decide⟩, Sum.inl i)
    | (⟨2, _⟩, Sum.inl i) => (⟨1, by decide⟩, Sum.inr i)
    | q => q
  have hβ31 : ∀ p, β31 (β31 p) = p := by rintro ⟨k, x⟩; fin_cases k <;> cases x <;> rfl
  have hβ32 : ∀ p, β32 (β32 p) = p := by rintro ⟨k, x⟩; fin_cases k <;> cases x <;> rfl
  have hdisj12 : ∀ p, β31 p ≠ p → β32 p = p := by
    rintro ⟨k, x⟩ h; fin_cases k <;> cases x <;> simp [β31, β32] at h ⊢
  have hdisj21 : ∀ p, β32 p ≠ p → β31 p = p := by
    rintro ⟨k, x⟩ h; fin_cases k <;> cases x <;> simp [β31, β32] at h ⊢
  have h12 := two_step_contraction hα3 hα3_ne hβ31 hβ32 hdisj12
  have h21 := two_step_contraction hα3 hα3_ne hβ32 hβ31 hdisj21
  have hβeq : (fun p => β31 (β32 p)) = (fun p => β32 (β31 p)) := by
    funext ⟨k, x⟩; fin_cases k <;> cases x <;> rfl
  let e1_split : (Bool × (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n) ≃ V3 :=
    { toFun := fun s => match s with
        | Sum.inl (false, x) => (⟨0, by decide⟩, x)
        | Sum.inl (true, x) => (⟨1, by decide⟩, x)
        | Sum.inr x => (⟨2, by decide⟩, x)
      invFun := fun p => match p with
        | (⟨0, _⟩, x) => Sum.inl (false, x)
        | (⟨1, _⟩, x) => Sum.inl (true, x)
        | (⟨2, _⟩, x) => Sum.inr x
      left_inv := fun s => by
        rcases s with ⟨b, x⟩ | x
        · cases b <;> rfl
        · rfl
      right_inv := fun ⟨k, x⟩ => by fin_cases k <;> rfl }
  have hα_e1 : ∀ s, α3 (e1_split s) = e1_split (Sum.map (α₂ d₁ d₂) d₃.toFun s) := by
    intro s
    rcases s with ⟨b, x⟩ | x
    · cases b <;> rfl
    · rfl
  have hβ_e1 : ∀ s, β31 (e1_split s) = e1_split (Sum.map β₂ id s) := by
    intro s
    rcases s with ⟨b, x⟩ | x
    · cases b <;> cases x <;> rfl
    · cases x <;> rfl
  have hloop31 : loopCount α3 β31 = BrauerDiagram.loops d₁ d₂ := by
    rw [← loopCount_transport e1_split hα_e1 hβ_e1]; exact equivRel_disjoint_component.2.2
  let e2_split : (Bool × (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n) ≃ V3 :=
    { toFun := fun s => match s with
        | Sum.inl (false, x) => (⟨1, by decide⟩, x)
        | Sum.inl (true, x) => (⟨2, by decide⟩, x)
        | Sum.inr x => (⟨0, by decide⟩, x)
      invFun := fun p => match p with
        | (⟨0, _⟩, x) => Sum.inr x
        | (⟨1, _⟩, x) => Sum.inl (false, x)
        | (⟨2, _⟩, x) => Sum.inl (true, x)
      left_inv := fun s => by
        rcases s with ⟨b, x⟩ | x
        · cases b <;> rfl
        · rfl
      right_inv := fun ⟨k, x⟩ => by fin_cases k <;> rfl }
  have hα_e2 : ∀ s, α3 (e2_split s) = e2_split (Sum.map (α₂ d₂ d₃) d₁.toFun s) := by
    intro s
    rcases s with ⟨b, x⟩ | x
    · cases b <;> rfl
    · rfl
  have hβ_e2 : ∀ s, β32 (e2_split s) = e2_split (Sum.map β₂ id s) := by
    intro s
    rcases s with ⟨b, x⟩ | x
    · cases b <;> cases x <;> rfl
    · cases x <;> rfl
  have hloop32 : loopCount α3 β32 = BrauerDiagram.loops d₂ d₃ := by
    rw [← loopCount_transport e2_split hα_e2 hβ_e2]; exact equivRel_disjoint_component.2.2
  let V₁ := { p : V3 // β31 p = p }
  let eV1 : Bool × (Fin n ⊕ Fin n) ≃ V₁ :=
    { toFun := fun p => match p with
        | (false, Sum.inl i) => ⟨(⟨0, by decide⟩, Sum.inl i), rfl⟩
        | (false, Sum.inr i) => ⟨(⟨1, by decide⟩, Sum.inr i), rfl⟩
        | (true, x) => ⟨(⟨2, by decide⟩, x), by cases x <;> rfl⟩
      invFun := fun p => match p.1 with
        | (⟨0, _⟩, Sum.inl i) => (false, Sum.inl i)
        | (⟨0, _⟩, Sum.inr i) => (false, Sum.inr i)
        | (⟨1, _⟩, Sum.inl i) => (false, Sum.inl i)
        | (⟨1, _⟩, Sum.inr i) => (false, Sum.inr i)
        | (⟨2, _⟩, x) => (true, x)
      left_inv := fun ⟨b, x⟩ => by cases b <;> cases x <;> rfl
      right_inv := fun ⟨⟨k, x⟩, hp⟩ => by
        fin_cases k <;> cases x <;> first | rfl | (exfalso; have hv := congrArg (fun p => p.1.val) hp; simp only [β31] at hv; omega) }
  let α31' : V₁ → V₁ := fun p => ⟨contractFun α3 β31 hα3 hβ31 p.1, contractFun_mem_ext hα3 hα3_ne hβ31 p.2⟩
  let β32' : V₁ → V₁ := fun p => ⟨β32 p.1, by
    by_cases h2 : β32 p.1 = p.1
    · rw [h2]; exact p.2
    · by_contra hne; exact h2 ((hβ32 p.1).symm.trans (hdisj12 (β32 p.1) hne)).symm⟩
  have hα_V1 : ∀ p, α31' (eV1 p) = eV1 (α₂ (BrauerDiagram.comp d₁ d₂) d₃ p) := by
    intro ⟨b, x⟩
    cases b with
    | false =>
      have hαs : ∀ s, Sum.map (α₂ d₁ d₂) d₃.toFun (Sum.map (α₂ d₁ d₂) d₃.toFun s) = s := by
        intro s
        rcases s with p | y
        · exact congrArg Sum.inl (α₂_invol d₁ d₂ p)
        · exact congrArg Sum.inr (d₃.invol y)
      have hαs_ne : ∀ s, Sum.map (α₂ d₁ d₂) d₃.toFun s ≠ s := by
        intro s
        rcases s with p | y
        · intro h; exact α₂_ne d₁ d₂ p (Sum.inl.inj h)
        · intro h; exact d₃.no_fixed y (Sum.inr.inj h)
      have hβs : ∀ s : (Bool × (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n),
          Sum.map β₂ id (Sum.map β₂ id s) = s := by
        intro s
        rcases s with p | y
        · exact congrArg Sum.inl (β₂_invol p)
        · rfl
      have htr := contractFun_transport e1_split hαs hαs_ne hβs hα3 hα3_ne hβ31 hα_e1 hβ_e1
        (x := Sum.inl (extEmbed x)) (by simp [β₂_extEmbed])
      have hsub : contractFun (Sum.map (α₂ d₁ d₂) d₃.toFun) (Sum.map β₂ id) hαs hβs (Sum.inl (extEmbed x)) =
          Sum.inl (contractFun (α₂ d₁ d₂) β₂ (α₂_invol d₁ d₂) β₂_invol (extEmbed x)) := by
        symm
        set q := contractFun (α₂ d₁ d₂) β₂ (α₂_invol d₁ d₂) β₂_invol (extEmbed x)
        have hq : β₂ q = q := contractFun_mem_ext (α₂_invol d₁ d₂) (α₂_ne d₁ d₂) β₂_invol (β₂_extEmbed x)
        refine (contractFun_iff_equivRel hαs hαs_ne hβs (by simp [β₂_extEmbed]) (by simp [hq])).mpr ⟨?_, ?_⟩
        · intro h; exact contractFun_ne (α₂_invol d₁ d₂) (α₂_ne d₁ d₂) β₂_invol (β₂_extEmbed x) (Sum.inl.inj h)
        · exact (equivRel_disjoint_component.1 (extEmbed x) q).mpr
            ((contractFun_iff_equivRel (α₂_invol d₁ d₂) (α₂_ne d₁ d₂) β₂_invol (β₂_extEmbed x) hq).mp rfl).2
      have hx_eq : e1_split (Sum.inl (extEmbed x)) = (eV1 (false, x)).1 := by cases x <;> rfl
      apply Subtype.ext
      change contractFun α3 β31 hα3 hβ31 (eV1 (false, x)).1 = (eV1 (false, (BrauerDiagram.comp d₁ d₂).toFun x)).1
      rw [← hx_eq, ← htr, hsub]
      dsimp only [BrauerDiagram.comp]
      have hq : β₂ (contractFun (α₂ d₁ d₂) β₂ (α₂_invol d₁ d₂) β₂_invol (extEmbed x)) =
          contractFun (α₂ d₁ d₂) β₂ (α₂_invol d₁ d₂) β₂_invol (extEmbed x) :=
        contractFun_mem_ext (α₂_invol d₁ d₂) (α₂_ne d₁ d₂) β₂_invol (β₂_extEmbed x)
      generalize contractFun (α₂ d₁ d₂) β₂ (α₂_invol d₁ d₂) β₂_invol (extEmbed x) = q at hq ⊢
      rcases q with ⟨bq, yq⟩
      cases bq <;> cases yq <;> simp [β₂, e1_split, eV1] at hq ⊢
    | true =>
      apply Subtype.ext
      change contractFun α3 β31 hα3 hβ31 (⟨2, by decide⟩, x) = (⟨2, by decide⟩, d₃.toFun x)
      symm
      refine (contractFun_iff_equivRel hα3 hα3_ne hβ31 (by cases x <;> rfl) (by cases d₃.toFun x <;> rfl)).mpr ⟨?_, ?_⟩
      · intro h; exact d₃.no_fixed x (congrArg Prod.snd h)
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hβ_V1 : ∀ p, β32' (eV1 p) = eV1 (β₂ p) := by rintro ⟨b, x⟩; cases b <;> cases x <;> rfl
  let V₂ := { p : V3 // β32 p = p }
  let eV2 : Bool × (Fin n ⊕ Fin n) ≃ V₂ :=
    { toFun := fun p => match p with
        | (false, x) => ⟨(⟨0, by decide⟩, x), by cases x <;> rfl⟩
        | (true, Sum.inl i) => ⟨(⟨1, by decide⟩, Sum.inl i), rfl⟩
        | (true, Sum.inr i) => ⟨(⟨2, by decide⟩, Sum.inr i), rfl⟩
      invFun := fun p => match p.1 with
        | (⟨0, _⟩, x) => (false, x)
        | (⟨1, _⟩, Sum.inl i) => (true, Sum.inl i)
        | (⟨1, _⟩, Sum.inr i) => (true, Sum.inr i)
        | (⟨2, _⟩, Sum.inl i) => (true, Sum.inl i)
        | (⟨2, _⟩, Sum.inr i) => (true, Sum.inr i)
      left_inv := fun ⟨b, x⟩ => by cases b <;> cases x <;> rfl
      right_inv := fun ⟨⟨k, x⟩, hp⟩ => by
        fin_cases k <;> cases x <;> first | rfl | (exfalso; have hv := congrArg (fun p => p.1.val) hp; simp only [β32] at hv; omega) }
  let α32' : V₂ → V₂ := fun p => ⟨contractFun α3 β32 hα3 hβ32 p.1, contractFun_mem_ext hα3 hα3_ne hβ32 p.2⟩
  let β31' : V₂ → V₂ := fun p => ⟨β31 p.1, by
    by_cases h1 : β31 p.1 = p.1
    · rw [h1]; exact p.2
    · by_contra hne; exact h1 ((hβ31 p.1).symm.trans (hdisj21 (β31 p.1) hne)).symm⟩
  have hα_V2 : ∀ p, α32' (eV2 p) = eV2 (α₂ d₁ (BrauerDiagram.comp d₂ d₃) p) := by
    intro ⟨b, x⟩
    cases b with
    | false =>
      apply Subtype.ext
      change contractFun α3 β32 hα3 hβ32 (⟨0, by decide⟩, x) = (⟨0, by decide⟩, d₁.toFun x)
      symm
      refine (contractFun_iff_equivRel hα3 hα3_ne hβ32 (by cases x <;> rfl) (by cases d₁.toFun x <;> rfl)).mpr ⟨?_, ?_⟩
      · intro h; exact d₁.no_fixed x (congrArg Prod.snd h)
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    | true =>
      have hαs : ∀ s, Sum.map (α₂ d₂ d₃) d₁.toFun (Sum.map (α₂ d₂ d₃) d₁.toFun s) = s := by
        intro s
        rcases s with p | y
        · exact congrArg Sum.inl (α₂_invol d₂ d₃ p)
        · exact congrArg Sum.inr (d₁.invol y)
      have hαs_ne : ∀ s, Sum.map (α₂ d₂ d₃) d₁.toFun s ≠ s := by
        intro s
        rcases s with p | y
        · intro h; exact α₂_ne d₂ d₃ p (Sum.inl.inj h)
        · intro h; exact d₁.no_fixed y (Sum.inr.inj h)
      have hβs : ∀ s : (Bool × (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n),
          Sum.map β₂ id (Sum.map β₂ id s) = s := by
        intro s
        rcases s with p | y
        · exact congrArg Sum.inl (β₂_invol p)
        · rfl
      have htr := contractFun_transport e2_split hαs hαs_ne hβs hα3 hα3_ne hβ32 hα_e2 hβ_e2
        (x := Sum.inl (extEmbed x)) (by simp [β₂_extEmbed])
      have hsub : contractFun (Sum.map (α₂ d₂ d₃) d₁.toFun) (Sum.map β₂ id) hαs hβs (Sum.inl (extEmbed x)) =
          Sum.inl (contractFun (α₂ d₂ d₃) β₂ (α₂_invol d₂ d₃) β₂_invol (extEmbed x)) := by
        symm
        set q := contractFun (α₂ d₂ d₃) β₂ (α₂_invol d₂ d₃) β₂_invol (extEmbed x)
        have hq : β₂ q = q := contractFun_mem_ext (α₂_invol d₂ d₃) (α₂_ne d₂ d₃) β₂_invol (β₂_extEmbed x)
        refine (contractFun_iff_equivRel hαs hαs_ne hβs (by simp [β₂_extEmbed]) (by simp [hq])).mpr ⟨?_, ?_⟩
        · intro h; exact contractFun_ne (α₂_invol d₂ d₃) (α₂_ne d₂ d₃) β₂_invol (β₂_extEmbed x) (Sum.inl.inj h)
        · exact (equivRel_disjoint_component.1 (extEmbed x) q).mpr
            ((contractFun_iff_equivRel (α₂_invol d₂ d₃) (α₂_ne d₂ d₃) β₂_invol (β₂_extEmbed x) hq).mp rfl).2
      have hx_eq : e2_split (Sum.inl (extEmbed x)) = (eV2 (true, x)).1 := by cases x <;> rfl
      apply Subtype.ext
      change contractFun α3 β32 hα3 hβ32 (eV2 (true, x)).1 = (eV2 (true, (BrauerDiagram.comp d₂ d₃).toFun x)).1
      rw [← hx_eq, ← htr, hsub]
      dsimp only [BrauerDiagram.comp]
      have hq : β₂ (contractFun (α₂ d₂ d₃) β₂ (α₂_invol d₂ d₃) β₂_invol (extEmbed x)) =
          contractFun (α₂ d₂ d₃) β₂ (α₂_invol d₂ d₃) β₂_invol (extEmbed x) :=
        contractFun_mem_ext (α₂_invol d₂ d₃) (α₂_ne d₂ d₃) β₂_invol (β₂_extEmbed x)
      generalize contractFun (α₂ d₂ d₃) β₂ (α₂_invol d₂ d₃) β₂_invol (extEmbed x) = q at hq ⊢
      rcases q with ⟨bq, yq⟩
      cases bq <;> cases yq <;> simp [β₂, e2_split, eV2] at hq ⊢
  have hβ_V2 : ∀ p, β31' (eV2 p) = eV2 (β₂ p) := by rintro ⟨b, x⟩; cases b <;> cases x <;> rfl
  constructor
  · apply BrauerDiagram_ext; funext x
    have hL1 := h12.1 (eV1 (extEmbed x)) (by change β32' (eV1 (extEmbed x)) = _; rw [hβ_V1, β₂_extEmbed])
    have hR1 := h21.1 (eV2 (extEmbed x)) (by change β31' (eV2 (extEmbed x)) = _; rw [hβ_V2, β₂_extEmbed])
    have hL2 := contractFun_transport eV1 (α₂_invol _ _) (α₂_ne _ _) β₂_invol
      (fun p => Subtype.ext (contractFun_invol hα3 hα3_ne hβ31 p.2))
      (fun p h => contractFun_ne hα3 hα3_ne hβ31 p.2 (congrArg Subtype.val h))
      (fun p => Subtype.ext (hβ32 p.1)) hα_V1 hβ_V1 (β₂_extEmbed x)
    have hR2 := contractFun_transport eV2 (α₂_invol _ _) (α₂_ne _ _) β₂_invol
      (fun p => Subtype.ext (contractFun_invol hα3 hα3_ne hβ32 p.2))
      (fun p h => contractFun_ne hα3 hα3_ne hβ32 p.2 (congrArg Subtype.val h))
      (fun p => Subtype.ext (hβ31 p.1)) hα_V2 hβ_V2 (β₂_extEmbed x)
    have hv_eq : (eV1 (extEmbed x)).1 = (eV2 (extEmbed x)).1 := by cases x <;> rfl
    have hβ12 : ∀ p : V3, β31 (β32 (β31 (β32 p))) = p := fun p => by
      rw [congrFun hβeq (β31 (β32 p)), hβ31, hβ32]
    have hβ21 : ∀ p : V3, β32 (β31 (β32 (β31 p))) = p := fun p => by
      rw [← congrFun hβeq (β32 (β31 p)), hβ32, hβ31]
    have hβc : contractFun α3 (fun p => β31 (β32 p)) hα3 hβ12 (eV1 (extEmbed x)).1 =
        contractFun α3 (fun p => β32 (β31 p)) hα3 hβ21 (eV2 (extEmbed x)).1 := by
      have hcong : ∀ (f g : V3 → V3) (hf : ∀ p, f (f p) = p) (hg : ∀ p, g (g p) = p),
          f = g → contractFun α3 f hα3 hf (eV2 (extEmbed x)).1 =
            contractFun α3 g hα3 hg (eV2 (extEmbed x)).1 := by
        rintro f _ hf hg rfl; rfl
      rw [hv_eq]
      exact hcong _ _ hβ12 hβ21 hβeq
    have h1 : (eV1 (contractFun (α₂ (BrauerDiagram.comp d₁ d₂) d₃) β₂ (α₂_invol _ _) β₂_invol (extEmbed x))).1 =
        (eV2 (contractFun (α₂ d₁ (BrauerDiagram.comp d₂ d₃)) β₂ (α₂_invol _ _) β₂_invol (extEmbed x))).1 := by
      rw [hL2, hL1, hβc, ← hR1, ← hR2]
    have h2 := congrArg Prod.snd h1
    have hs1 : ∀ p : Bool × (Fin n ⊕ Fin n), (eV1 p).1.2 = p.2 := fun ⟨b, y⟩ => by cases b <;> cases y <;> rfl
    have hs2 : ∀ p : Bool × (Fin n ⊕ Fin n), (eV2 p).1.2 = p.2 := fun ⟨b, y⟩ => by cases b <;> cases y <;> rfl
    simpa [BrauerDiagram.comp, hs1, hs2] using h2
  · have htr1 : BrauerDiagram.loops (BrauerDiagram.comp d₁ d₂) d₃ = loopCount α31' β32' :=
      loopCount_transport eV1 hα_V1 hβ_V1
    have htr2 : BrauerDiagram.loops d₁ (BrauerDiagram.comp d₂ d₃) = loopCount α32' β31' :=
      loopCount_transport eV2 hα_V2 hβ_V2
    have hl12 : loopCount α3 (fun p => β31 (β32 p)) = loopCount α3 β31 + loopCount α31' β32' := h12.2
    have hl21 : loopCount α3 (fun p => β32 (β31 p)) = loopCount α3 β32 + loopCount α32' β31' := h21.2
    rw [hloop31, ← htr1] at hl12; rw [hloop32, ← htr2] at hl21
    have hle : loopCount α3 (fun p => β31 (β32 p)) = loopCount α3 (fun p => β32 (β31 p)) :=
      loopCount_congr_fun hβeq
    omega

structure DiagAlg (R : Type) [CommRing R] (n : ℕ) (_d : R) : Type where
  toFinsupp : BrauerDiagram n →₀ R

namespace DiagAlg

variable (R : Type) [CommRing R] (n : ℕ) (d : R)

lemma ext {a b : DiagAlg R n d} (h : a.toFinsupp = b.toFinsupp) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable def basisElem (x : BrauerDiagram n) : DiagAlg R n d := ⟨Finsupp.single x 1⟩

noncomputable def mulFinsupp (a b : BrauerDiagram n →₀ R) : BrauerDiagram n →₀ R :=
  a.sum fun x r => b.sum fun y s =>
    Finsupp.single (BrauerDiagram.comp x y) (r * s * d ^ BrauerDiagram.loops x y)

lemma mulFinsupp_single (x y : BrauerDiagram n) (r s : R) :
    mulFinsupp R n d (Finsupp.single x r) (Finsupp.single y s) =
      Finsupp.single (BrauerDiagram.comp x y) (r * s * d ^ BrauerDiagram.loops x y) := by
  simp [mulFinsupp]

lemma mulFinsupp_add_left (a₁ a₂ b : BrauerDiagram n →₀ R) :
    mulFinsupp R n d (a₁ + a₂) b = mulFinsupp R n d a₁ b + mulFinsupp R n d a₂ b := by
  unfold mulFinsupp
  rw [Finsupp.sum_add_index']
  · intro x; simp
  · intro x r₁ r₂; rw [← Finsupp.sum_add]; congr 1; funext y s; rw [← Finsupp.single_add]; ring_nf

lemma mulFinsupp_add_right (a b₁ b₂ : BrauerDiagram n →₀ R) :
    mulFinsupp R n d a (b₁ + b₂) = mulFinsupp R n d a b₁ + mulFinsupp R n d a b₂ := by
  unfold mulFinsupp
  rw [← Finsupp.sum_add]; congr 1; funext x r
  rw [Finsupp.sum_add_index']
  · intro y; simp
  · intro y s₁ s₂; rw [← Finsupp.single_add]; ring_nf

lemma mulFinsupp_zero_left (b : BrauerDiagram n →₀ R) : mulFinsupp R n d 0 b = 0 := by simp [mulFinsupp]
lemma mulFinsupp_zero_right (a : BrauerDiagram n →₀ R) : mulFinsupp R n d a 0 = 0 := by simp [mulFinsupp]

lemma mulFinsupp_smul_left (c : R) (a b : BrauerDiagram n →₀ R) :
    mulFinsupp R n d (c • a) b = c • mulFinsupp R n d a b := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add x y hx hy => rw [smul_add, mulFinsupp_add_left, mulFinsupp_add_left, hx, hy, smul_add]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [mulFinsupp_zero_right]
    | add u v hu hv => rw [mulFinsupp_add_right, mulFinsupp_add_right, hu, hv, smul_add]
    | single y s =>
      rw [Finsupp.smul_single, mulFinsupp_single, mulFinsupp_single, Finsupp.smul_single]; congr 1; ring

lemma mulFinsupp_smul_right (c : R) (a b : BrauerDiagram n →₀ R) :
    mulFinsupp R n d a (c • b) = c • mulFinsupp R n d a b := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add x y hx hy => rw [mulFinsupp_add_left, mulFinsupp_add_left, hx, hy, smul_add]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [mulFinsupp_zero_right]
    | add u v hu hv => rw [smul_add, mulFinsupp_add_right, mulFinsupp_add_right, hu, hv, smul_add]
    | single y s =>
      rw [Finsupp.smul_single, mulFinsupp_single, mulFinsupp_single, Finsupp.smul_single]; congr 1; ring

lemma mulFinsupp_assoc (a b c : BrauerDiagram n →₀ R) :
    mulFinsupp R n d (mulFinsupp R n d a b) c = mulFinsupp R n d a (mulFinsupp R n d b c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add x y hx hy => simp [mulFinsupp_add_left, hx, hy]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [mulFinsupp_zero_left, mulFinsupp_zero_right]
    | add u v hu hv => simp [mulFinsupp_add_left, mulFinsupp_add_right, hu, hv]
    | single y s =>
      induction c using Finsupp.induction_linear with
      | zero => simp [mulFinsupp_zero_right]
      | add p q hp hq => simp [mulFinsupp_add_right, hp, hq]
      | single z t =>
        simp only [mulFinsupp_single]
        have ⟨hc, hl⟩ := comp_assoc_and_loops x y z
        rw [hc]; congr 1
        calc r * s * d ^ BrauerDiagram.loops x y * t * d ^ BrauerDiagram.loops (BrauerDiagram.comp x y) z
            = r * s * t * d ^ (BrauerDiagram.loops x y + BrauerDiagram.loops (BrauerDiagram.comp x y) z) := by rw [pow_add]; ring
          _ = r * s * t * d ^ (BrauerDiagram.loops y z + BrauerDiagram.loops x (BrauerDiagram.comp y z)) := by rw [hl]
          _ = r * (s * t * d ^ BrauerDiagram.loops y z) * d ^ BrauerDiagram.loops x (BrauerDiagram.comp y z) := by rw [pow_add]; ring

lemma mulFinsupp_one_left (a : BrauerDiagram n →₀ R) :
    mulFinsupp R n d (Finsupp.single (BrauerDiagram.id n) 1) a = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_right]
  | add x y hx hy => rw [mulFinsupp_add_right, hx, hy]
  | single x r =>
    rw [mulFinsupp_single]; have ⟨hc, hl⟩ := id_comp_and_loops x; rw [hc, hl]; simp

lemma mulFinsupp_one_right (a : BrauerDiagram n →₀ R) :
    mulFinsupp R n d a (Finsupp.single (BrauerDiagram.id n) 1) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add x y hx hy => rw [mulFinsupp_add_left, hx, hy]
  | single x r =>
    rw [mulFinsupp_single]; have ⟨hc, hl⟩ := comp_id_and_loops x; rw [hc, hl]; simp

noncomputable instance instAddCommGroup : AddCommGroup (DiagAlg R n d) where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toFinsupp⟩
  sub a b := ⟨a.toFinsupp - b.toFinsupp⟩
  nsmul k a := ⟨k • a.toFinsupp⟩
  zsmul k a := ⟨k • a.toFinsupp⟩
  add_assoc _ _ _ := ext R n d (add_assoc _ _ _)
  zero_add _ := ext R n d (zero_add _)
  add_zero _ := ext R n d (add_zero _)
  add_comm _ _ := ext R n d (add_comm _ _)
  neg_add_cancel _ := ext R n d (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext R n d (sub_eq_add_neg _ _)
  nsmul_zero _ := ext R n d (zero_nsmul _)
  nsmul_succ _ _ := ext R n d (succ_nsmul _ _)
  zsmul_zero' _ := ext R n d (zero_zsmul _)
  zsmul_succ' k a := ext R n d (by change ((k.succ : ℤ) • a.toFinsupp) = _; rw [Nat.cast_succ, add_smul, one_smul]; rfl)
  zsmul_neg' k a := ext R n d (by change (Int.negSucc k • a.toFinsupp) = _; rw [Int.negSucc_eq, neg_smul, Nat.cast_succ]; rfl)

noncomputable instance instRing : Ring (DiagAlg R n d) where
  mul a b := ⟨mulFinsupp R n d a.toFinsupp b.toFinsupp⟩
  one := basisElem R n d (BrauerDiagram.id n)
  mul_assoc a b c := ext R n d (mulFinsupp_assoc R n d a.toFinsupp b.toFinsupp c.toFinsupp)
  one_mul a := ext R n d (mulFinsupp_one_left R n d a.toFinsupp)
  mul_one a := ext R n d (mulFinsupp_one_right R n d a.toFinsupp)
  left_distrib a b c := ext R n d (mulFinsupp_add_right R n d a.toFinsupp b.toFinsupp c.toFinsupp)
  right_distrib a b c := ext R n d (mulFinsupp_add_left R n d a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_mul a := ext R n d (mulFinsupp_zero_left R n d a.toFinsupp)
  mul_zero a := ext R n d (mulFinsupp_zero_right R n d a.toFinsupp)

noncomputable instance instModule : Module R (DiagAlg R n d) where
  smul c a := ⟨c • a.toFinsupp⟩
  one_smul a := ext R n d (one_smul R a.toFinsupp)
  mul_smul c₁ c₂ a := ext R n d (mul_smul c₁ c₂ a.toFinsupp)
  smul_zero c := ext R n d (smul_zero c)
  smul_add c a b := ext R n d (smul_add c a.toFinsupp b.toFinsupp)
  add_smul c₁ c₂ a := ext R n d (add_smul c₁ c₂ a.toFinsupp)
  zero_smul a := ext R n d (zero_smul R a.toFinsupp)

noncomputable instance instAlgebra : Algebra R (DiagAlg R n d) :=
  Algebra.ofModule (fun c a b => ext R n d (mulFinsupp_smul_left R n d c a.toFinsupp b.toFinsupp))
    (fun c a b => ext R n d (mulFinsupp_smul_right R n d c a.toFinsupp b.toFinsupp))

lemma basisElem_mul (x y : BrauerDiagram n) :
    basisElem R n d x * basisElem R n d y =
      d ^ BrauerDiagram.loops x y • basisElem R n d (BrauerDiagram.comp x y) := by
  apply ext
  change mulFinsupp R n d (Finsupp.single x 1) (Finsupp.single y 1) =
    d ^ BrauerDiagram.loops x y • Finsupp.single (BrauerDiagram.comp x y) 1
  rw [mulFinsupp_single, Finsupp.smul_single]; simp

end DiagAlg

lemma ofDiagram_id (R : Type) [CommRing R] (n : ℕ) (d : R) :
    BrauerAlgebra.ofDiagram R n d (BrauerDiagram.id n) = 1 := by
  simpa [BrauerAlgebra.ofDiagram] using RingQuot.mkAlgHom_rel R (DiagramRel.one (R := R) (n := n) (d := d))

lemma ofDiagram_mul (R : Type) [CommRing R] (n : ℕ) (d : R) (x y : BrauerDiagram n) :
    BrauerAlgebra.ofDiagram R n d x * BrauerAlgebra.ofDiagram R n d y =
      d ^ BrauerDiagram.loops x y • BrauerAlgebra.ofDiagram R n d (BrauerDiagram.comp x y) := by
  simpa [BrauerAlgebra.ofDiagram, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel R (DiagramRel.mul (R := R) (n := n) (d := d) x y)

noncomputable def brauerAlgEquiv (R : Type) [CommRing R] (n : ℕ) (d : R) :
    BrauerAlgebra R n d ≃ₐ[R] DiagAlg R n d := by
  let toFun : BrauerAlgebra R n d →ₐ[R] DiagAlg R n d :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (DiagAlg.basisElem R n d), by
      intro x y h; cases h with
      | one => simp; rfl
      | mul a b => simp [DiagAlg.basisElem_mul]⟩
  let invLin : (BrauerDiagram n →₀ R) →ₗ[R] BrauerAlgebra R n d :=
    Finsupp.linearCombination R (BrauerAlgebra.ofDiagram R n d)
  let invFun : DiagAlg R n d → BrauerAlgebra R n d := fun a => invLin a.toFinsupp
  have hleft : Function.LeftInverse invFun toFun := by
    have hmul : ∀ a b : DiagAlg R n d, invFun (a * b) = invFun a * invFun b := by
      intro ⟨a⟩ ⟨b⟩
      change invLin (DiagAlg.mulFinsupp R n d a b) = invLin a * invLin b
      induction a using Finsupp.induction_linear with
      | zero => simp [DiagAlg.mulFinsupp_zero_left]
      | add x y hx hy => simp [DiagAlg.mulFinsupp_add_left, map_add, add_mul, hx, hy]
      | single x r =>
        induction b using Finsupp.induction_linear with
        | zero => simp [DiagAlg.mulFinsupp_zero_right]
        | add u v hu hv => simp [DiagAlg.mulFinsupp_add_right, map_add, mul_add, hu, hv]
        | single y s =>
          simp only [DiagAlg.mulFinsupp_single, invLin, Finsupp.linearCombination_single]
          rw [smul_mul_smul_comm, ofDiagram_mul, smul_smul]
    have hone : invFun 1 = 1 := by
      change invLin (Finsupp.single (BrauerDiagram.id n) 1) = 1
      simp [invLin, ofDiagram_id]
    let invAlg : DiagAlg R n d →ₐ[R] BrauerAlgebra R n d :=
      { toFun := invFun
        map_one' := hone
        map_mul' := hmul
        map_zero' := by change invLin 0 = 0; simp
        map_add' := fun a b => by
          change invLin (a.toFinsupp + b.toFinsupp) = invLin a.toFinsupp + invLin b.toFinsupp
          exact map_add invLin _ _
        commutes' := fun r => by
          change invLin (r • Finsupp.single (BrauerDiagram.id n) 1) = algebraMap R _ r
          simp [invLin, ofDiagram_id, Algebra.algebraMap_eq_smul_one] }
    have hcomp : invAlg.comp toFun = AlgHom.id R (BrauerAlgebra R n d) := by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext; funext x
      simp [invAlg, invFun, invLin, toFun, BrauerAlgebra.ofDiagram, DiagAlg.basisElem]
    intro a; exact AlgHom.congr_fun hcomp a
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨a⟩
    apply DiagAlg.ext
    induction a using Finsupp.induction_linear with
    | zero =>
      change (toFun (invLin 0)).toFinsupp = 0
      simp; rfl
    | add x y hx hy =>
      change (toFun (invLin (x + y))).toFinsupp = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    | single x r =>
      change (toFun (invLin (Finsupp.single x r))).toFinsupp = Finsupp.single x r
      simp only [invLin, Finsupp.linearCombination_single, map_smul, toFun, BrauerAlgebra.ofDiagram,
        RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, DiagAlg.basisElem]
      change r • Finsupp.single x (1 : R) = Finsupp.single x r
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact AlgEquiv.ofAlgHom toFun
    { toFun := invFun
      map_one' := by
        change invLin (Finsupp.single (BrauerDiagram.id n) 1) = 1
        simp [invLin, ofDiagram_id]
      map_mul' := by
        intro a b
        have h1 : toFun (invFun (a * b)) = a * b := hright (a * b)
        have h2 : toFun (invFun a * invFun b) = a * b := by rw [map_mul, hright, hright]
        exact hleft.injective (h1.trans h2.symm)
      map_zero' := by change invLin 0 = 0; simp
      map_add' := fun a b => by
        change invLin (a.toFinsupp + b.toFinsupp) = invLin a.toFinsupp + invLin b.toFinsupp
        exact map_add invLin _ _
      commutes' := fun r => by
        change invLin (r • Finsupp.single (BrauerDiagram.id n) 1) = algebraMap R _ r
        simp [invLin, ofDiagram_id, Algebra.algebraMap_eq_smul_one] }
    (AlgHom.ext hright) (AlgHom.ext hleft)

noncomputable def diagLinearEquiv (R : Type) [CommRing R] (n : ℕ) (d : R) :
    BrauerAlgebra R n d ≃ₗ[R] (BrauerDiagram n →₀ R) :=
  (brauerAlgEquiv R n d).toLinearEquiv.trans
    { toFun := DiagAlg.toFinsupp
      invFun := DiagAlg.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma diagLinearEquiv_ofDiagram (R : Type) [CommRing R] (n : ℕ) (d : R) (x : BrauerDiagram n) :
    diagLinearEquiv R n d (BrauerAlgebra.ofDiagram R n d x) = Finsupp.single x 1 := by
  simp [diagLinearEquiv, brauerAlgEquiv, BrauerAlgebra.ofDiagram, DiagAlg.basisElem]

end DiagramModel

section Part3

theorem proof_part3 (R : Type) [CommRing R] (n : ℕ) :
    ∃ (Δ : ∀ t : R, BrauerAlgebra R n t →ₐ[R] (BrauerAlgebra R n t ⊗[R] BrauerAlgebra R n 1))
      (ε : BrauerAlgebra R n 1 →ₐ[R] R),
      (∀ t (x : BrauerDiagram n),
        Δ t (BrauerAlgebra.ofDiagram R n t x) =
          BrauerAlgebra.ofDiagram R n t x ⊗ₜ[R] BrauerAlgebra.ofDiagram R n 1 x) ∧
      (∀ x : BrauerDiagram n, ε (BrauerAlgebra.ofDiagram R n 1 x) = 1) ∧
      IsBialgebra (Δ 1) ε ∧
      (∀ t, ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
          (Algebra.TensorProduct.map (Δ t) (AlgHom.id R _))).comp (Δ t) =
        (Algebra.TensorProduct.map (AlgHom.id R _) (Δ 1)).comp (Δ t)) ∧
      (∀ t, ((Algebra.TensorProduct.rid R R _).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id R _) ε)).comp (Δ t) = AlgHom.id R _) := by
  let Δ : ∀ t : R, BrauerAlgebra R n t →ₐ[R] (BrauerAlgebra R n t ⊗[R] BrauerAlgebra R n 1) :=
    fun t => RingQuot.liftAlgHom R
      ⟨FreeAlgebra.lift R (fun x => BrauerAlgebra.ofDiagram R n t x ⊗ₜ[R] BrauerAlgebra.ofDiagram R n 1 x), by
      intro a b h; cases h with
      | one => simp [ofDiagram_id]; rfl
      | mul x y =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Algebra.TensorProduct.tmul_mul_tmul,
          ofDiagram_mul, one_pow, one_smul, TensorProduct.smul_tmul']⟩
  let ε : BrauerAlgebra R n 1 →ₐ[R] R :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (fun _ => (1 : R)), by
      intro a b h; cases h with
      | one => simp
      | mul x y => simp⟩
  have hΔ : ∀ t x, Δ t (BrauerAlgebra.ofDiagram R n t x) =
      BrauerAlgebra.ofDiagram R n t x ⊗ₜ[R] BrauerAlgebra.ofDiagram R n 1 x := by
    intro t x; simp [Δ, BrauerAlgebra.ofDiagram]
  have hε : ∀ x, ε (BrauerAlgebra.ofDiagram R n 1 x) = 1 := by
    intro x; simp [ε, BrauerAlgebra.ofDiagram]
  have hcoassoc : ∀ t, ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
      (Algebra.TensorProduct.map (Δ t) (AlgHom.id R _))).comp (Δ t) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (Δ 1)).comp (Δ t) := by
    intro t
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext x
    change (Algebra.TensorProduct.assoc R R R _ _ _)
      ((Algebra.TensorProduct.map (Δ t) (AlgHom.id R _)) (Δ t (BrauerAlgebra.ofDiagram R n t x))) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (Δ 1)) (Δ t (BrauerAlgebra.ofDiagram R n t x))
    simp [hΔ]
  have hrid : ∀ t, ((Algebra.TensorProduct.rid R R _).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R _) ε)).comp (Δ t) = AlgHom.id R _ := by
    intro t
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext x
    change (Algebra.TensorProduct.rid R R _)
      ((Algebra.TensorProduct.map (AlgHom.id R _) ε) (Δ t (BrauerAlgebra.ofDiagram R n t x))) =
      BrauerAlgebra.ofDiagram R n t x
    simp [hΔ, hε]
  have hlid : ((Algebra.TensorProduct.lid R _).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id R _))).comp (Δ 1) = AlgHom.id R _ := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext x
    change (Algebra.TensorProduct.lid R _)
      ((Algebra.TensorProduct.map ε (AlgHom.id R _)) (Δ 1 (BrauerAlgebra.ofDiagram R n 1 x))) =
      BrauerAlgebra.ofDiagram R n 1 x
    simp [hΔ, hε]
  exact ⟨Δ, ε, hΔ, hε, ⟨hcoassoc 1, hlid, hrid 1⟩, hcoassoc, hrid⟩

end Part3

section PermDiagrams

def permDiagram {n : ℕ} (σ : Equiv.Perm (Fin n)) : BrauerDiagram n where
  toFun
    | Sum.inl i => Sum.inr (σ⁻¹ i)
    | Sum.inr j => Sum.inl (σ j)
  invol := fun x => by cases x <;> simp
  no_fixed := fun x => by cases x <;> simp

lemma permDiagram_one (n : ℕ) : permDiagram (1 : Equiv.Perm (Fin n)) = BrauerDiagram.id n := by
  apply BrauerDiagram_ext; funext x; cases x <;> rfl

lemma permDiagram_injective {n : ℕ} : Function.Injective (@permDiagram n) := by
  intro σ τ h
  apply Equiv.ext; intro j
  have := congrArg (fun d => d.toFun (Sum.inr j)) h
  exact Sum.inl.inj this

lemma permDiagram_comp_and_loops {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    BrauerDiagram.comp (permDiagram σ) (permDiagram τ) = permDiagram (σ * τ) ∧
    BrauerDiagram.loops (permDiagram σ) (permDiagram τ) = 0 := by
  constructor
  · apply BrauerDiagram_ext; funext x
    apply comp_toFun_eq _ _ x ((permDiagram (σ * τ)).toFun x) ((permDiagram (σ * τ)).no_fixed x)
    cases x with
    | inl i =>
      change equivRel (α₂ (permDiagram σ) (permDiagram τ)) β₂ (false, Sum.inl i) (true, Sum.inr (τ⁻¹ (σ⁻¹ i)))
      exact Relation.EqvGen.trans _ (false, Sum.inr (σ⁻¹ i)) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.trans _ (true, Sum.inl (σ⁻¹ i)) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    | inr j =>
      change equivRel (α₂ (permDiagram σ) (permDiagram τ)) β₂ (true, Sum.inr j) (false, Sum.inl (σ (τ j)))
      exact Relation.EqvGen.trans _ (true, Sum.inl (τ j)) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.trans _ (false, Sum.inr (τ j)) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  · apply loops_eq_zero_of_all_reach_ext
    rintro ⟨b, x⟩
    cases b with
    | false =>
      cases x with
      | inl i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
      | inr i => exact ⟨(false, Sum.inl (σ i)), Relation.EqvGen.rel _ _ (Or.inl rfl), rfl⟩
    | true =>
      cases x with
      | inl i => exact ⟨(true, Sum.inr (τ⁻¹ i)), Relation.EqvGen.rel _ _ (Or.inl rfl), rfl⟩
      | inr i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩

lemma comp_perm_left_and_loops {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : BrauerDiagram n) :
    (∀ i, (BrauerDiagram.comp (permDiagram σ) d).toFun (Sum.inl i) =
      match d.toFun (Sum.inl (σ⁻¹ i)) with
      | Sum.inl j => Sum.inl (σ j)
      | Sum.inr j => Sum.inr j) ∧
    (∀ i, (BrauerDiagram.comp (permDiagram σ) d).toFun (Sum.inr i) =
      match d.toFun (Sum.inr i) with
      | Sum.inl j => Sum.inl (σ j)
      | Sum.inr j => Sum.inr j) ∧
    BrauerDiagram.loops (permDiagram σ) d = 0 := by
  have htop : ∀ i, (BrauerDiagram.comp (permDiagram σ) d).toFun (Sum.inl i) =
      match d.toFun (Sum.inl (σ⁻¹ i)) with
      | Sum.inl j => Sum.inl (σ j)
      | Sum.inr j => Sum.inr j := by
    intro i
    have h13 : equivRel (α₂ (permDiagram σ) d) β₂ (false, Sum.inl i) (true, d.toFun (Sum.inl (σ⁻¹ i))) :=
      Relation.EqvGen.trans _ (false, Sum.inr (σ⁻¹ i)) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.trans _ (true, Sum.inl (σ⁻¹ i)) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    cases hd : d.toFun (Sum.inl (σ⁻¹ i)) with
    | inl j =>
      rw [hd] at h13
      have hne : (Sum.inl (σ j) : Fin n ⊕ Fin n) ≠ Sum.inl i := by
        intro h; have h1 : σ j = i := Sum.inl.inj h
        have h2 : j = σ⁻¹ i := by rw [← h1]; simp
        exact d.no_fixed (Sum.inl (σ⁻¹ i)) (by rw [hd, h2])
      exact comp_toFun_eq _ _ (Sum.inl i) (Sum.inl (σ j)) hne
        (Relation.EqvGen.trans _ _ _ h13
          (Relation.EqvGen.trans _ (false, Sum.inr j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl))))
    | inr j =>
      rw [hd] at h13
      exact comp_toFun_eq _ _ (Sum.inl i) (Sum.inr j) (by simp) h13
  have hbot : ∀ i, (BrauerDiagram.comp (permDiagram σ) d).toFun (Sum.inr i) =
      match d.toFun (Sum.inr i) with
      | Sum.inl j => Sum.inl (σ j)
      | Sum.inr j => Sum.inr j := by
    intro i
    have h1 : equivRel (α₂ (permDiagram σ) d) β₂ (true, Sum.inr i) (true, d.toFun (Sum.inr i)) :=
      Relation.EqvGen.rel _ _ (Or.inl rfl)
    cases hd : d.toFun (Sum.inr i) with
    | inl j =>
      rw [hd] at h1
      exact comp_toFun_eq _ _ (Sum.inr i) (Sum.inl (σ j)) (by simp)
        (Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ (false, Sum.inr j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl))))
    | inr j =>
      rw [hd] at h1
      have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := by
        intro h; exact d.no_fixed (Sum.inr i) (by rw [hd, h])
      exact comp_toFun_eq _ _ (Sum.inr i) (Sum.inr j) hne h1
  refine ⟨htop, hbot, ?_⟩
  apply loops_eq_zero_of_all_reach_ext
  rintro ⟨b, x⟩
  cases b with
  | false =>
    cases x with
    | inl i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
    | inr i => exact ⟨(false, Sum.inl (σ i)), Relation.EqvGen.rel _ _ (Or.inl rfl), rfl⟩
  | true =>
    cases x with
    | inl i =>
      exact ⟨(false, Sum.inl (σ i)),
        Relation.EqvGen.trans _ (false, Sum.inr i) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)), rfl⟩
    | inr i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩

lemma comp_perm_right_and_loops {n : ℕ} (d : BrauerDiagram n) (σ : Equiv.Perm (Fin n)) :
    (∀ i, (BrauerDiagram.comp d (permDiagram σ)).toFun (Sum.inl i) =
      match d.toFun (Sum.inl i) with
      | Sum.inl j => Sum.inl j
      | Sum.inr j => Sum.inr (σ⁻¹ j)) ∧
    (∀ i, (BrauerDiagram.comp d (permDiagram σ)).toFun (Sum.inr i) =
      match d.toFun (Sum.inr (σ i)) with
      | Sum.inl j => Sum.inl j
      | Sum.inr j => Sum.inr (σ⁻¹ j)) ∧
    BrauerDiagram.loops d (permDiagram σ) = 0 := by
  have htop : ∀ i, (BrauerDiagram.comp d (permDiagram σ)).toFun (Sum.inl i) =
      match d.toFun (Sum.inl i) with
      | Sum.inl j => Sum.inl j
      | Sum.inr j => Sum.inr (σ⁻¹ j) := by
    intro i
    have h1 : equivRel (α₂ d (permDiagram σ)) β₂ (false, Sum.inl i) (false, d.toFun (Sum.inl i)) :=
      Relation.EqvGen.rel _ _ (Or.inl rfl)
    cases hd : d.toFun (Sum.inl i) with
    | inl j =>
      rw [hd] at h1
      have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := by
        intro h; exact d.no_fixed (Sum.inl i) (by rw [hd, h])
      exact comp_toFun_eq _ _ (Sum.inl i) (Sum.inl j) hne h1
    | inr j =>
      rw [hd] at h1
      exact comp_toFun_eq _ _ (Sum.inl i) (Sum.inr (σ⁻¹ j)) (by simp)
        (Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ (true, Sum.inl j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl))))
  have hbot : ∀ i, (BrauerDiagram.comp d (permDiagram σ)).toFun (Sum.inr i) =
      match d.toFun (Sum.inr (σ i)) with
      | Sum.inl j => Sum.inl j
      | Sum.inr j => Sum.inr (σ⁻¹ j) := by
    intro i
    have h13 : equivRel (α₂ d (permDiagram σ)) β₂ (true, Sum.inr i) (false, d.toFun (Sum.inr (σ i))) :=
      Relation.EqvGen.trans _ (true, Sum.inl (σ i)) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.trans _ (false, Sum.inr (σ i)) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    cases hd : d.toFun (Sum.inr (σ i)) with
    | inl j =>
      rw [hd] at h13
      exact comp_toFun_eq _ _ (Sum.inr i) (Sum.inl j) (by simp) h13
    | inr j =>
      rw [hd] at h13
      have hne : (Sum.inr (σ⁻¹ j) : Fin n ⊕ Fin n) ≠ Sum.inr i := by
        intro h; have h1 : σ⁻¹ j = i := Sum.inr.inj h
        have h2 : j = σ i := by rw [← h1]; simp
        exact d.no_fixed (Sum.inr (σ i)) (by rw [hd, h2])
      exact comp_toFun_eq _ _ (Sum.inr i) (Sum.inr (σ⁻¹ j)) hne
        (Relation.EqvGen.trans _ _ _ h13
          (Relation.EqvGen.trans _ (true, Sum.inl j) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.rel _ _ (Or.inl rfl))))
  refine ⟨htop, hbot, ?_⟩
  apply loops_eq_zero_of_all_reach_ext
  rintro ⟨b, x⟩
  cases b with
  | false =>
    cases x with
    | inl i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
    | inr i =>
      exact ⟨(true, Sum.inr (σ⁻¹ i)),
        Relation.EqvGen.trans _ (true, Sum.inl i) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)), rfl⟩
  | true =>
    cases x with
    | inl i => exact ⟨(true, Sum.inr (σ⁻¹ i)), Relation.EqvGen.rel _ _ (Or.inl rfl), rfl⟩
    | inr i => exact ⟨_, Relation.EqvGen.refl _, rfl⟩

lemma isPerm_or_cups_caps {n : ℕ} (d : BrauerDiagram n) :
    (∃ σ : Equiv.Perm (Fin n), d = permDiagram σ) ∨
    ((∃ i j : Fin n, i ≠ j ∧ d.toFun (Sum.inl i) = Sum.inl j) ∧
     (∃ i j : Fin n, i ≠ j ∧ d.toFun (Sum.inr i) = Sum.inr j)) := by
  by_cases htop : ∀ i : Fin n, ∃ j : Fin n, d.toFun (Sum.inl i) = Sum.inr j
  · left
    choose f hf using htop
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      have h1 : d.toFun (Sum.inl i₁) = d.toFun (Sum.inl i₂) := by rw [hf, hf, h]
      have h2 := congrArg d.toFun h1
      rw [d.invol, d.invol] at h2
      exact Sum.inl.inj h2
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    let σ : Equiv.Perm (Fin n) := (Equiv.ofBijective f hf_bij).symm
    refine ⟨σ, BrauerDiagram_ext (funext fun x => ?_)⟩
    cases x with
    | inl i =>
      change d.toFun (Sum.inl i) = Sum.inr (σ⁻¹ i)
      rw [hf]; rfl
    | inr j =>
      change d.toFun (Sum.inr j) = Sum.inl (σ j)
      have hfj : f (σ j) = j := (Equiv.ofBijective f hf_bij).apply_symm_apply j
      have := congrArg d.toFun (hf (σ j))
      rw [d.invol, hfj] at this
      exact this.symm
  · right
    push_neg at htop
    rcases htop with ⟨i, hi⟩
    have hcup : ∃ i j : Fin n, i ≠ j ∧ d.toFun (Sum.inl i) = Sum.inl j := by
      cases hd : d.toFun (Sum.inl i) with
      | inl j =>
        refine ⟨i, j, ?_, hd⟩
        intro heq; subst heq; exact d.no_fixed (Sum.inl i) hd
      | inr j => exact absurd hd (hi j)
    refine ⟨hcup, ?_⟩
    by_contra hnocap
    push_neg at hnocap
    have hbot : ∀ i' : Fin n, ∃ j' : Fin n, d.toFun (Sum.inr i') = Sum.inl j' := by
      intro i'
      cases hd : d.toFun (Sum.inr i') with
      | inl j' => exact ⟨j', rfl⟩
      | inr j' =>
        have hne : i' ≠ j' := fun heq => d.no_fixed (Sum.inr i') (by rw [hd, heq])
        exact absurd hd (hnocap i' j' hne)
    choose g hg using hbot
    have hg_inj : Function.Injective g := by
      intro a b h
      have h1 : d.toFun (Sum.inr a) = d.toFun (Sum.inr b) := by rw [hg, hg, h]
      have h2 := congrArg d.toFun h1
      rw [d.invol, d.invol] at h2
      exact Sum.inr.inj h2
    have hg_surj : Function.Surjective g := (Finite.injective_iff_surjective).mp hg_inj
    rcases hcup with ⟨u, v, _, huv⟩
    rcases hg_surj u with ⟨w, hw⟩
    have := congrArg d.toFun (hg w)
    rw [d.invol, hw, huv] at this
    exact Sum.inr_ne_inl this

lemma comp_swap_top_cup {n : ℕ} (d : BrauerDiagram n) {i j : Fin n} (hij : i ≠ j)
    (hcup : d.toFun (Sum.inl i) = Sum.inl j) :
    BrauerDiagram.comp (permDiagram (Equiv.swap i j)) d = d ∧
    BrauerDiagram.loops (permDiagram (Equiv.swap i j)) d = 0 := by
  have hcup' : d.toFun (Sum.inl j) = Sum.inl i := by rw [← hcup, d.invol]
  have ⟨htop, hbot, hloops⟩ := comp_perm_left_and_loops (Equiv.swap i j) d
  refine ⟨BrauerDiagram_ext (funext fun x => ?_), hloops⟩
  cases x with
  | inl k =>
    rw [htop k]
    by_cases hki : k = i
    · subst hki; simp [Equiv.swap_apply_left, hcup', hcup]
    · by_cases hkj : k = j
      · subst hkj; simp [Equiv.swap_apply_right, hcup, hcup']
      · rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hki hkj]
        cases hd : d.toFun (Sum.inl k) with
        | inl m =>
          have hmi : m ≠ i := fun h => hkj (by
            have := congrArg d.toFun hd; rw [d.invol, h, hcup] at this; exact Sum.inl.inj this)
          have hmj : m ≠ j := fun h => hki (by
            have := congrArg d.toFun hd; rw [d.invol, h, hcup'] at this; exact Sum.inl.inj this)
          simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
        | inr m => rfl
  | inr k =>
    rw [hbot k]
    cases hd : d.toFun (Sum.inr k) with
    | inl m =>
      have hmi : m ≠ i := fun h => by
        have := congrArg d.toFun hd; rw [d.invol, h, hcup] at this; exact Sum.inr_ne_inl this
      have hmj : m ≠ j := fun h => by
        have := congrArg d.toFun hd; rw [d.invol, h, hcup'] at this; exact Sum.inr_ne_inl this
      simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
    | inr m => rfl

lemma comp_swap_bot_cap {n : ℕ} (d : BrauerDiagram n) {i j : Fin n} (hij : i ≠ j)
    (hcap : d.toFun (Sum.inr i) = Sum.inr j) :
    BrauerDiagram.comp d (permDiagram (Equiv.swap i j)) = d ∧
    BrauerDiagram.loops d (permDiagram (Equiv.swap i j)) = 0 := by
  have hcap' : d.toFun (Sum.inr j) = Sum.inr i := by rw [← hcap, d.invol]
  have ⟨htop, hbot, hloops⟩ := comp_perm_right_and_loops d (Equiv.swap i j)
  refine ⟨BrauerDiagram_ext (funext fun x => ?_), hloops⟩
  cases x with
  | inl k =>
    rw [htop k]
    cases hd : d.toFun (Sum.inl k) with
    | inl m => rfl
    | inr m =>
      have hmi : m ≠ i := fun h => by
        have := congrArg d.toFun hd; rw [d.invol, h, hcap] at this; exact Sum.inl_ne_inr this
      have hmj : m ≠ j := fun h => by
        have := congrArg d.toFun hd; rw [d.invol, h, hcap'] at this; exact Sum.inl_ne_inr this
      simp [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hmi hmj]
  | inr k =>
    rw [hbot k]
    by_cases hki : k = i
    · subst hki; simp [Equiv.swap_apply_left, hcap', hcap]
    · by_cases hkj : k = j
      · subst hkj; simp [Equiv.swap_apply_right, hcap, hcap']
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        cases hd : d.toFun (Sum.inr k) with
        | inl m => rfl
        | inr m =>
          have hmi : m ≠ i := fun h => hkj (by
            have := congrArg d.toFun hd; rw [d.invol, h, hcap] at this; exact Sum.inr.inj this)
          have hmj : m ≠ j := fun h => hki (by
            have := congrArg d.toFun hd; rw [d.invol, h, hcap'] at this; exact Sum.inr.inj this)
          simp [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hmi hmj]

lemma comp_preserves_top_cup {n : ℕ} (d₁ d₂ : BrauerDiagram n) {i j : Fin n} (hij : i ≠ j)
    (hcup : d₁.toFun (Sum.inl i) = Sum.inl j) :
    (BrauerDiagram.comp d₁ d₂).toFun (Sum.inl i) = Sum.inl j := by
  apply comp_toFun_eq _ _ (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h).symm)
  exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hcup]))

lemma comp_preserves_bot_cap {n : ℕ} (d₁ d₂ : BrauerDiagram n) {i j : Fin n} (hij : i ≠ j)
    (hcap : d₂.toFun (Sum.inr i) = Sum.inr j) :
    (BrauerDiagram.comp d₁ d₂).toFun (Sum.inr i) = Sum.inr j := by
  apply comp_toFun_eq _ _ (Sum.inr i) (Sum.inr j) (fun h => hij (Sum.inr.inj h).symm)
  exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hcap]))

noncomputable def signChar (R : Type) [CommRing R] (n : ℕ) (d : R) :
    BrauerAlgebra R n d →ₐ[R] R := by
  classical
  let f : BrauerDiagram n → R := fun x =>
    if h : ∃ σ : Equiv.Perm (Fin n), x = permDiagram σ then
      (Equiv.Perm.sign h.choose : ℤ)
    else 0
  have hf_perm : ∀ σ : Equiv.Perm (Fin n), f (permDiagram σ) = (Equiv.Perm.sign σ : ℤ) := by
    intro σ
    have hex : ∃ τ : Equiv.Perm (Fin n), permDiagram σ = permDiagram τ := ⟨σ, rfl⟩
    simp only [f, dif_pos hex]
    have heq : hex.choose = σ := permDiagram_injective hex.choose_spec.symm
    rw [heq]
  have hf_nonperm : ∀ x : BrauerDiagram n, (¬ ∃ σ, x = permDiagram σ) → f x = 0 := by
    intro x hx; simp [f, dif_neg hx]
  refine RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, ?_⟩
  intro a b h; cases h with
  | one =>
    simp only [FreeAlgebra.lift_ι_apply, map_one]
    rw [← permDiagram_one n, hf_perm]
    simp
  | mul x y =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    rcases isPerm_or_cups_caps x with ⟨σ, rfl⟩ | ⟨⟨i, j, hij, hcup⟩, _⟩
    · rcases isPerm_or_cups_caps y with ⟨τ, rfl⟩ | ⟨_, ⟨i, j, hij, hcap⟩⟩
      · have ⟨hc, hl⟩ := permDiagram_comp_and_loops σ τ
        rw [hc, hl, hf_perm, hf_perm, hf_perm, pow_zero, one_smul, map_mul]
        push_cast; rfl
      · have hy : ¬ ∃ τ, y = permDiagram τ := by
          rintro ⟨τ, rfl⟩; simp [permDiagram] at hcap
        have hxy : ¬ ∃ τ, BrauerDiagram.comp (permDiagram σ) y = permDiagram τ := by
          rintro ⟨τ, hτ⟩
          have := comp_preserves_bot_cap (permDiagram σ) y hij hcap
          rw [hτ] at this; simp [permDiagram] at this
        rw [hf_nonperm y hy, hf_nonperm _ hxy, mul_zero, smul_zero]
    · have hx : ¬ ∃ σ, x = permDiagram σ := by
        rintro ⟨σ, rfl⟩; simp [permDiagram] at hcup
      have hxy : ¬ ∃ τ, BrauerDiagram.comp x y = permDiagram τ := by
        rintro ⟨τ, hτ⟩
        have := comp_preserves_top_cup x y hij hcup
        rw [hτ] at this; simp [permDiagram] at this
      rw [hf_nonperm x hx, hf_nonperm _ hxy, zero_mul, smul_zero]

lemma signChar_perm (R : Type) [CommRing R] (n : ℕ) (d : R) (σ : Equiv.Perm (Fin n)) :
    signChar R n d (BrauerAlgebra.ofDiagram R n d (permDiagram σ)) = (Equiv.Perm.sign σ : ℤ) := by
  classical
  simp only [signChar, BrauerAlgebra.ofDiagram, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  have hex : ∃ τ : Equiv.Perm (Fin n), permDiagram σ = permDiagram τ := ⟨σ, rfl⟩
  rw [dif_pos hex]
  have heq : hex.choose = σ := permDiagram_injective hex.choose_spec.symm
  rw [heq]

lemma signChar_nonperm (R : Type) [CommRing R] (n : ℕ) (d : R) (x : BrauerDiagram n)
    (hx : ¬ ∃ σ : Equiv.Perm (Fin n), x = permDiagram σ) :
    signChar R n d (BrauerAlgebra.ofDiagram R n d x) = 0 := by
  classical
  simp only [signChar, BrauerAlgebra.ofDiagram, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, dif_neg hx]

end PermDiagrams

section Part2

lemma isBialgebra_of_central_idempotent {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (p : A) (ε : A →ₐ[R] R)
    (hp_left : ∀ a : A, p * a = ε a • p)
    (hp_right : ∀ a : A, a * p = ε a • p)
    (hεp : ε p = 1) :
    ∃ Δ : A →ₐ[R] A ⊗[R] A, IsBialgebra Δ ε := by
  have hp2 : p * p = p := by rw [hp_left p, hεp, one_smul]
  set q : A := 1 - p
  have hpq : p * q = 0 := by simp [q, mul_sub, hp2]
  have hqp : q * p = 0 := by simp [q, sub_mul, hp2]
  have hq2 : q * q = q := by simp [q, sub_mul, mul_sub, hp2]
  have hq_comm : ∀ a : A, q * a = a * q := by
    intro a; simp [q, sub_mul, mul_sub, hp_left a, hp_right a]
  have hεq : ε q = 0 := by simp [q, hεp]
  have hp_add_q : p + q = 1 := by simp [q]
  let f : A → A ⊗[R] A := fun a =>
    ε a • (p ⊗ₜ[R] p) + p ⊗ₜ[R] (q * a) + (q * a) ⊗ₜ[R] (1 : A)
  have hf_one : f 1 = 1 := by
    dsimp only [f]
    rw [map_one, one_smul, mul_one, ← TensorProduct.tmul_add, hp_add_q, ← TensorProduct.add_tmul,
      hp_add_q]
    rfl
  have hf_mul : ∀ a b : A, f (a * b) = f a * f b := by
    intro a b
    have ht1 : (ε a • (p ⊗ₜ[R] p)) * (ε b • (p ⊗ₜ[R] p)) = ε (a * b) • (p ⊗ₜ[R] p) := by
      rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, hp2, map_mul]
    have ht2 : (ε a • (p ⊗ₜ[R] p)) * (p ⊗ₜ[R] (q * b)) = 0 := by
      rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, hpq, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    have ht3 : (ε a • (p ⊗ₜ[R] p)) * ((q * b) ⊗ₜ[R] (1 : A)) = 0 := by
      rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, hpq, zero_mul,
        TensorProduct.zero_tmul, smul_zero]
    have hqab : (q * a) * (q * b) = q * (a * b) := by
      calc (q * a) * (q * b) = q * ((a * q) * b) := by simp [mul_assoc]
        _ = q * ((q * a) * b) := by rw [hq_comm a]
        _ = (q * q) * (a * b) := by simp [mul_assoc]
        _ = q * (a * b) := by rw [hq2]
    have ht4 : (p ⊗ₜ[R] (q * a)) * (ε b • (p ⊗ₜ[R] p)) = 0 := by
      rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc q a p, hp_right a,
        mul_smul_comm, hqp, smul_zero, TensorProduct.tmul_zero, smul_zero]
    have ht5 : (p ⊗ₜ[R] (q * a)) * (p ⊗ₜ[R] (q * b)) = p ⊗ₜ[R] (q * (a * b)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hp2, hqab]
    have ht6 : (p ⊗ₜ[R] (q * a)) * ((q * b) ⊗ₜ[R] (1 : A)) = 0 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, hpq, zero_mul, TensorProduct.zero_tmul]
    have ht7 : ((q * a) ⊗ₜ[R] (1 : A)) * (ε b • (p ⊗ₜ[R] p)) = 0 := by
      rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, hp_right a, mul_smul_comm,
        hqp, smul_zero, TensorProduct.zero_tmul, smul_zero]
    have ht8 : ((q * a) ⊗ₜ[R] (1 : A)) * (p ⊗ₜ[R] (q * b)) = 0 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, hp_right a, mul_smul_comm,
        hqp, smul_zero, TensorProduct.zero_tmul]
    have ht9 : ((q * a) ⊗ₜ[R] (1 : A)) * ((q * b) ⊗ₜ[R] (1 : A)) = (q * (a * b)) ⊗ₜ[R] (1 : A) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hqab]
    dsimp only [f]
    simp only [add_mul, mul_add, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, add_zero, zero_add]
  let Δ : A →ₐ[R] A ⊗[R] A :=
    { toFun := f
      map_one' := hf_one
      map_mul' := hf_mul
      map_zero' := by simp [f]
      map_add' := fun a b => by
        dsimp only [f]; rw [map_add, add_smul, mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
        abel
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        dsimp only [f]
        rw [map_smul, map_one, smul_eq_mul, mul_one, mul_smul_comm, mul_one,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← smul_add, ← smul_add]
        congr 1
        rw [← TensorProduct.tmul_add, hp_add_q, ← TensorProduct.add_tmul, hp_add_q]; rfl }
  have hΔp : Δ p = p ⊗ₜ[R] p := by
    change ε p • (p ⊗ₜ[R] p) + p ⊗ₜ[R] (q * p) + (q * p) ⊗ₜ[R] 1 = p ⊗ₜ[R] p
    rw [hεp, one_smul, hqp, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, add_zero]
  have hΔq : ∀ a : A, Δ (q * a) = p ⊗ₜ[R] (q * a) + (q * a) ⊗ₜ[R] 1 := by
    intro a
    change ε (q * a) • (p ⊗ₜ[R] p) + p ⊗ₜ[R] (q * (q * a)) + (q * (q * a)) ⊗ₜ[R] 1 = _
    rw [map_mul, hεq, zero_mul, zero_smul, zero_add, ← mul_assoc, hq2]
  refine ⟨Δ, ?_, ?_, ?_⟩
  · apply AlgHom.ext; intro a
    change (Algebra.TensorProduct.assoc R R R A A A)
        ((Algebra.TensorProduct.map Δ (AlgHom.id R A)) (Δ a)) =
      (Algebra.TensorProduct.map (AlgHom.id R A) Δ) (Δ a)
    change (Algebra.TensorProduct.assoc R R R A A A)
        ((Algebra.TensorProduct.map Δ (AlgHom.id R A))
          (ε a • (p ⊗ₜ[R] p) + p ⊗ₜ[R] (q * a) + (q * a) ⊗ₜ[R] 1)) =
      (Algebra.TensorProduct.map (AlgHom.id R A) Δ)
          (ε a • (p ⊗ₜ[R] p) + p ⊗ₜ[R] (q * a) + (q * a) ⊗ₜ[R] 1)
    simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hΔp, hΔq,
      map_one, Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.assoc_tmul]
    abel
  · apply AlgHom.ext; intro a
    change (Algebra.TensorProduct.lid R A)
      ((Algebra.TensorProduct.map ε (AlgHom.id R A))
        (ε a • (p ⊗ₜ[R] p) + p ⊗ₜ[R] (q * a) + (q * a) ⊗ₜ[R] 1)) = a
    simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      hεp, map_mul, hεq, zero_mul, Algebra.TensorProduct.lid_tmul, one_smul, zero_smul, add_zero]
    rw [← hp_left a, ← add_mul, hp_add_q, one_mul]
  · apply AlgHom.ext; intro a
    change (Algebra.TensorProduct.rid R R A)
      ((Algebra.TensorProduct.map (AlgHom.id R A) ε)
        (ε a • (p ⊗ₜ[R] p) + p ⊗ₜ[R] (q * a) + (q * a) ⊗ₜ[R] 1)) = a
    simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      hεp, map_mul, hεq, zero_mul, map_one, Algebra.TensorProduct.rid_tmul, one_smul, zero_smul,
      add_zero]
    rw [← hp_left a, ← add_mul, hp_add_q, one_mul]

lemma brauerDiagram_subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (BrauerDiagram n) := by
  constructor; intro d₁ d₂
  apply BrauerDiagram_ext; funext x
  cases n with
  | zero => rcases x with i | i <;> exact i.elim0
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    rcases x with i | i
    · have hi : i = 0 := Fin.eq_zero i; subst hi
      have h1 : d₁.toFun (Sum.inl 0) = Sum.inr 0 := by
        cases h : d₁.toFun (Sum.inl 0) with
        | inl j => exact absurd (by rw [h, Fin.eq_zero j]) (d₁.no_fixed (Sum.inl 0))
        | inr j => rw [Fin.eq_zero j]
      have h2 : d₂.toFun (Sum.inl 0) = Sum.inr 0 := by
        cases h : d₂.toFun (Sum.inl 0) with
        | inl j => exact absurd (by rw [h, Fin.eq_zero j]) (d₂.no_fixed (Sum.inl 0))
        | inr j => rw [Fin.eq_zero j]
      rw [h1, h2]
    · have hi : i = 0 := Fin.eq_zero i; subst hi
      have h1 : d₁.toFun (Sum.inr 0) = Sum.inl 0 := by
        cases h : d₁.toFun (Sum.inr 0) with
        | inl j => rw [Fin.eq_zero j]
        | inr j => exact absurd (by rw [h, Fin.eq_zero j]) (d₁.no_fixed (Sum.inr 0))
      have h2 : d₂.toFun (Sum.inr 0) = Sum.inl 0 := by
        cases h : d₂.toFun (Sum.inr 0) with
        | inl j => rw [Fin.eq_zero j]
        | inr j => exact absurd (by rw [h, Fin.eq_zero j]) (d₂.no_fixed (Sum.inr 0))
      rw [h1, h2]

theorem proof_part2 (R : Type) [CommRing R] (n : ℕ) (d : R)
    (hn : IsUnit ((n.factorial : ℕ) : R)) :
    ∃ (Δ : BrauerAlgebra R n d →ₐ[R] BrauerAlgebra R n d ⊗[R] BrauerAlgebra R n d)
      (ε : BrauerAlgebra R n d →ₐ[R] R),
      IsBialgebra Δ ε := by
  by_cases hle : n ≤ 1
  · haveI : Subsingleton (BrauerDiagram n) := brauerDiagram_subsingleton_of_le_one hle
    have hε := signChar R n d
    refine ⟨(isBialgebra_of_central_idempotent (1 : BrauerAlgebra R n d) hε ?_ ?_ (map_one _)).choose,
      hε, (isBialgebra_of_central_idempotent (1 : BrauerAlgebra R n d) hε ?_ ?_ (map_one _)).choose_spec⟩
    all_goals
      intro a
      have ha : a = hε a • (1 : BrauerAlgebra R n d) := by
        have hcomp : ((Algebra.ofId R (BrauerAlgebra R n d)).comp hε) = AlgHom.id R _ := by
          apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext x
          have hx : x = BrauerDiagram.id n := Subsingleton.elim _ _
          subst hx
          change algebraMap R _ (hε (BrauerAlgebra.ofDiagram R n d (BrauerDiagram.id n))) =
            BrauerAlgebra.ofDiagram R n d (BrauerDiagram.id n)
          rw [ofDiagram_id, map_one, map_one]
        have := AlgHom.congr_fun hcomp a
        simpa [Algebra.algebraMap_eq_smul_one] using this.symm
      first | (rw [one_mul]; exact ha) | (rw [mul_one]; exact ha)
  · have hge2 : 2 ≤ n := by omega
    rcases hn with ⟨u, hu⟩
    have h2dvd : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) hge2
    have h2unit : IsUnit (2 : R) := by
      rcases h2dvd with ⟨k, hk⟩
      have hmul : (2 : R) * ((k : R) * (↑u⁻¹ : R)) = 1 := by
        have h1 : (2 : R) * (k : R) = (u : R) := by rw [hu, hk]; push_cast; rfl
        rw [← mul_assoc, h1, Units.mul_inv]
      exact ⟨⟨2, (k : R) * (↑u⁻¹ : R), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
    let p : BrauerAlgebra R n d :=
      (↑u⁻¹ : R) • ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : R) • BrauerAlgebra.ofDiagram R n d (permDiagram σ)
    have hperm_left : ∀ τ : Equiv.Perm (Fin n),
        BrauerAlgebra.ofDiagram R n d (permDiagram τ) * p =
          ((Equiv.Perm.sign τ : ℤ) : R) • p := by
      intro τ
      dsimp only [p]
      rw [mul_smul_comm, Finset.mul_sum, smul_comm]
      congr 1
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
      rw [mul_smul_comm, ofDiagram_mul]
      have ⟨hc, hl⟩ := permDiagram_comp_and_loops τ σ
      rw [hc, hl, pow_zero, one_smul, Equiv.coe_mulLeft, map_mul, smul_smul]
      congr 1; push_cast
      have hsq : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      calc ((Equiv.Perm.sign σ : ℤ) : R) = 1 * ((Equiv.Perm.sign σ : ℤ) : R) := (one_mul _).symm
        _ = ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) := by rw [hsq]
        _ = ((Equiv.Perm.sign τ : ℤ) : R) * (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) := by ring
    have hperm_right : ∀ τ : Equiv.Perm (Fin n),
        p * BrauerAlgebra.ofDiagram R n d (permDiagram τ) =
          ((Equiv.Perm.sign τ : ℤ) : R) • p := by
      intro τ
      dsimp only [p]
      rw [smul_mul_assoc, Finset.sum_mul, smul_comm]
      congr 1
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
      rw [smul_mul_assoc, ofDiagram_mul]
      have ⟨hc, hl⟩ := permDiagram_comp_and_loops σ τ
      rw [hc, hl, pow_zero, one_smul, Equiv.coe_mulRight, map_mul, smul_smul]
      congr 1; push_cast
      have hsq : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      calc ((Equiv.Perm.sign σ : ℤ) : R) = ((Equiv.Perm.sign σ : ℤ) : R) * 1 := (mul_one _).symm
        _ = ((Equiv.Perm.sign σ : ℤ) : R) * (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) := by rw [hsq]
        _ = ((Equiv.Perm.sign τ : ℤ) : R) * (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) := by ring
    have h2cancel : ∀ z : BrauerAlgebra R n d, (2 : R) • z = 0 → z = 0 := by
      intro z hz
      rcases h2unit with ⟨v, hv⟩
      calc z = (1 : R) • z := (one_smul R z).symm
        _ = ((↑v⁻¹ : R) * (2 : R)) • z := by rw [← hv, Units.inv_mul]
        _ = (↑v⁻¹ : R) • ((2 : R) • z) := by rw [mul_smul]
        _ = 0 := by rw [hz, smul_zero]
    have hdiag_left : ∀ x : BrauerDiagram n,
        p * BrauerAlgebra.ofDiagram R n d x =
          signChar R n d (BrauerAlgebra.ofDiagram R n d x) • p := by
      intro x
      rcases isPerm_or_cups_caps x with ⟨σ, rfl⟩ | ⟨⟨i, j, hij, hcup⟩, _⟩
      · rw [signChar_perm, hperm_right]
      · have hnp : ¬ ∃ σ, x = permDiagram σ := by rintro ⟨σ, rfl⟩; simp [permDiagram] at hcup
        rw [signChar_nonperm R n d x hnp, zero_smul]
        have ⟨hc, hl⟩ := comp_swap_top_cup x hij hcup
        have hmul : BrauerAlgebra.ofDiagram R n d (permDiagram (Equiv.swap i j)) *
            BrauerAlgebra.ofDiagram R n d x = BrauerAlgebra.ofDiagram R n d x := by
          rw [ofDiagram_mul, hc, hl, pow_zero, one_smul]
        have hneg : p * BrauerAlgebra.ofDiagram R n d x = -(p * BrauerAlgebra.ofDiagram R n d x) := by
          calc p * BrauerAlgebra.ofDiagram R n d x
              = p * (BrauerAlgebra.ofDiagram R n d (permDiagram (Equiv.swap i j)) *
                  BrauerAlgebra.ofDiagram R n d x) := by rw [hmul]
            _ = (p * BrauerAlgebra.ofDiagram R n d (permDiagram (Equiv.swap i j))) *
                  BrauerAlgebra.ofDiagram R n d x := by rw [mul_assoc]
            _ = (((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : R) • p) *
                  BrauerAlgebra.ofDiagram R n d x := by rw [hperm_right]
            _ = -(p * BrauerAlgebra.ofDiagram R n d x) := by
              rw [Equiv.Perm.sign_swap hij, smul_mul_assoc]
              have hneg1 : (((-1 : ℤˣ) : ℤ) : R) = -1 := by simp
              rw [hneg1]; exact neg_one_smul R (p * BrauerAlgebra.ofDiagram R n d x)
        apply h2cancel
        rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]
        nth_rw 2 [hneg]
        exact add_neg_cancel _
    have hdiag_right : ∀ x : BrauerDiagram n,
        BrauerAlgebra.ofDiagram R n d x * p =
          signChar R n d (BrauerAlgebra.ofDiagram R n d x) • p := by
      intro x
      rcases isPerm_or_cups_caps x with ⟨σ, rfl⟩ | ⟨_, ⟨i, j, hij, hcap⟩⟩
      · rw [signChar_perm, hperm_left]
      · have hnp : ¬ ∃ σ, x = permDiagram σ := by rintro ⟨σ, rfl⟩; simp [permDiagram] at hcap
        rw [signChar_nonperm R n d x hnp, zero_smul]
        have ⟨hc, hl⟩ := comp_swap_bot_cap x hij hcap
        have hmul : BrauerAlgebra.ofDiagram R n d x *
            BrauerAlgebra.ofDiagram R n d (permDiagram (Equiv.swap i j)) =
            BrauerAlgebra.ofDiagram R n d x := by
          rw [ofDiagram_mul, hc, hl, pow_zero, one_smul]
        have hneg : BrauerAlgebra.ofDiagram R n d x * p = -(BrauerAlgebra.ofDiagram R n d x * p) := by
          calc BrauerAlgebra.ofDiagram R n d x * p
              = (BrauerAlgebra.ofDiagram R n d x *
                  BrauerAlgebra.ofDiagram R n d (permDiagram (Equiv.swap i j))) * p := by rw [hmul]
            _ = BrauerAlgebra.ofDiagram R n d x *
                  (BrauerAlgebra.ofDiagram R n d (permDiagram (Equiv.swap i j)) * p) := by rw [mul_assoc]
            _ = BrauerAlgebra.ofDiagram R n d x *
                  (((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : R) • p) := by rw [hperm_left]
            _ = -(BrauerAlgebra.ofDiagram R n d x * p) := by
              rw [Equiv.Perm.sign_swap hij, mul_smul_comm]
              have hneg1 : (((-1 : ℤˣ) : ℤ) : R) = -1 := by simp
              rw [hneg1]; exact neg_one_smul R (BrauerAlgebra.ofDiagram R n d x * p)
        apply h2cancel
        rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]
        nth_rw 2 [hneg]
        exact add_neg_cancel _
    have hp_left : ∀ a : BrauerAlgebra R n d, p * a = signChar R n d a • p := by
      intro a
      have ha : a = (diagLinearEquiv R n d).symm (diagLinearEquiv R n d a) :=
        ((diagLinearEquiv R n d).symm_apply_apply a).symm
      rw [ha]
      generalize diagLinearEquiv R n d a = f
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, mul_add, map_add, add_smul, hx, hy]
      | single x r =>
        have hsym : (diagLinearEquiv R n d).symm (Finsupp.single x r) =
            r • BrauerAlgebra.ofDiagram R n d x := by
          apply (diagLinearEquiv R n d).injective
          rw [LinearEquiv.apply_symm_apply, map_smul, diagLinearEquiv_ofDiagram, Finsupp.smul_single,
            smul_eq_mul, mul_one]
        rw [hsym, mul_smul_comm, hdiag_left x, map_smul, smul_eq_mul, mul_smul]
    have hp_right : ∀ a : BrauerAlgebra R n d, a * p = signChar R n d a • p := by
      intro a
      have ha : a = (diagLinearEquiv R n d).symm (diagLinearEquiv R n d a) :=
        ((diagLinearEquiv R n d).symm_apply_apply a).symm
      rw [ha]
      generalize diagLinearEquiv R n d a = f
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, add_mul, map_add, add_smul, hx, hy]
      | single x r =>
        have hsym : (diagLinearEquiv R n d).symm (Finsupp.single x r) =
            r • BrauerAlgebra.ofDiagram R n d x := by
          apply (diagLinearEquiv R n d).injective
          rw [LinearEquiv.apply_symm_apply, map_smul, diagLinearEquiv_ofDiagram, Finsupp.smul_single,
            smul_eq_mul, mul_one]
        rw [hsym, smul_mul_assoc, hdiag_right x, map_smul, smul_eq_mul, mul_smul]
    have hεp : signChar R n d p = 1 := by
      dsimp only [p]
      rw [map_smul, map_sum]
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          signChar R n d (((Equiv.Perm.sign σ : ℤ) : R) • BrauerAlgebra.ofDiagram R n d (permDiagram σ)) = 1 := by
        intro σ
        rw [map_smul, signChar_perm, smul_eq_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, smul_eq_mul, ← hu, Units.inv_mul]
    obtain ⟨Δ, hΔ⟩ := isBialgebra_of_central_idempotent p (signChar R n d) hp_left hp_right hεp
    exact ⟨Δ, signChar R n d, hΔ⟩

end Part2

section HopfGeneral

open Coalgebra Bialgebra HopfAlgebra

noncomputable abbrev hopfAlgebraOfIsHopfAlgebra {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {Δ : A →ₐ[k] A ⊗[k] A} {ε : A →ₐ[k] k} {S : A →ₗ[k] A}
    (h : IsHopfAlgebra Δ ε S) : HopfAlgebra k A where
  comul := Δ.toLinearMap
  counit := ε.toLinearMap
  coassoc := by
    ext a
    exact AlgHom.congr_fun h.1.1 a
  rTensor_counit_comp_comul := by
    ext a
    have h1 := AlgHom.congr_fun h.1.2.1 a
    change (TensorProduct.lid k A) (ε.toLinearMap.rTensor A (Δ a)) = a at h1
    apply (TensorProduct.lid k A).injective
    simpa using h1
  lTensor_counit_comp_comul := by
    ext a
    have h1 := AlgHom.congr_fun h.1.2.2 a
    change (TensorProduct.rid k A) (ε.toLinearMap.lTensor A (Δ a)) = a at h1
    apply (TensorProduct.rid k A).injective
    simpa using h1
  counit_one := ε.map_one
  mul_compr₂_counit := by ext a b; exact ε.map_mul a b
  comul_one := Δ.map_one
  mul_compr₂_comul := by ext a b; exact Δ.map_mul a b
  antipode := S
  mul_antipode_rTensor_comul := h.2.1
  mul_antipode_lTensor_comul := h.2.2

lemma comul_antipode_eq {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] :
    (Coalgebra.comul (R := k) (A := A)) ∘ₗ HopfAlgebra.antipode k =
      TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) ∘ₗ
        (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul := by
  let δ : A →ₗ[k] A ⊗[k] A := Coalgebra.comul
  let S : A →ₗ[k] A := HopfAlgebra.antipode k
  let F : A →ₗ[k] A ⊗[k] A := δ ∘ₗ S
  let G : A →ₗ[k] A ⊗[k] A := TensorProduct.map S S ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ δ
  have hR : WithConv.toConv δ * WithConv.toConv F = 1 := LinearMap.comul_right_inv
  have hL : WithConv.toConv G * WithConv.toConv δ = 1 := by
    apply WithConv.ext
    ext a
    simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
      LinearMap.comp_apply]
    let T1 : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
      TensorProduct.lift
        { toFun := fun uv =>
            { toFun := fun w =>
                (TensorProduct.map S S ((TensorProduct.comm k A A) uv)) * δ w
              map_add' := fun w₁ w₂ => by rw [map_add, mul_add]
              map_smul' := fun c w => by rw [map_smul, mul_smul_comm]; rfl }
          map_add' := fun u₁ u₂ => by ext w; simp [add_mul]
          map_smul' := fun c u => by ext w; simp [smul_mul_assoc] }
    have hmul : (LinearMap.mul' k (A ⊗[k] A) ∘ₗ TensorProduct.map G δ) (δ a) =
        T1 (δ.rTensor A (δ a)) := by
      set r := Coalgebra.Repr.arbitrary k a
      rw [← r.eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [T1, G]
    change (LinearMap.mul' k (A ⊗[k] A) ∘ₗ TensorProduct.map G δ) (δ a) =
      (Algebra.linearMap k (A ⊗[k] A)) (Coalgebra.counit (R := k) a)
    rw [hmul, ← Coalgebra.coassoc_symm_apply a]
    let T2 : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A := T1 ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap
    have hT2_comul : ∀ u y : A, T2 (u ⊗ₜ[k] δ y) = (1 : A) ⊗ₜ[k] (S u * y) := by
      intro u y
      let ψ : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
        TensorProduct.lift
          { toFun := fun vw =>
              { toFun := fun z =>
                  (LinearMap.mul' k A (S.rTensor A vw)) ⊗ₜ[k] (S u * z)
                map_add' := fun z₁ z₂ => by rw [mul_add, TensorProduct.tmul_add]
                map_smul' := fun c z => by rw [mul_smul_comm, TensorProduct.tmul_smul]; rfl }
            map_add' := fun v₁ v₂ => by ext z; simp [TensorProduct.add_tmul]
            map_smul' := fun c v => by ext z; simp [TensorProduct.smul_tmul'] }
      have hT2_step : ∀ v w : A,
          T2 (u ⊗ₜ[k] (v ⊗ₜ[k] w)) = (S v ⊗ₜ[k] S u) * δ w := fun v w => by
        simp only [T2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.assoc_symm_tmul, T1, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, TensorProduct.comm_tmul, TensorProduct.map_tmul]
      have hT2_eq : T2 (u ⊗ₜ[k] δ y) = ψ ((TensorProduct.assoc k A A A).symm (δ.lTensor A (δ y))) := by
        set ry := Coalgebra.Repr.arbitrary k y
        rw [← ry.eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hT2_step, LinearMap.lTensor_tmul]
        set rw_ := Coalgebra.Repr.arbitrary k (ry.right i)
        rw [← rw_.eq, Finset.mul_sum, TensorProduct.tmul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [TensorProduct.assoc_symm_tmul, ψ, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
      rw [hT2_eq, Coalgebra.coassoc_symm_apply y]
      set ry := Coalgebra.Repr.arbitrary k y
      rw [← ry.eq, map_sum, map_sum]
      have hsum : ∑ i ∈ ry.index, ψ (Coalgebra.comul (ry.left i) ⊗ₜ[k] ry.right i) =
          (1 : A) ⊗ₜ[k] (S u * ∑ i ∈ ry.index, Coalgebra.counit (R := k) (ry.left i) • ry.right i) := by
        rw [Finset.mul_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ψ, S, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul_comm]
      simp only [LinearMap.rTensor_tmul]
      rw [hsum]
      have hcou : ∑ i ∈ ry.index, Coalgebra.counit (R := k) (ry.left i) • ry.right i = y := by
        have := Coalgebra.rTensor_counit_comul (R := k) y
        rw [← ry.eq, map_sum] at this
        have h2 := congrArg (TensorProduct.lid k A) this
        rw [map_sum] at h2
        simpa [TensorProduct.lid_tmul] using h2
      rw [hcou]
    set ra := Coalgebra.Repr.arbitrary k a
    change T2 (δ.lTensor A (δ a)) = _
    rw [← ra.eq, map_sum, map_sum]
    have hsum2 : ∑ i ∈ ra.index, T2 (ra.left i ⊗ₜ[k] δ (ra.right i)) =
        (1 : A) ⊗ₜ[k] (∑ i ∈ ra.index, S (ra.left i) * ra.right i) := by
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ => hT2_comul (ra.left i) (ra.right i)
    simp only [LinearMap.lTensor_tmul]
    rw [hsum2, show S = HopfAlgebra.antipode k from rfl, HopfAlgebra.sum_antipode_mul_eq_smul ra,
      TensorProduct.tmul_smul, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def]
  have heq := left_inv_eq_right_inv hL hR
  exact WithConv.toConv_injective heq.symm

lemma trace_tensorProduct_map {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (f : V →ₗ[k] V) (g : W →ₗ[k] W) :
    LinearMap.trace k (V ⊗[k] W) (TensorProduct.map f g) =
      LinearMap.trace k V f * LinearMap.trace k W g := by
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  let bVW := bV.tensorProduct bW
  rw [LinearMap.trace_eq_matrix_trace k bVW, LinearMap.trace_eq_matrix_trace k bV,
    LinearMap.trace_eq_matrix_trace k bW]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply]
  exact mul_comm _ _

lemma trace_idempotent_eq_finrank_range {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (P : V →ₗ[k] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace k V P = (Module.finrank k (LinearMap.range P) : k) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · rw [disjoint_iff]; ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨u, rfl⟩, hv⟩
        have h1 : P (P u) = P u := LinearMap.congr_fun hP u
        rw [← h1, hv]
      · rintro rfl; exact ⟨⟨0, map_zero P⟩, map_zero P⟩
    · rw [codisjoint_iff, eq_top_iff]; intro v _
      have hv : v = P v + (v - P v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hPv : P (P v) = P v := LinearMap.congr_fun hP v
      rw [hPv, sub_self]
  let b1 := Module.finBasis k (LinearMap.range P)
  let b2 := Module.finBasis k (LinearMap.ker P)
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[k] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b : Module.Basis (Fin (Module.finrank k (LinearMap.range P)) ⊕
      Fin (Module.finrank k (LinearMap.ker P))) k V :=
    (b1.prod b2).map e
  rw [LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hleft : ∀ i, LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi_eq : b (Sum.inl i) = (b1 i : V) := by
      simp [b, e, Module.Basis.map_apply, Module.Basis.prod_apply]
    have hbi : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi_eq]
      rcases (b1 i).2 with ⟨u, hu⟩
      rw [← hu]; exact LinearMap.congr_fun hP u
    rw [hbi, b.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j, LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj_eq : b (Sum.inr j) = (b2 j : V) := by
      simp [b, e, Module.Basis.map_apply, Module.Basis.prod_apply]
    have hbj : P (b (Sum.inr j)) = 0 := by
      rw [hbj_eq]; exact (b2 j).2
    rw [hbj, map_zero, Finsupp.zero_apply]
  simp [hleft, hright]

theorem no_hopf_of_odd_finrank_two_chars {k A : Type*} [Field k] [CharZero k]
    [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (hodd : Odd (Module.finrank k A))
    (χ : A →ₐ[k] k) (hχ_ne : χ ≠ Bialgebra.counitAlgHom k A)
    (hχ_all : ∀ f : A →ₐ[k] k, f = Bialgebra.counitAlgHom k A ∨ f = χ) :
    False := by
  let ε := Bialgebra.counitAlgHom k A
  let S := HopfAlgebra.antipode k (A := A)
  let δ := Coalgebra.comul (R := k) (A := A)
  let χS : A →ₐ[k] k :=
    { toFun := fun a => χ (S a)
      map_one' := by simp [S]
      map_mul' := fun a b => by
        simp only [S, HopfAlgebra.antipode_mul_antidistrib, map_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
          map_smul, map_one, smul_eq_mul, mul_one]; rfl }
  have hχS_eq : χS = χ := by
    rcases hχ_all χS with hε | hχ'
    · exfalso; apply hχ_ne; apply AlgHom.ext; intro a
      set r := Coalgebra.Repr.arbitrary k a
      have h1 : χ a = ∑ i ∈ r.index, χ (r.left i) * ε (r.right i) := by
        have hcou : a = ∑ i ∈ r.index, ε (r.right i) • r.left i := by
          have h0 := Coalgebra.lTensor_counit_comul (R := k) a
          rw [← r.eq, map_sum] at h0
          have h2 := congrArg (TensorProduct.rid k A) h0
          rw [map_sum] at h2
          simpa [TensorProduct.rid_tmul, ε] using h2.symm
        conv_lhs => rw [hcou]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have h2 : ∑ i ∈ r.index, χ (r.left i) * ε (r.right i) = ε a := by
        have h3 : ∀ i, ε (r.right i) = χ (S (r.right i)) := fun i => (AlgHom.congr_fun hε (r.right i)).symm
        calc ∑ i ∈ r.index, χ (r.left i) * ε (r.right i)
            = ∑ i ∈ r.index, χ (r.left i * S (r.right i)) :=
              Finset.sum_congr rfl fun i _ => by rw [h3 i, map_mul]
          _ = χ (∑ i ∈ r.index, r.left i * S (r.right i)) := (map_sum χ _ _).symm
          _ = ε a := by
              rw [show S = HopfAlgebra.antipode k from rfl, HopfAlgebra.sum_mul_antipode_eq_smul r,
                map_smul, map_one, smul_eq_mul, mul_one]; rfl
      exact h1.trans h2
    · exact hχ'
  let Rχ : A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ χ.toLinearMap.rTensor A ∘ₗ δ
  have hRχ_mul : ∀ a b : A, Rχ (a * b) = Rχ a * Rχ b := by
    intro a b
    set ra := Coalgebra.Repr.arbitrary k a
    set rb := Coalgebra.Repr.arbitrary k b
    have hab : δ (a * b) = ∑ i ∈ ra.index, ∑ j ∈ rb.index, (ra.left i * rb.left j) ⊗ₜ[k] (ra.right i * rb.right j) := by
      change Coalgebra.comul (R := k) (a * b) = _
      rw [Bialgebra.comul_mul, ← ra.eq, ← rb.eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [Rχ, LinearMap.comp_apply]
    rw [hab, ← ra.eq, ← rb.eq, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, map_mul, smul_mul_smul_comm]
  have hRχ_sq : Rχ ∘ₗ Rχ = LinearMap.id := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    set r := Coalgebra.Repr.arbitrary k a
    have hstep : Rχ (Rχ a) =
        ((TensorProduct.lid k A).toLinearMap ∘ₗ
          (LinearMap.mul' k k ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap).rTensor A ∘ₗ
          (TensorProduct.assoc k A A A).symm.toLinearMap) (δ.lTensor A (δ a)) := by
      simp only [Rχ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hL : (TensorProduct.lid k A) (χ.toLinearMap.rTensor A (δ ((TensorProduct.lid k A) (χ.toLinearMap.rTensor A (δ a))))) =
          ∑ i ∈ r.index, (TensorProduct.lid k A) (χ.toLinearMap.rTensor A (δ (χ (r.left i) • r.right i))) := by
        rw [← r.eq, map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul]
      have hR : (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm (δ.lTensor A (δ a)))) =
          ∑ i ∈ r.index, (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm (r.left i ⊗ₜ[k] δ (r.right i)))) := by
        rw [← r.eq, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [LinearMap.lTensor_tmul]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun i _ => ?_
      set r2 := Coalgebra.Repr.arbitrary k (r.right i)
      have hL2 : (TensorProduct.lid k A) (χ.toLinearMap.rTensor A (δ (χ (r.left i) • r.right i))) =
          ∑ j ∈ r2.index, (χ (r.left i) * χ (r2.left j)) • r2.right j := by
        rw [map_smul, map_smul, map_smul, ← r2.eq, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, mul_smul]
      have hR2 : (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm (r.left i ⊗ₜ[k] δ (r.right i)))) =
          ∑ j ∈ r2.index, (χ (r.left i) * χ (r2.left j)) • r2.right j := by
        rw [← r2.eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply,
            TensorProduct.lid_tmul]
      exact hL2.trans hR2.symm
    rw [hstep]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change (TensorProduct.lid k A)
      (((LinearMap.mul' k k ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap).rTensor A)
        ((TensorProduct.assoc k A A A).symm (Coalgebra.comul.lTensor A (Coalgebra.comul a)))) = a
    rw [Coalgebra.coassoc_symm_apply a, ← r.eq, map_sum, map_sum, map_sum]
    have hterm : ∀ i ∈ r.index,
        (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap).rTensor A)
          (Coalgebra.comul (r.left i) ⊗ₜ[k] r.right i)) = ε (r.left i) • r.right i := by
      intro i _
      set r1 := Coalgebra.Repr.arbitrary k (r.left i)
      rw [← r1.eq, TensorProduct.sum_tmul, map_sum, map_sum]
      have h1 : ∀ j ∈ r1.index, χ (r1.right j) = χ (S (r1.right j)) :=
        fun j _ => (AlgHom.congr_fun hχS_eq (r1.right j)).symm
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, LinearMap.mul'_apply, TensorProduct.lid_tmul]
      calc ∑ j ∈ r1.index, (χ (r1.left j) * χ (r1.right j)) • r.right i
          = (∑ j ∈ r1.index, χ (r1.left j) * χ (S (r1.right j))) • r.right i := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun j hj => by rw [h1 j hj]
        _ = χ (∑ j ∈ r1.index, r1.left j * S (r1.right j)) • r.right i := by
            simp_rw [← map_mul, ← map_sum]
        _ = ε (r.left i) • r.right i := by
            rw [HopfAlgebra.sum_mul_antipode_eq_smul r1, map_smul, map_one, smul_eq_mul, mul_one]; rfl
    have hsum_step : ∑ i ∈ r.index, (TensorProduct.lid k A)
          (((LinearMap.mul' k k ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap).rTensor A)
            ((Coalgebra.comul (R := k)).rTensor A (r.left i ⊗ₜ[k] r.right i))) =
        ∑ i ∈ r.index, ε (r.left i) • r.right i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [LinearMap.rTensor_tmul]
      exact hterm i hi
    rw [hsum_step]
    have := Coalgebra.rTensor_counit_comul (R := k) a
    rw [← r.eq, map_sum] at this
    have h2 := congrArg (TensorProduct.lid k A) this
    rw [map_sum] at h2
    simpa [TensorProduct.lid_tmul, ε] using h2
  have hRχ_ne_id : Rχ ≠ LinearMap.id := by
    intro hid; apply hχ_ne; apply AlgHom.ext; intro a
    have h1 : ε (Rχ a) = ε a := by rw [hid]; rfl
    have h2 : ε (Rχ a) = χ a := by
      set r := Coalgebra.Repr.arbitrary k a
      simp only [Rχ, LinearMap.comp_apply]
      rw [← r.eq, map_sum, map_sum, map_sum]
      have hcou : a = ∑ i ∈ r.index, ε (r.right i) • r.left i := by
        have h0 := Coalgebra.lTensor_counit_comul (R := k) a
        rw [← r.eq, map_sum] at h0
        have h3 := congrArg (TensorProduct.rid k A) h0
        rw [map_sum] at h3
        simpa [TensorProduct.rid_tmul, ε] using h3.symm
      conv_rhs => rw [hcou]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
    exact h2.symm.trans h1
  -- Galois equivalence Φ : A ⊗ A ≃ₗ[k] A ⊗ A
  let Φ : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => (a ⊗ₜ[k] (1 : A)) * δ b
            map_add' := fun b₁ b₂ => by rw [map_add, mul_add]
            map_smul' := fun c b => by rw [map_smul, mul_smul_comm]; rfl }
        map_add' := fun a₁ a₂ => by ext b; simp [TensorProduct.add_tmul, add_mul]
        map_smul' := fun c a => by
          apply LinearMap.ext; intro b
          change (c • a) ⊗ₜ[k] (1 : A) * δ b = c • (a ⊗ₜ[k] (1 : A) * δ b)
          rw [← TensorProduct.smul_tmul', smul_mul_assoc] }
  let Φinv : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => (a ⊗ₜ[k] (1 : A)) * (S.rTensor A (δ b))
            map_add' := fun b₁ b₂ => by rw [map_add, map_add, mul_add]
            map_smul' := fun c b => by rw [map_smul, map_smul, mul_smul_comm]; rfl }
        map_add' := fun a₁ a₂ => by ext b; simp [TensorProduct.add_tmul, add_mul]
        map_smul' := fun c a => by
          apply LinearMap.ext; intro b
          change (c • a) ⊗ₜ[k] (1 : A) * S.rTensor A (δ b) = c • (a ⊗ₜ[k] (1 : A) * S.rTensor A (δ b))
          rw [← TensorProduct.smul_tmul', smul_mul_assoc] }
  have hΦ_inv : Φinv ∘ₗ Φ = LinearMap.id := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Φ, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk]
    let ψ : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
      TensorProduct.lift
        { toFun := fun uv =>
            { toFun := fun w => (a * LinearMap.mul' k A (S.lTensor A uv)) ⊗ₜ[k] w
              map_add' := fun w₁ w₂ => by rw [TensorProduct.tmul_add]
              map_smul' := fun c w => by rw [TensorProduct.tmul_smul]; rfl }
          map_add' := fun u₁ u₂ => by ext w; simp [mul_add, TensorProduct.add_tmul]
          map_smul' := fun c u => by ext w; simp [mul_smul_comm, TensorProduct.smul_tmul'] }
    have hstep : Φinv ((a ⊗ₜ[k] (1 : A)) * δ b) =
        ψ ((TensorProduct.assoc k A A A).symm (δ.lTensor A (δ b))) := by
      set rb := Coalgebra.Repr.arbitrary k b
      rw [← rb.eq, Finset.mul_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Φinv, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul]
      set r2 := Coalgebra.Repr.arbitrary k (rb.right i)
      rw [← r2.eq, map_sum, Finset.mul_sum, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp [ψ, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    rw [hstep, Coalgebra.coassoc_symm_apply b]
    set rb := Coalgebra.Repr.arbitrary k b
    rw [← rb.eq, map_sum, map_sum]
    have hsum : ∑ i ∈ rb.index, ψ (Coalgebra.comul (rb.left i) ⊗ₜ[k] rb.right i) =
        a ⊗ₜ[k] (∑ i ∈ rb.index, Coalgebra.counit (R := k) (rb.left i) • rb.right i) := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ψ, S, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [LinearMap.rTensor_tmul]
    rw [hsum]
    have hcou := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) b)
    rw [← rb.eq, map_sum, map_sum] at hcou
    simpa using congrArg (a ⊗ₜ[k] ·) hcou
  have hΦ_inv' : Φ ∘ₗ Φinv = LinearMap.id := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Φinv, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk]
    let ψ : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
      TensorProduct.lift
        { toFun := fun uv =>
            { toFun := fun w => (a * LinearMap.mul' k A (S.rTensor A uv)) ⊗ₜ[k] w
              map_add' := fun w₁ w₂ => by rw [TensorProduct.tmul_add]
              map_smul' := fun c w => by rw [TensorProduct.tmul_smul]; rfl }
          map_add' := fun u₁ u₂ => by ext w; simp [mul_add, TensorProduct.add_tmul]
          map_smul' := fun c u => by ext w; simp [mul_smul_comm, TensorProduct.smul_tmul'] }
    have hstep : Φ ((a ⊗ₜ[k] (1 : A)) * S.rTensor A (δ b)) =
        ψ ((TensorProduct.assoc k A A A).symm (δ.lTensor A (δ b))) := by
      set rb := Coalgebra.Repr.arbitrary k b
      rw [← rb.eq, map_sum, Finset.mul_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Φ,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul]
      set r2 := Coalgebra.Repr.arbitrary k (rb.right i)
      rw [← r2.eq, Finset.mul_sum, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp [ψ, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    rw [hstep, Coalgebra.coassoc_symm_apply b]
    set rb := Coalgebra.Repr.arbitrary k b
    rw [← rb.eq, map_sum, map_sum]
    have hsum : ∑ i ∈ rb.index, ψ (Coalgebra.comul (rb.left i) ⊗ₜ[k] rb.right i) =
        a ⊗ₜ[k] (∑ i ∈ rb.index, Coalgebra.counit (R := k) (rb.left i) • rb.right i) := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ψ, S, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [LinearMap.rTensor_tmul]
    rw [hsum]
    have hcou := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) b)
    rw [← rb.eq, map_sum, map_sum] at hcou
    simpa using congrArg (a ⊗ₜ[k] ·) hcou
  let Φe : A ⊗[k] A ≃ₗ[k] A ⊗[k] A := LinearEquiv.ofLinearMap Φ Φinv hΦ_inv' hΦ_inv
  have hconj : Φinv ∘ₗ Rχ.rTensor A ∘ₗ Φ = TensorProduct.map Rχ Rχ := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Φ, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk]
    -- Show Φinv (Rχ.rTensor A ((a ⊗ 1) * δ b)) = Rχ a ⊗ Rχ b
    let ψ : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
      TensorProduct.lift
        { toFun := fun uv =>
            { toFun := fun w =>
                (Rχ a * LinearMap.mul' k A (S.lTensor A uv)) ⊗ₜ[k] w
              map_add' := fun w₁ w₂ => by rw [TensorProduct.tmul_add]
              map_smul' := fun c w => by rw [TensorProduct.tmul_smul]; rfl }
          map_add' := fun u₁ u₂ => by ext w; simp [mul_add, TensorProduct.add_tmul]
          map_smul' := fun c u => by ext w; simp [mul_smul_comm, TensorProduct.smul_tmul'] }
    have hstep1 : Φinv (Rχ.rTensor A ((a ⊗ₜ[k] (1 : A)) * δ b)) =
        ψ ((TensorProduct.assoc k A A A).symm (δ.lTensor A (Rχ.rTensor A (δ b)))) := by
      set rb := Coalgebra.Repr.arbitrary k b
      rw [← rb.eq, Finset.mul_sum, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, hRχ_mul,
        Φinv, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul]
      set r2 := Coalgebra.Repr.arbitrary k (rb.right i)
      rw [← r2.eq, map_sum, Finset.mul_sum, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp [ψ, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    have hstep3 : Rχ.rTensor A (δ b) =
        (TensorProduct.lid k (A ⊗[k] A)).toLinearMap
          (χ.toLinearMap.rTensor (A ⊗[k] A) (δ.lTensor A (δ b))) := by
      have h1 : Rχ.rTensor A (δ b) =
          (TensorProduct.lid k (A ⊗[k] A)).toLinearMap
            (χ.toLinearMap.rTensor (A ⊗[k] A) ((TensorProduct.assoc k A A A) (δ.rTensor A (δ b)))) := by
        set rb := Coalgebra.Repr.arbitrary k b
        rw [← rb.eq, map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LinearMap.rTensor_tmul, Rχ, LinearMap.comp_apply]
        set r1 := Coalgebra.Repr.arbitrary k (rb.left i)
        rw [← r1.eq, map_sum, map_sum, TensorProduct.sum_tmul, TensorProduct.sum_tmul,
          map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [TensorProduct.smul_tmul']
      rw [h1]
      change (TensorProduct.lid k (A ⊗[k] A))
        (χ.toLinearMap.rTensor (A ⊗[k] A) ((TensorProduct.assoc k A A A) (Coalgebra.comul.rTensor A (Coalgebra.comul b)))) = _
      rw [Coalgebra.coassoc_apply b]; rfl
    rw [hstep1, hstep3]
    set rb := Coalgebra.Repr.arbitrary k b
    rw [← rb.eq, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
    have hterm : ∀ i ∈ rb.index,
        ψ ((TensorProduct.assoc k A A A).symm
          (δ.lTensor A ((TensorProduct.lid k (A ⊗[k] A)).toLinearMap
            (χ.toLinearMap.rTensor (A ⊗[k] A) (rb.left i ⊗ₜ[k] δ (rb.right i)))))) =
        χ (rb.left i) • (Rχ a ⊗ₜ[k] rb.right i) := by
      intro i _
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul, map_smul]
      congr 1
      change ψ ((TensorProduct.assoc k A A A).symm (Coalgebra.comul.lTensor A (Coalgebra.comul (rb.right i)))) = _
      rw [Coalgebra.coassoc_symm_apply]
      set r2 := Coalgebra.Repr.arbitrary k (rb.right i)
      rw [← r2.eq, map_sum, map_sum]
      have hsum : ∑ j ∈ r2.index, ψ (Coalgebra.comul (r2.left j) ⊗ₜ[k] r2.right j) =
          Rχ a ⊗ₜ[k] (∑ j ∈ r2.index, Coalgebra.counit (R := k) (r2.left j) • r2.right j) := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [ψ, S, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      simp only [LinearMap.rTensor_tmul]
      rw [hsum]
      have hcou := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) (rb.right i))
      rw [← r2.eq, map_sum, map_sum] at hcou
      simpa using congrArg (Rχ a ⊗ₜ[k] ·) hcou
    simp only [LinearMap.lTensor_tmul]
    rw [Finset.sum_congr rfl hterm]
    simp only [Rχ, LinearMap.comp_apply]
    rw [← rb.eq, map_sum, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [TensorProduct.tmul_smul]
  -- Take traces!
  have htr_eq : LinearMap.trace k (A ⊗[k] A) (Φinv ∘ₗ Rχ.rTensor A ∘ₗ Φ) =
      LinearMap.trace k (A ⊗[k] A) (TensorProduct.map Rχ Rχ) := congrArg _ hconj
  have htr_lhs : LinearMap.trace k (A ⊗[k] A) (Φinv ∘ₗ Rχ.rTensor A ∘ₗ Φ) =
      LinearMap.trace k A Rχ * (Module.finrank k A : k) := by
    have h1 : Φinv ∘ₗ Rχ.rTensor A ∘ₗ Φ = Φe.symm.conj (Rχ.rTensor A) := rfl
    rw [h1, LinearMap.trace_conj']
    change LinearMap.trace k (A ⊗[k] A) (TensorProduct.map Rχ LinearMap.id) = _
    rw [trace_tensorProduct_map, LinearMap.trace_id]
  have htr_rhs : LinearMap.trace k (A ⊗[k] A) (TensorProduct.map Rχ Rχ) =
      LinearMap.trace k A Rχ * LinearMap.trace k A Rχ := trace_tensorProduct_map Rχ Rχ
  have hquad : LinearMap.trace k A Rχ * (Module.finrank k A : k) =
      LinearMap.trace k A Rχ * LinearMap.trace k A Rχ := htr_lhs.symm.trans (htr_eq.trans htr_rhs)
  -- Decompose Rχ into +1 and -1 eigenspaces
  let Ppos : A →ₗ[k] A := (2 : k)⁻¹ • (LinearMap.id + Rχ)
  let Pneg : A →ₗ[k] A := (2 : k)⁻¹ • (LinearMap.id - Rχ)
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  have hPpos_idem : Ppos ∘ₗ Ppos = Ppos := by
    ext a
    have hsq : Rχ (Rχ a) = a := LinearMap.congr_fun hRχ_sq a
    simp only [Ppos, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hsq]
    rw [smul_add, smul_smul, smul_smul]
    have h2 : (2 : k)⁻¹ * (2 : k)⁻¹ * 2 = (2 : k)⁻¹ := by field_simp
    rw [add_comm (Rχ a) a, ← add_smul, ← mul_two, h2]
  have hPneg_idem : Pneg ∘ₗ Pneg = Pneg := by
    ext a
    have hsq : Rχ (Rχ a) = a := LinearMap.congr_fun hRχ_sq a
    simp only [Pneg, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hsq]
    rw [smul_sub, smul_smul, smul_smul]
    have h2 : (2 : k)⁻¹ * (2 : k)⁻¹ * 2 = (2 : k)⁻¹ := by field_simp
    rw [← neg_sub a (Rχ a), smul_neg, sub_neg_eq_add, ← add_smul, ← mul_two, h2]
  have hsumP : Ppos + Pneg = LinearMap.id := by
    ext a
    simp only [Ppos, Pneg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, ← smul_add]
    have : a + Rχ a + (a - Rχ a) = (2 : k) • a := by
      rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [this, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hdiffP : Ppos - Pneg = Rχ := by
    ext a
    simp only [Ppos, Pneg, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, ← smul_sub]
    have : a + Rχ a - (a - Rχ a) = (2 : k) • Rχ a := by
      rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [this, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  set dpos := Module.finrank k (LinearMap.range Ppos)
  set dneg := Module.finrank k (LinearMap.range Pneg)
  have htr_pos : LinearMap.trace k A Ppos = (dpos : k) := trace_idempotent_eq_finrank_range Ppos hPpos_idem
  have htr_neg : LinearMap.trace k A Pneg = (dneg : k) := trace_idempotent_eq_finrank_range Pneg hPneg_idem
  have htr_sum : (dpos : k) + (dneg : k) = (Module.finrank k A : k) := by
    rw [← htr_pos, ← htr_neg, ← map_add, hsumP, LinearMap.trace_id]
  have htr_Rχ : LinearMap.trace k A Rχ = (dpos : k) - (dneg : k) := by
    rw [← hdiffP, map_sub, htr_pos, htr_neg]
  have hnat_sum : dpos + dneg = Module.finrank k A := by
    exact_mod_cast htr_sum
  have hor : LinearMap.trace k A Rχ = 0 ∨ LinearMap.trace k A Rχ = (Module.finrank k A : k) := by
    have hfac : LinearMap.trace k A Rχ * (LinearMap.trace k A Rχ - (Module.finrank k A : k)) = 0 := by
      linear_combination -hquad
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hor with h0 | hfull
  · rw [htr_Rχ, sub_eq_zero] at h0
    have heq : dpos = dneg := by exact_mod_cast h0
    rcases hodd with ⟨m, hm⟩
    omega
  · rw [htr_Rχ, ← htr_sum] at hfull
    have hdneg0 : (dneg : k) = 0 := by
      have : (2 : k) * (dneg : k) = 0 := by linear_combination -hfull
      exact (mul_eq_zero.mp this).resolve_left h2ne
    have hdneg_nat : dneg = 0 := by exact_mod_cast hdneg0
    have hrange_bot : LinearMap.range Pneg = ⊥ :=
      Submodule.finrank_eq_zero.mp hdneg_nat
    have hPneg0 : Pneg = 0 := by
      ext a
      have hmem : Pneg a ∈ LinearMap.range Pneg := ⟨a, rfl⟩
      rw [hrange_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hRχ_id : Rχ = LinearMap.id := by
      rw [← hdiffP, hPneg0, sub_zero, ← hsumP, hPneg0, add_zero]
    exact hRχ_ne_id hRχ_id

noncomputable def hopfAct {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    (x : A) (f : A →ₗ[k] k) : A :=
  (TensorProduct.rid k A) ((f ∘ₗ HopfAlgebra.antipode k).lTensor A (Coalgebra.comul x))

lemma hopfAct_zero_left {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (f : A →ₗ[k] k) :
    hopfAct (k := k) (0 : A) f = 0 := by
  simp [hopfAct]

lemma hopfAct_zero_right {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (x : A) :
    hopfAct (k := k) x (0 : A →ₗ[k] k) = 0 := by
  simp [hopfAct]

lemma hopfAct_add_left {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    (x y : A) (f : A →ₗ[k] k) :
    hopfAct (x + y) f = hopfAct x f + hopfAct y f := by
  simp [hopfAct, map_add]

lemma hopfAct_smul_left {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    (c : k) (x : A) (f : A →ₗ[k] k) :
    hopfAct (c • x) f = c • hopfAct x f := by
  simp [hopfAct, map_smul]

lemma hopfAct_add_right {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    (x : A) (f g : A →ₗ[k] k) :
    hopfAct x (f + g) = hopfAct x f + hopfAct x g := by
  simp only [hopfAct]
  set rx := Coalgebra.Repr.arbitrary k x
  rw [← rx.eq, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [add_smul]

lemma hopfAct_smul_right {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    (c : k) (x : A) (f : A →ₗ[k] k) :
    hopfAct x (c • f) = c • hopfAct x f := by
  simp only [hopfAct]
  set rx := Coalgebra.Repr.arbitrary k x
  rw [← rx.eq, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_smul]

lemma hopfAct_sum_left {k A ι : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    (s : Finset ι) (y : ι → A) (g : A →ₗ[k] k) :
    hopfAct (∑ j ∈ s, y j) g = ∑ j ∈ s, hopfAct (y j) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hopfAct_zero_left]
  | insert j s hj ih => rw [Finset.sum_insert hj, hopfAct_add_left, ih, Finset.sum_insert hj]

lemma hopfAct_sum_right {k A ι : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    (s : Finset ι) (y : A) (g : ι → A →ₗ[k] k) :
    hopfAct y (∑ j ∈ s, g j) = ∑ j ∈ s, hopfAct y (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hopfAct_zero_right]
  | insert j s hj ih => rw [Finset.sum_insert hj, hopfAct_add_right, ih, Finset.sum_insert hj]

theorem exists_nonzero_left_integral {k A : Type*} [Field k]
    [Ring A] [HopfAlgebra k A] [Module.Finite k A] [Nontrivial A] :
    ∃ Λ : A, Λ ≠ 0 ∧ ∀ h : A, h * Λ = Coalgebra.counit (R := k) h • Λ := by
  let b := Module.finBasis k A
  have hact_counit : ∀ x : A, hopfAct x (Coalgebra.counit (R := k)) = x := by
    intro x
    simp only [hopfAct, HopfAlgebra.counit_comp_antipode, Coalgebra.lTensor_counit_comul,
      TensorProduct.rid_tmul, one_smul]
  let convF : (A →ₗ[k] k) → (A →ₗ[k] k) → (A →ₗ[k] k) := fun f g =>
    LinearMap.mul' k k ∘ₗ TensorProduct.map f g ∘ₗ Coalgebra.comul
  have hact_comp : ∀ (x : A) (f g : A →ₗ[k] k), hopfAct (hopfAct x f) g = hopfAct x (convF f g) := by
    intro x f g
    let ψ : (A ⊗[k] A) ⊗[k] A →ₗ[k] A :=
      TensorProduct.lift
        { toFun := fun uv =>
            { toFun := fun w =>
                (f (HopfAlgebra.antipode k w)) •
                  ((TensorProduct.rid k A) ((g ∘ₗ HopfAlgebra.antipode k).lTensor A uv))
              map_add' := fun w₁ w₂ => by rw [map_add, map_add, add_smul]
              map_smul' := fun c w => by
                rw [map_smul, map_smul, smul_eq_mul, mul_smul]; rfl }
          map_add' := fun u₁ u₂ => by
            apply LinearMap.ext; intro w
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]
          map_smul' := fun c u => by
            apply LinearMap.ext; intro w
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul]
            exact smul_comm _ _ _ }
    have hLHS : hopfAct (hopfAct x f) g = ψ (Coalgebra.comul.rTensor A (Coalgebra.comul x)) := by
      set rx := Coalgebra.Repr.arbitrary k x
      simp only [hopfAct]
      rw [← rx.eq, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ψ, map_smul]
    rw [hLHS, ← Coalgebra.coassoc_symm_apply x]
    set rx := Coalgebra.Repr.arbitrary k x
    rw [← rx.eq, map_sum, map_sum, map_sum]
    simp only [hopfAct]
    rw [← rx.eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.rid_tmul]
    set r2 := Coalgebra.Repr.arbitrary k (rx.right i)
    rw [← r2.eq, TensorProduct.tmul_sum, map_sum, map_sum]
    have hconv : convF f g (HopfAlgebra.antipode k (rx.right i)) =
        ∑ j ∈ r2.index, f (HopfAlgebra.antipode k (r2.right j)) * g (HopfAlgebra.antipode k (r2.left j)) := by
      simp only [convF, LinearMap.comp_apply]
      have hca : Coalgebra.comul (R := k) (HopfAlgebra.antipode k (rx.right i)) =
          TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
            ((TensorProduct.comm k A A) (Coalgebra.comul (rx.right i))) :=
        LinearMap.congr_fun comul_antipode_eq (rx.right i)
      rw [hca, ← r2.eq, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hconv, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ψ, mul_smul]
  have hmul_act : ∀ (h y : A) (f : A →ₗ[k] k),
      h * hopfAct y f =
        ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
          hopfAct ((Coalgebra.Repr.arbitrary k h).left i * y)
            (f ∘ₗ LinearMap.mulRight k ((Coalgebra.Repr.arbitrary k h).right i)) := by
    intro h y f
    set rh := Coalgebra.Repr.arbitrary k h
    set ry := Coalgebra.Repr.arbitrary k y
    let ψ : A ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
      TensorProduct.lift
        { toFun := fun u =>
            { toFun := fun vw =>
                ∑ j ∈ ry.index,
                  f (HopfAlgebra.antipode k (ry.right j) *
                    LinearMap.mul' k A ((HopfAlgebra.antipode k).rTensor A vw)) • (u * ry.left j)
              map_add' := fun v₁ v₂ => by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by
                  rw [map_add, map_add, mul_add, map_add, add_smul]
              map_smul' := fun c v => by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun j _ => by
                  rw [map_smul, map_smul, mul_smul_comm, map_smul, smul_eq_mul, mul_smul]; rfl }
          map_add' := fun u₁ u₂ => by
            apply LinearMap.ext; intro vw
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [add_mul, smul_add]
          map_smul' := fun c u => by
            apply LinearMap.ext; intro vw
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, smul_comm] }
    have hRHS : ∑ i ∈ rh.index,
          hopfAct (rh.left i * y) (f ∘ₗ LinearMap.mulRight k (rh.right i)) =
        ψ ((TensorProduct.assoc k A A A) (Coalgebra.comul.rTensor A (Coalgebra.comul h))) := by
      rw [← rh.eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hopfAct, LinearMap.rTensor_tmul]
      set r1 := Coalgebra.Repr.arbitrary k (rh.left i)
      have hmul_comul : Coalgebra.comul (R := k) (rh.left i * y) =
          ∑ p ∈ r1.index, ∑ j ∈ ry.index, (r1.left p * ry.left j) ⊗ₜ[k] (r1.right p * ry.right j) := by
        rw [Bialgebra.comul_mul, ← r1.eq, ← ry.eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul_comul, ← r1.eq, TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum, map_sum]
      simp only [TensorProduct.assoc_tmul, ψ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
    rw [hRHS, Coalgebra.coassoc_apply h, ← rh.eq, map_sum, map_sum]
    have hterm : ∀ i ∈ rh.index,
        ψ (rh.left i ⊗ₜ[k] Coalgebra.comul (rh.right i)) =
          Coalgebra.counit (R := k) (rh.right i) • (rh.left i * hopfAct y f) := by
      intro i _
      simp only [ψ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, map_smul, smul_eq_mul, hopfAct]
      rw [← ry.eq, map_sum, map_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp [mul_smul, mul_smul_comm]
    simp only [LinearMap.lTensor_tmul]
    rw [Finset.sum_congr rfl hterm]
    have hcou := congrArg (TensorProduct.rid k A) (Coalgebra.lTensor_counit_comul (R := k) h)
    rw [← rh.eq, map_sum, map_sum] at hcou
    symm
    calc ∑ i ∈ rh.index, Coalgebra.counit (R := k) (rh.right i) • (rh.left i * hopfAct y f)
        = (∑ i ∈ rh.index, Coalgebra.counit (R := k) (rh.right i) • rh.left i) * hopfAct y f := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc]
      _ = h * hopfAct y f := by
          have : ∑ i ∈ rh.index, Coalgebra.counit (R := k) (rh.right i) • rh.left i = h := by
            simpa using hcou
          rw [this]
  let P : A → A := fun x => ∑ i, hopfAct (b i * x) (b.coord i ∘ₗ HopfAlgebra.antipode k)
  have hbasis_swap : ∀ (x a c : A),
      ∑ i, hopfAct (a * b i * x) (b.coord i ∘ₗ LinearMap.mulLeft k c ∘ₗ HopfAlgebra.antipode k) =
      ∑ i, hopfAct (a * c * b i * x) (b.coord i ∘ₗ HopfAlgebra.antipode k) := by
    intro x a c
    have hexp : ∀ j, c * b j = ∑ i, b.coord i (c * b j) • b i := fun j => by
      simpa only [Module.Basis.coord_apply] using (b.sum_repr (c * b j)).symm
    have hcoord : ∀ i, b.coord i ∘ₗ LinearMap.mulLeft k c =
        ∑ j, b.coord i (c * b j) • b.coord j := by
      intro i; apply b.ext; intro r
      simp [LinearMap.sum_apply, Finsupp.single_apply]
    have hcoordS : ∀ i, b.coord i ∘ₗ LinearMap.mulLeft k c ∘ₗ HopfAlgebra.antipode k =
        ∑ j, b.coord i (c * b j) • (b.coord j ∘ₗ HopfAlgebra.antipode k) := by
      intro i; ext z
      have := LinearMap.congr_fun (hcoord i) (HopfAlgebra.antipode k z)
      simpa [LinearMap.sum_apply] using this
    calc ∑ i, hopfAct (a * b i * x) (b.coord i ∘ₗ LinearMap.mulLeft k c ∘ₗ HopfAlgebra.antipode k)
        = ∑ i, ∑ j, b.coord i (c * b j) • hopfAct (a * b i * x) (b.coord j ∘ₗ HopfAlgebra.antipode k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcoordS i, hopfAct_sum_right]
          exact Finset.sum_congr rfl fun j _ => hopfAct_smul_right _ _ _
      _ = ∑ j, ∑ i, hopfAct (a * (b.coord i (c * b j) • b i) * x) (b.coord j ∘ₗ HopfAlgebra.antipode k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [mul_smul_comm, smul_mul_assoc, hopfAct_smul_left]
      _ = ∑ j, hopfAct (a * (∑ i, b.coord i (c * b j) • b i) * x) (b.coord j ∘ₗ HopfAlgebra.antipode k) := by
          refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum, Finset.sum_mul, hopfAct_sum_left]
      _ = ∑ j, hopfAct (a * c * b j * x) (b.coord j ∘ₗ HopfAlgebra.antipode k) := by
          refine Finset.sum_congr rfl fun j _ => by rw [← hexp j, mul_assoc a c (b j)]
  have hP_int : ∀ h x : A, h * P x = Coalgebra.counit (R := k) h • P x := by
    intro h x
    dsimp only [P]
    rw [Finset.mul_sum]
    set rh := Coalgebra.Repr.arbitrary k h
    have h1 : ∑ i, h * hopfAct (b i * x) (b.coord i ∘ₗ HopfAlgebra.antipode k) =
        ∑ j ∈ rh.index, ∑ i, hopfAct (rh.left j * (b i * x))
          ((b.coord i ∘ₗ HopfAlgebra.antipode k) ∘ₗ LinearMap.mulRight k (rh.right j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => hmul_act h (b i * x) (b.coord i ∘ₗ HopfAlgebra.antipode k)
    rw [h1]
    have h2 : ∀ j ∈ rh.index,
        ∑ i, hopfAct (rh.left j * (b i * x))
          ((b.coord i ∘ₗ HopfAlgebra.antipode k) ∘ₗ LinearMap.mulRight k (rh.right j)) =
        ∑ i, hopfAct (rh.left j * HopfAlgebra.antipode k (rh.right j) * b i * x)
          (b.coord i ∘ₗ HopfAlgebra.antipode k) := by
      intro j _
      have heq_f : ∀ i, (b.coord i ∘ₗ HopfAlgebra.antipode k) ∘ₗ LinearMap.mulRight k (rh.right j) =
          b.coord i ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (rh.right j)) ∘ₗ HopfAlgebra.antipode k :=
        fun i => by ext z; simp [HopfAlgebra.antipode_mul_antidistrib]
      simp_rw [← mul_assoc, heq_f]
      exact hbasis_swap x (rh.left j) (HopfAlgebra.antipode k (rh.right j))
    rw [Finset.sum_congr rfl h2, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hopfAct_sum_left]
    have hsum_h : ∑ j ∈ rh.index, rh.left j * HopfAlgebra.antipode k (rh.right j) * b i * x =
        Coalgebra.counit (R := k) h • (b i * x) := by
      have hre : ∀ j, rh.left j * HopfAlgebra.antipode k (rh.right j) * b i * x =
          (rh.left j * HopfAlgebra.antipode k (rh.right j)) * (b i * x) := fun j => by rw [mul_assoc]
      simp_rw [hre]
      rw [← Finset.sum_mul, HopfAlgebra.sum_mul_antipode_eq_smul rh, smul_mul_assoc, one_mul]
    rw [hsum_h, hopfAct_smul_left]
  have hP_rec : ∀ x : A, ∑ j, hopfAct (P (b j * x)) (b.coord j) = x := by
    intro x
    have h1 : ∑ j, hopfAct (P (b j * x)) (b.coord j) =
        ∑ j, ∑ i, hopfAct (b i * b j * x) (convF (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [P]
      rw [hopfAct_sum_left]
      refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hact_comp]
    rw [h1]
    have h2' : ∑ j, ∑ i, hopfAct (b i * b j * x)
          (convF (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j)) =
        ∑ r, hopfAct (b r * x)
          (∑ j, ∑ i, b.coord r (b i * b j) •
            convF (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j)) := by
      have hexp : ∀ i j, hopfAct (b i * b j * x)
            (convF (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j)) =
          ∑ r, b.coord r (b i * b j) • hopfAct (b r * x)
            (convF (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j)) := by
        intro i j
        have hrepr : b i * b j = ∑ r, b.coord r (b i * b j) • b r := by
          simpa only [Module.Basis.coord_apply] using (b.sum_repr (b i * b j)).symm
        conv_lhs => rw [hrepr, Finset.sum_mul, hopfAct_sum_left]
        refine Finset.sum_congr rfl fun r _ => by rw [smul_mul_assoc, hopfAct_smul_left]
      simp_rw [hexp]
      trans ∑ j, ∑ r, ∑ i, b.coord r (b i * b j) •
          hopfAct (b r * x) (convF (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j))
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hopfAct_sum_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hopfAct_sum_right]
        exact Finset.sum_congr rfl fun i _ => (hopfAct_smul_right _ _ _).symm
    rw [h2']
    have hphi : ∀ r,
        (∑ j, ∑ i, b.coord r (b i * b j) •
          convF (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j)) =
        b.coord r 1 • Coalgebra.counit (R := k) := by
      intro r; ext z
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, convF, LinearMap.comp_apply]
      set rz := Coalgebra.Repr.arbitrary k z
      rw [← rz.eq]
      have hterm : ∀ j i,
          b.coord r (b i * b j) *
            (LinearMap.mul' k k ((TensorProduct.map (b.coord i ∘ₗ HopfAlgebra.antipode k) (b.coord j))
              (∑ m ∈ rz.index, rz.left m ⊗ₜ[k] rz.right m))) =
          ∑ m ∈ rz.index, b.coord r ((b.coord i (HopfAlgebra.antipode k (rz.left m)) • b i) *
            (b.coord j (rz.right m) • b j)) := by
        intro j i
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by
          simp [smul_mul_smul_comm, mul_comm, mul_assoc, mul_left_comm]
      simp_rw [hterm]
      trans ∑ m ∈ rz.index, b.coord r
          ((∑ i, b.coord i (HopfAlgebra.antipode k (rz.left m)) • b i) *
            (∑ j, b.coord j (rz.right m) • b j))
      · trans ∑ j, ∑ m ∈ rz.index, ∑ i, b.coord r
            ((b.coord i (HopfAlgebra.antipode k (rz.left m)) • b i) *
              (b.coord j (rz.right m) • b j))
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul, map_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, map_sum]
      · simp_rw [Module.Basis.coord_apply, b.sum_repr]
        simp_rw [← Module.Basis.coord_apply]
        rw [← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul rz, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hphi, hopfAct_smul_right]
    have hsum1 : ∑ r, b.coord r 1 • hopfAct (b r * x) (Coalgebra.counit (R := k)) =
        hopfAct ((∑ r, b.coord r 1 • b r) * x) (Coalgebra.counit (R := k)) := by
      rw [Finset.sum_mul, hopfAct_sum_left]
      refine Finset.sum_congr rfl fun r _ => by rw [smul_mul_assoc, hopfAct_smul_left]
    rw [hsum1]
    simp_rw [Module.Basis.coord_apply]
    rw [b.sum_repr, one_mul, hact_counit]
  by_contra hzero
  push_neg at hzero
  have hP0 : ∀ y : A, P y = 0 := fun y => by
    by_contra hne
    have := hzero (P y) hne
    rcases this with ⟨h, hh⟩
    exact hh (hP_int h y)
  have h1 := hP_rec 1
  simp_rw [hP0, hopfAct_zero_left, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

end HopfGeneral

section BrauerHopf

lemma card_brauerDiagram_odd (n : ℕ) : Odd (Fintype.card (BrauerDiagram n)) := by
  induction n with
  | zero =>
    haveI : Subsingleton (BrauerDiagram 0) := brauerDiagram_subsingleton_of_le_one (by omega)
    haveI : Unique (BrauerDiagram 0) := uniqueOfSubsingleton (BrauerDiagram.id 0)
    rw [Fintype.card_unique]
    exact odd_one
  | succ m ih =>
    let x0 : Fin (m + 1) ⊕ Fin (m + 1) := Sum.inl 0
    let Partner := { y : Fin (m + 1) ⊕ Fin (m + 1) // y ≠ x0 }
    have hcardP : Fintype.card Partner = 2 * m + 1 := by
      have h1 := Fintype.card_subtype_compl (fun y : Fin (m + 1) ⊕ Fin (m + 1) => y = x0)
      have h2 : Fintype.card { y : Fin (m + 1) ⊕ Fin (m + 1) // y = x0 } = 1 := Fintype.card_unique
      have h3 : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = 2 * m + 2 := by
        simp [Fintype.card_sum, Fintype.card_fin]; omega
      change Fintype.card { y : Fin (m + 1) ⊕ Fin (m + 1) // ¬ (y = x0) } = 2 * m + 1
      omega
    have hrest_equiv : ∀ y : Partner,
        Nonempty ({ z : Fin (m + 1) ⊕ Fin (m + 1) // z ≠ x0 ∧ z ≠ y.1 } ≃ (Fin m ⊕ Fin m)) := by
      intro y
      apply Fintype.card_eq.mp
      have hcard_all : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = 2 * m + 2 := by
        simp [Fintype.card_sum, Fintype.card_fin]; omega
      have hcard_sub : Fintype.card { z : Fin (m + 1) ⊕ Fin (m + 1) // z ≠ x0 ∧ z ≠ y.1 } = 2 * m := by
        have hcomp : Fintype.card { z : Fin (m + 1) ⊕ Fin (m + 1) // z = x0 ∨ z = y.1 } = 2 := by
          have heq : { z : Fin (m + 1) ⊕ Fin (m + 1) // z = x0 ∨ z = y.1 } ≃ Bool :=
            { toFun := fun z => decide (z.1 = x0)
              invFun := fun b => if b then ⟨x0, Or.inl rfl⟩ else ⟨y.1, Or.inr rfl⟩
              left_inv := fun ⟨z, hz⟩ => by
                rcases hz with rfl | rfl
                · simp
                · simp [y.2]
              right_inv := fun b => by cases b <;> simp [y.2] }
          rw [Fintype.card_congr heq]; simp
        have htot := Fintype.card_subtype_compl (fun z : Fin (m + 1) ⊕ Fin (m + 1) => z = x0 ∨ z = y.1)
        have hpred : { z : Fin (m + 1) ⊕ Fin (m + 1) // ¬ (z = x0 ∨ z = y.1) } ≃
            { z : Fin (m + 1) ⊕ Fin (m + 1) // z ≠ x0 ∧ z ≠ y.1 } :=
          Equiv.subtypeEquivRight (fun _ => not_or)
        rw [← Fintype.card_congr hpred]
        omega
      rw [hcard_sub, Fintype.card_sum, Fintype.card_fin]; omega
    let restE : ∀ y : Partner, { z : Fin (m + 1) ⊕ Fin (m + 1) // z ≠ x0 ∧ z ≠ y.1 } ≃ (Fin m ⊕ Fin m) :=
      fun y => Classical.choice (hrest_equiv y)
    let eMain : BrauerDiagram (m + 1) ≃ Partner × BrauerDiagram m :=
      { toFun := fun d =>
          let y : Partner := ⟨d.toFun x0, d.no_fixed x0⟩
          let e := restE y
          (y, { toFun := fun u =>
                  let z := e.symm u
                  e ⟨d.toFun z.1,
                    fun h => z.2.2 (by have := congrArg d.toFun h; rw [d.invol] at this; exact this),
                    fun h => z.2.1 (by have := congrArg d.toFun h; rw [d.invol, d.invol] at this; exact this)⟩
                invol := fun u => by simp [d.invol]
                no_fixed := fun u h => by
                  have h1 := congrArg e.symm h
                  simp only [Equiv.symm_apply_apply] at h1
                  exact d.no_fixed (e.symm u).1 (congrArg Subtype.val h1) })
        invFun := fun ⟨y, d'⟩ =>
          let e := restE y
          { toFun := fun z =>
              if h1 : z = x0 then y.1
              else if h2 : z = y.1 then x0
              else (e.symm (d'.toFun (e ⟨z, h1, h2⟩))).1
            invol := fun z => by
              by_cases h1 : z = x0
              · subst h1; simp [y.2]
              · by_cases h2 : z = y.1
                · subst h2; simp [y.2]
                · simp only [dif_neg h1, dif_neg h2]
                  set w := e.symm (d'.toFun (e ⟨z, h1, h2⟩))
                  have hw1 : w.1 ≠ x0 := w.2.1
                  have hw2 : w.1 ≠ y.1 := w.2.2
                  rw [dif_neg hw1, dif_neg hw2]
                  have : (⟨w.1, hw1, hw2⟩ : { z // z ≠ x0 ∧ z ≠ y.1 }) = w := rfl
                  rw [this, Equiv.apply_symm_apply, d'.invol, Equiv.symm_apply_apply]
            no_fixed := fun z => by
              by_cases h1 : z = x0
              · subst h1; simp [y.2]
              · by_cases h2 : z = y.1
                · subst h2; simp [y.2, Ne.symm]
                · simp only [dif_neg h1, dif_neg h2]
                  intro h
                  have hsub : e.symm (d'.toFun (e ⟨z, h1, h2⟩)) = ⟨z, h1, h2⟩ := Subtype.ext h
                  have h2' := congrArg e hsub
                  rw [Equiv.apply_symm_apply] at h2'
                  exact d'.no_fixed _ h2' }
        left_inv := fun d => by
          apply BrauerDiagram_ext; funext z
          set y : Partner := ⟨d.toFun x0, d.no_fixed x0⟩
          by_cases h1 : z = x0
          · subst h1; simp [y]
          · by_cases h2 : z = y.1
            · subst h2; simp [y, d.invol]
            · simp [y, h1, h2]
        right_inv := fun ⟨y, d'⟩ => by
          apply Prod.ext
          · apply Subtype.ext; simp
          · apply BrauerDiagram_ext; funext u
            dsimp only
            have hy : (⟨if h : x0 = x0 then y.1 else if h2 : x0 = y.1 then x0 else
                ((restE y).symm (d'.toFun ((restE y) ⟨x0, h, h2⟩))).1, by simp [y.2]⟩ : Partner) = y := by
              apply Subtype.ext; simp
            have hstep : ∀ (p : Partner) (_ : p = y)
                (hp : (if h1 : ((restE p).symm u).1 = x0 then y.1
                    else if h2 : ((restE p).symm u).1 = y.1 then x0
                    else ((restE y).symm (d'.toFun ((restE y) ⟨((restE p).symm u).1, h1, h2⟩))).1) ≠ x0 ∧
                  (if h1 : ((restE p).symm u).1 = x0 then y.1
                    else if h2 : ((restE p).symm u).1 = y.1 then x0
                    else ((restE y).symm (d'.toFun ((restE y) ⟨((restE p).symm u).1, h1, h2⟩))).1) ≠ p.1),
                (restE p) ⟨if h1 : ((restE p).symm u).1 = x0 then y.1
                  else if h2 : ((restE p).symm u).1 = y.1 then x0
                  else ((restE y).symm (d'.toFun ((restE y) ⟨((restE p).symm u).1, h1, h2⟩))).1, hp⟩ =
                d'.toFun u := by
              rintro p rfl hp
              set w := (restE p).symm u
              have hw1 : w.1 ≠ x0 := w.2.1
              have hw2 : w.1 ≠ p.1 := w.2.2
              have hval : (⟨if h1 : w.1 = x0 then p.1
                  else if h2 : w.1 = p.1 then x0
                  else ((restE p).symm (d'.toFun ((restE p) ⟨w.1, h1, h2⟩))).1, hp⟩ :
                  { z // z ≠ x0 ∧ z ≠ p.1 }) = (restE p).symm (d'.toFun u) := by
                apply Subtype.ext
                simp only [dif_neg hw1, dif_neg hw2]
                have hw : (⟨w.1, hw1, hw2⟩ : { z // z ≠ x0 ∧ z ≠ p.1 }) = w := rfl
                rw [hw, Equiv.apply_symm_apply]
              rw [hval, Equiv.apply_symm_apply]
            exact hstep _ hy _ }
    rw [Fintype.card_congr eMain, Fintype.card_prod, hcardP]
    exact Odd.mul ⟨m, rfl⟩ ih

def eDiag (n : ℕ) (i j : Fin n) (hij : i ≠ j) : BrauerDiagram n where
  toFun
    | Sum.inl k => if k = i then Sum.inl j else if k = j then Sum.inl i else Sum.inr k
    | Sum.inr k => if k = i then Sum.inr j else if k = j then Sum.inr i else Sum.inl k
  invol := fun x => by
    cases x with
    | inl k =>
      by_cases hki : k = i
      · subst hki; simp [hij.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    | inr k =>
      by_cases hki : k = i
      · subst hki; simp [hij.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
  no_fixed := fun x => by
    cases x with
    | inl k =>
      by_cases hki : k = i
      · subst hki; simp only [ite_true]; intro h; exact hij.symm (Sum.inl.inj h)
      · by_cases hkj : k = j
        · subst hkj; simp only [if_neg hij.symm, ite_true]; intro h; exact hij (Sum.inl.inj h)
        · simp [hki, hkj]
    | inr k =>
      by_cases hki : k = i
      · subst hki; simp only [ite_true]; intro h; exact hij.symm (Sum.inr.inj h)
      · by_cases hkj : k = j
        · subst hkj; simp only [if_neg hij.symm, ite_true]; intro h; exact hij (Sum.inr.inj h)
        · simp [hki, hkj]

lemma eDiag_comp_self {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    BrauerDiagram.comp (eDiag n i j hij) (eDiag n i j hij) = eDiag n i j hij ∧
    BrauerDiagram.loops (eDiag n i j hij) (eDiag n i j hij) = 1 := by
  set e := eDiag n i j hij
  have hei : e.toFun (Sum.inl i) = Sum.inl j := by simp [e, eDiag]
  have hej : e.toFun (Sum.inl j) = Sum.inl i := by simp [e, eDiag, hij.symm]
  have heri : e.toFun (Sum.inr i) = Sum.inr j := by simp [e, eDiag]
  have herj : e.toFun (Sum.inr j) = Sum.inr i := by simp [e, eDiag, hij.symm]
  constructor
  · apply BrauerDiagram_ext; funext x
    apply comp_toFun_eq _ _ x (e.toFun x) (e.no_fixed x)
    cases x with
    | inl k =>
      by_cases hki : k = i
      · subst hki; simp only [hei]
        exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hei]))
      · by_cases hkj : k = j
        · subst hkj; simp only [hej]
          exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hej]))
        · have hek : e.toFun (Sum.inl k) = Sum.inr k := by simp [e, eDiag, hki, hkj]
          rw [hek]
          exact Relation.EqvGen.trans _ (false, Sum.inr k) _
            (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hek])))
            (Relation.EqvGen.trans _ (true, Sum.inl k) _
              (Relation.EqvGen.rel _ _ (Or.inr rfl))
              (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hek]))))
    | inr k =>
      by_cases hki : k = i
      · subst hki; simp only [heri]
        exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, heri]))
      · by_cases hkj : k = j
        · subst hkj; simp only [herj]
          exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, herj]))
        · have hek : e.toFun (Sum.inr k) = Sum.inl k := by simp [e, eDiag, hki, hkj]
          rw [hek]
          exact Relation.EqvGen.trans _ (true, Sum.inl k) _
            (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hek])))
            (Relation.EqvGen.trans _ (false, Sum.inr k) _
              (Relation.EqvGen.rel _ _ (Or.inr rfl))
              (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hek]))))
  · unfold BrauerDiagram.loops loopCount
    let S4 : Set (Bool × (Fin n ⊕ Fin n)) :=
      { (false, Sum.inr i), (false, Sum.inr j), (true, Sum.inl i), (true, Sum.inl j) }
    have hS4_closed : ∀ a b, equivRel (α₂ e e) β₂ a b → (a ∈ S4 ↔ b ∈ S4) := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        have hdir : ∀ u v, stepRel (α₂ e e) β₂ u v → u ∈ S4 → v ∈ S4 := by
          rintro u v (rfl | rfl) hu
          · rcases hu with rfl | rfl | rfl | rfl <;>
              simp [S4, α₂, e, eDiag, hij, hij.symm]
          · rcases hu with rfl | rfl | rfl | rfl <;> simp [S4, β₂]
        exact ⟨hdir u v huv, hdir v u (stepRel_symm (α₂_invol e e) β₂_invol huv)⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hS4_equiv : ∀ u ∈ S4, equivRel (α₂ e e) β₂ (false, Sum.inr i) u := by
      intro u hu
      have h1 : equivRel (α₂ e e) β₂ (false, Sum.inr i) (false, Sum.inr j) :=
        Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e, eDiag]))
      have h2 : equivRel (α₂ e e) β₂ (false, Sum.inr i) (true, Sum.inl i) :=
        Relation.EqvGen.rel _ _ (Or.inr rfl)
      have h3 : equivRel (α₂ e e) β₂ (false, Sum.inr j) (true, Sum.inl j) :=
        Relation.EqvGen.rel _ _ (Or.inr rfl)
      rcases hu with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact h1
      · exact h2
      · exact Relation.EqvGen.trans _ _ _ h1 h3
    have hloop_mem : ∀ z, Quotient.mk (orbitSetoid (α₂ e e) β₂) z =
        Quotient.mk (orbitSetoid (α₂ e e) β₂) (false, Sum.inr i) → β₂ z ≠ z := by
      intro z hz
      have hrel : equivRel (α₂ e e) β₂ (false, Sum.inr i) z := Relation.EqvGen.symm _ _ (Quotient.exact hz)
      have hzS : z ∈ S4 := (hS4_closed _ _ hrel).mp (by simp [S4])
      rcases hzS with rfl | rfl | rfl | rfl <;> simp [β₂]
    let c0 : { c : Quotient (orbitSetoid (α₂ e e) β₂) //
        ∀ z, Quotient.mk (orbitSetoid (α₂ e e) β₂) z = c → β₂ z ≠ z } :=
      ⟨Quotient.mk (orbitSetoid (α₂ e e) β₂) (false, Sum.inr i), hloop_mem⟩
    haveI : Unique { c : Quotient (orbitSetoid (α₂ e e) β₂) //
        ∀ z, Quotient.mk (orbitSetoid (α₂ e e) β₂) z = c → β₂ z ≠ z } :=
      { default := c0
        uniq := fun ⟨q, hq⟩ => by
          apply Subtype.ext
          rcases Quotient.exists_rep q with ⟨⟨b, x⟩, rfl⟩
          cases b with
          | false =>
            cases x with
            | inl k => exact absurd rfl (hq (false, Sum.inl k) rfl)
            | inr k =>
              by_cases hki : k = i
              · subst hki; rfl
              · by_cases hkj : k = j
                · subst hkj; exact Quotient.sound (Relation.EqvGen.symm _ _ (hS4_equiv _ (by simp [S4])))
                · exfalso
                  have hstep : equivRel (α₂ e e) β₂ (false, Sum.inr k) (false, Sum.inl k) :=
                    Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e, eDiag, hki, hkj]))
                  exact hq (false, Sum.inl k) (Quotient.sound (Relation.EqvGen.symm _ _ hstep)) rfl
          | true =>
            cases x with
            | inr k => exact absurd rfl (hq (true, Sum.inr k) rfl)
            | inl k =>
              by_cases hki : k = i
              · subst hki; exact Quotient.sound (Relation.EqvGen.symm _ _ (hS4_equiv _ (by simp [S4])))
              · by_cases hkj : k = j
                · subst hkj; exact Quotient.sound (Relation.EqvGen.symm _ _ (hS4_equiv _ (by simp [S4])))
                · exfalso
                  have hstep : equivRel (α₂ e e) β₂ (true, Sum.inl k) (true, Sum.inr k) :=
                    Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e, eDiag, hki, hkj]))
                  exact hq (true, Sum.inr k) (Quotient.sound (Relation.EqvGen.symm _ _ hstep)) rfl }
    exact Nat.card_unique

lemma brauerDiagram_two_cases (x : BrauerDiagram 2) :
    x = BrauerDiagram.id 2 ∨
    x = permDiagram (Equiv.swap (0 : Fin 2) 1) ∨
    x = eDiag 2 0 1 (by decide) := by
  have hne := x.no_fixed (Sum.inl 0)
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by omega
  cases h0 : x.toFun (Sum.inl 0) with
  | inl j =>
    rcases hfin2 j with rfl | rfl
    · exact absurd h0 hne
    · right; right; apply BrauerDiagram_ext; funext z
      have h1 : x.toFun (Sum.inl 1) = Sum.inl 0 := by rw [← h0, x.invol]
      have h2 : x.toFun (Sum.inr 0) = Sum.inr 1 := by
        cases hr : x.toFun (Sum.inr 0) with
        | inl a =>
          rcases hfin2 a with rfl | rfl
          · have := congrArg x.toFun hr; rw [x.invol, h0] at this; exact absurd this (by simp)
          · have := congrArg x.toFun hr; rw [x.invol, h1] at this; exact absurd this (by simp)
        | inr a =>
          rcases hfin2 a with rfl | rfl
          · exact absurd hr (x.no_fixed (Sum.inr 0))
          · rfl
      have h3 : x.toFun (Sum.inr 1) = Sum.inr 0 := by rw [← h2, x.invol]
      rcases z with a | a <;> rcases hfin2 a with rfl | rfl <;> simp [eDiag, h0, h1, h2, h3]
  | inr j =>
    rcases hfin2 j with rfl | rfl
    · left; apply BrauerDiagram_ext; funext z
      have h2 : x.toFun (Sum.inr 0) = Sum.inl 0 := by rw [← h0, x.invol]
      have h1 : x.toFun (Sum.inl 1) = Sum.inr 1 := by
        cases hr : x.toFun (Sum.inl 1) with
        | inl a =>
          rcases hfin2 a with rfl | rfl
          · have := congrArg x.toFun hr; rw [x.invol, h0] at this; exact absurd this (by simp)
          · exact absurd hr (x.no_fixed (Sum.inl 1))
        | inr a =>
          rcases hfin2 a with rfl | rfl
          · have := congrArg x.toFun hr; rw [x.invol, h2] at this; exact absurd this (by simp)
          · rfl
      have h3 : x.toFun (Sum.inr 1) = Sum.inl 1 := by rw [← h1, x.invol]
      rcases z with a | a <;> rcases hfin2 a with rfl | rfl <;> simp [BrauerDiagram.id, h0, h1, h2, h3]
    · right; left; apply BrauerDiagram_ext; funext z
      have h3 : x.toFun (Sum.inr 1) = Sum.inl 0 := by rw [← h0, x.invol]
      have h1 : x.toFun (Sum.inl 1) = Sum.inr 0 := by
        cases hr : x.toFun (Sum.inl 1) with
        | inl a =>
          rcases hfin2 a with rfl | rfl
          · have := congrArg x.toFun hr; rw [x.invol, h0] at this; exact absurd this (by simp)
          · exact absurd hr (x.no_fixed (Sum.inl 1))
        | inr a =>
          rcases hfin2 a with rfl | rfl
          · rfl
          · have := congrArg x.toFun hr; rw [x.invol, h3] at this; exact absurd this (by simp)
      have h2 : x.toFun (Sum.inr 0) = Sum.inl 1 := by rw [← h1, x.invol]
      rcases z with a | a <;> rcases hfin2 a with rfl | rfl <;> simp [permDiagram, h0, h1, h2, h3]

lemma hopf_of_le_one (k : Type) [Field k] (n : ℕ) (d : k) (hle : n ≤ 1) :
    ∃ (Δ : BrauerAlgebra k n d →ₐ[k] BrauerAlgebra k n d ⊗[k] BrauerAlgebra k n d)
      (ε : BrauerAlgebra k n d →ₐ[k] k)
      (S : BrauerAlgebra k n d →ₗ[k] BrauerAlgebra k n d),
      IsHopfAlgebra Δ ε S := by
  haveI : Subsingleton (BrauerDiagram n) := brauerDiagram_subsingleton_of_le_one hle
  let ε := signChar k n d
  have ha : ∀ a : BrauerAlgebra k n d, a = ε a • (1 : BrauerAlgebra k n d) := by
    intro a
    have hcomp : ((Algebra.ofId k (BrauerAlgebra k n d)).comp ε) = AlgHom.id k _ := by
      apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext x
      have hx : x = BrauerDiagram.id n := Subsingleton.elim _ _
      subst hx
      change algebraMap k _ (ε (BrauerAlgebra.ofDiagram k n d (BrauerDiagram.id n))) =
        BrauerAlgebra.ofDiagram k n d (BrauerDiagram.id n)
      rw [ofDiagram_id, map_one, map_one]
    simpa [Algebra.algebraMap_eq_smul_one] using (AlgHom.congr_fun hcomp a).symm
  obtain ⟨Δ, hB⟩ := isBialgebra_of_central_idempotent (1 : BrauerAlgebra k n d) ε
    (fun a => by rw [one_mul]; exact ha a) (fun a => by rw [mul_one]; exact ha a) (map_one ε)
  refine ⟨Δ, ε, LinearMap.id, hB, ?_, ?_⟩
  all_goals
    ext a
    have hΔa : Δ a = ε a • ((1 : BrauerAlgebra k n d) ⊗ₜ[k] (1 : BrauerAlgebra k n d)) := by
      conv_lhs => rw [ha a]
      rw [map_smul, map_one]; rfl
    simp [hΔa, Algebra.algebraMap_eq_smul_one]

lemma hopf_of_two_ne_zero (k : Type) [Field k] [CharZero k] (d : k) (hd : d ≠ 0) :
    ∃ (Δ : BrauerAlgebra k 2 d →ₐ[k] BrauerAlgebra k 2 d ⊗[k] BrauerAlgebra k 2 d)
      (ε : BrauerAlgebra k 2 d →ₐ[k] k)
      (S : BrauerAlgebra k 2 d →ₗ[k] BrauerAlgebra k 2 d),
      IsHopfAlgebra Δ ε S := by
  let A := BrauerAlgebra k 2 d
  let s0D : BrauerDiagram 2 := permDiagram (Equiv.swap (0 : Fin 2) 1)
  let e0D : BrauerDiagram 2 := eDiag 2 0 1 (by decide)
  let s0 : A := BrauerAlgebra.ofDiagram k 2 d s0D
  let e0 : A := BrauerAlgebra.ofDiagram k 2 d e0D
  have hs0_sq : s0 * s0 = 1 := by
    rw [ofDiagram_mul]
    have ⟨hc, hl⟩ := permDiagram_comp_and_loops (Equiv.swap (0 : Fin 2) 1) (Equiv.swap 0 1)
    rw [hc, hl, pow_zero, one_smul, Equiv.swap_mul_self, permDiagram_one, ofDiagram_id]
  have he0_sq : e0 * e0 = d • e0 := by
    rw [ofDiagram_mul]
    have ⟨hc, hl⟩ := eDiag_comp_self (0 : Fin 2) 1 (by decide)
    rw [hc, hl, pow_one]
  have hs0e0 : s0 * e0 = e0 := by
    rw [ofDiagram_mul]
    have ⟨hc, hl⟩ := comp_swap_top_cup e0D (i := 0) (j := 1) (by decide) (by simp [e0D, eDiag])
    rw [hc, hl, pow_zero, one_smul]
  have he0s0 : e0 * s0 = e0 := by
    rw [ofDiagram_mul]
    have ⟨hc, hl⟩ := comp_swap_bot_cap e0D (i := 0) (j := 1) (by decide) (by simp [e0D, eDiag])
    rw [hc, hl, pow_zero, one_smul]
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  let p0 : A := d⁻¹ • e0
  let p1 : A := (2 : k)⁻¹ • (1 + s0) - d⁻¹ • e0
  let p2 : A := (2 : k)⁻¹ • (1 - s0)
  have hsum_p : p0 + p1 + p2 = 1 := by
    dsimp only [p0, p1, p2]
    have h1 : (2 : k)⁻¹ • ((1 : A) + s0) + (2 : k)⁻¹ • ((1 : A) - s0) = 1 := by
      rw [← smul_add]
      have : (1 : A) + s0 + ((1 : A) - s0) = (2 : k) • (1 : A) := by
        rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    calc d⁻¹ • e0 + ((2 : k)⁻¹ • (1 + s0) - d⁻¹ • e0) + (2 : k)⁻¹ • (1 - s0)
        = (2 : k)⁻¹ • (1 + s0) + (2 : k)⁻¹ • (1 - s0) := by abel
      _ = 1 := h1
  have hp00 : p0 * p0 = p0 := by
    dsimp only [p0]
    rw [smul_mul_smul_comm, he0_sq, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have hp02 : p0 * p2 = 0 := by
    dsimp only [p0, p2]
    rw [smul_mul_smul_comm, mul_sub, mul_one, he0s0, sub_self, smul_zero]
  have hp20 : p2 * p0 = 0 := by
    dsimp only [p0, p2]
    rw [smul_mul_smul_comm, sub_mul, one_mul, hs0e0, sub_self, smul_zero]
  have hp01 : p0 * p1 = 0 := by
    dsimp only [p0, p1]
    rw [mul_sub, smul_mul_smul_comm, mul_add, mul_one, he0s0]
    have h2 : (e0 + e0) = (2 : k) • e0 := by rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [h2, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    change d⁻¹ • e0 - p0 * p0 = 0
    rw [hp00, sub_self]
  have hp10 : p1 * p0 = 0 := by
    dsimp only [p0, p1]
    rw [sub_mul, smul_mul_smul_comm, add_mul, one_mul, hs0e0]
    have h2 : (e0 + e0) = (2 : k) • e0 := by rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [h2, smul_smul, mul_comm (2 : k)⁻¹ d⁻¹, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    change d⁻¹ • e0 - p0 * p0 = 0
    rw [hp00, sub_self]
  have hp22 : p2 * p2 = p2 := by
    dsimp only [p2]
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hs0_sq]
    have h : (1 : A) - s0 - (s0 - 1) = (2 : k) • ((1 : A) - s0) := by
      rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hp12 : p1 * p2 = 0 := by
    dsimp only [p1]
    rw [sub_mul, show d⁻¹ • e0 = p0 from rfl, hp02, sub_zero]
    dsimp only [p2]
    rw [smul_mul_smul_comm, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hs0_sq]
    have : (1 : A) - s0 + (s0 - 1) = 0 := by abel
    rw [this, smul_zero]
  have hp21 : p2 * p1 = 0 := by
    dsimp only [p1]
    rw [mul_sub, show d⁻¹ • e0 = p0 from rfl, hp20, sub_zero]
    dsimp only [p2]
    rw [smul_mul_smul_comm, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hs0_sq]
    have : (1 : A) + s0 - (s0 + 1) = 0 := by abel
    rw [this, smul_zero]
  have hp11 : p1 * p1 = p1 := by
    have h := congrArg (p1 * ·) hsum_p
    rw [mul_one, mul_add, mul_add, hp10, hp12, zero_add, add_zero] at h
    exact h
  -- Algebra homomorphisms χ0, χ1, χ2 : A →ₐ[k] k
  have hne_ie : BrauerDiagram.id 2 ≠ e0D := fun heq => by
    have := congrArg (fun u => u.toFun (Sum.inl 0)) heq
    simp [BrauerDiagram.id, e0D, eDiag] at this
  have hne_se : s0D ≠ e0D := fun heq => by
    have := congrArg (fun u => u.toFun (Sum.inl 0)) heq
    simp [s0D, permDiagram, e0D, eDiag] at this
  have hmul_s0s0 : BrauerDiagram.comp s0D s0D = BrauerDiagram.id 2 ∧ BrauerDiagram.loops s0D s0D = 0 := by
    have ⟨hc, hl⟩ := permDiagram_comp_and_loops (Equiv.swap (0 : Fin 2) 1) (Equiv.swap 0 1)
    rw [Equiv.swap_mul_self, permDiagram_one] at hc
    exact ⟨hc, hl⟩
  have hmul_s0e0 : BrauerDiagram.comp s0D e0D = e0D ∧ BrauerDiagram.loops s0D e0D = 0 :=
    comp_swap_top_cup e0D (i := 0) (j := 1) (by decide) (by simp [e0D, eDiag])
  have hmul_e0s0 : BrauerDiagram.comp e0D s0D = e0D ∧ BrauerDiagram.loops e0D s0D = 0 :=
    comp_swap_bot_cap e0D (i := 0) (j := 1) (by decide) (by simp [e0D, eDiag])
  have hmul_e0e0 : BrauerDiagram.comp e0D e0D = e0D ∧ BrauerDiagram.loops e0D e0D = 1 :=
    eDiag_comp_self (0 : Fin 2) 1 (by decide)
  let χ0 : A →ₐ[k] k := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (fun x : BrauerDiagram 2 => if x = e0D then d else 1), by
      intro a b h; cases h with
      | one => simp [hne_ie]
      | mul x y =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rcases brauerDiagram_two_cases x with rfl | rfl | rfl <;>
        rcases brauerDiagram_two_cases y with rfl | rfl | rfl
        · rw [(id_comp_and_loops _).1, (id_comp_and_loops _).2]; simp [hne_ie]
        · rw [(id_comp_and_loops _).1, (id_comp_and_loops _).2]; simp [hne_ie, hne_se, s0D]
        · rw [(id_comp_and_loops _).1, (id_comp_and_loops _).2]; simp [hne_ie, e0D]
        · rw [(comp_id_and_loops _).1, (comp_id_and_loops _).2]; simp [hne_ie, hne_se, s0D]
        · change (if s0D = e0D then d else 1) * (if s0D = e0D then d else 1) =
            d ^ BrauerDiagram.loops s0D s0D • (if BrauerDiagram.comp s0D s0D = e0D then d else 1)
          rw [hmul_s0s0.1, hmul_s0s0.2]; simp [hne_ie, hne_se]
        · change (if s0D = e0D then d else 1) * (if e0D = e0D then d else 1) =
            d ^ BrauerDiagram.loops s0D e0D • (if BrauerDiagram.comp s0D e0D = e0D then d else 1)
          rw [hmul_s0e0.1, hmul_s0e0.2]; simp [hne_se]
        · rw [(comp_id_and_loops _).1, (comp_id_and_loops _).2]; simp [hne_ie, e0D]
        · change (if e0D = e0D then d else 1) * (if s0D = e0D then d else 1) =
            d ^ BrauerDiagram.loops e0D s0D • (if BrauerDiagram.comp e0D s0D = e0D then d else 1)
          rw [hmul_e0s0.1, hmul_e0s0.2]; simp [hne_se]
        · change (if e0D = e0D then d else 1) * (if e0D = e0D then d else 1) =
            d ^ BrauerDiagram.loops e0D e0D • (if BrauerDiagram.comp e0D e0D = e0D then d else 1)
          rw [hmul_e0e0.1, hmul_e0e0.2]; simp⟩
  let χ1 : A →ₐ[k] k := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (fun x : BrauerDiagram 2 => if x = e0D then (0 : k) else 1), by
      intro a b h; cases h with
      | one => simp [hne_ie]
      | mul x y =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rcases brauerDiagram_two_cases x with rfl | rfl | rfl <;>
        rcases brauerDiagram_two_cases y with rfl | rfl | rfl
        · rw [(id_comp_and_loops _).1, (id_comp_and_loops _).2]; simp [hne_ie]
        · rw [(id_comp_and_loops _).1, (id_comp_and_loops _).2]; simp [hne_ie, hne_se, s0D]
        · rw [(id_comp_and_loops _).1, (id_comp_and_loops _).2]; simp [hne_ie, e0D]
        · rw [(comp_id_and_loops _).1, (comp_id_and_loops _).2]; simp [hne_ie, hne_se, s0D]
        · change (if s0D = e0D then (0 : k) else 1) * (if s0D = e0D then 0 else 1) =
            d ^ BrauerDiagram.loops s0D s0D • (if BrauerDiagram.comp s0D s0D = e0D then 0 else 1)
          rw [hmul_s0s0.1, hmul_s0s0.2]; simp [hne_ie, hne_se]
        · change (if s0D = e0D then (0 : k) else 1) * (if e0D = e0D then 0 else 1) =
            d ^ BrauerDiagram.loops s0D e0D • (if BrauerDiagram.comp s0D e0D = e0D then 0 else 1)
          rw [hmul_s0e0.1, hmul_s0e0.2]; simp [hne_se]
        · rw [(comp_id_and_loops _).1, (comp_id_and_loops _).2]; simp [hne_ie, e0D]
        · change (if e0D = e0D then (0 : k) else 1) * (if s0D = e0D then 0 else 1) =
            d ^ BrauerDiagram.loops e0D s0D • (if BrauerDiagram.comp e0D s0D = e0D then 0 else 1)
          rw [hmul_e0s0.1, hmul_e0s0.2]; simp [hne_se]
        · change (if e0D = e0D then (0 : k) else 1) * (if e0D = e0D then 0 else 1) =
            d ^ BrauerDiagram.loops e0D e0D • (if BrauerDiagram.comp e0D e0D = e0D then 0 else 1)
          rw [hmul_e0e0.1, hmul_e0e0.2]; simp⟩
  let χ2 : A →ₐ[k] k := signChar k 2 d
  -- Values of χ0, χ1, χ2 on p0, p1, p2
  have hχ0_s0 : χ0 s0 = 1 := by
    dsimp only [χ0, s0, BrauerAlgebra.ofDiagram]
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, if_neg hne_se]
  have hχ0_e0 : χ0 e0 = d := by
    dsimp only [χ0, e0, BrauerAlgebra.ofDiagram]
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, if_pos rfl]
  have hχ1_s0 : χ1 s0 = 1 := by
    dsimp only [χ1, s0, BrauerAlgebra.ofDiagram]
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, if_neg hne_se]
  have hχ1_e0 : χ1 e0 = 0 := by
    dsimp only [χ1, e0, BrauerAlgebra.ofDiagram]
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, if_pos rfl]
  have hχ2_s0 : χ2 s0 = -1 := by
    have := signChar_perm k 2 d (Equiv.swap (0 : Fin 2) 1)
    rw [Equiv.Perm.sign_swap (by decide)] at this
    simpa [χ2, s0, s0D] using this
  have hχ2_e0 : χ2 e0 = 0 := by
    apply signChar_nonperm k 2 d e0D
    rintro ⟨σ, hσ⟩
    have := congrArg (fun u => u.toFun (Sum.inl 0)) hσ
    simp [e0D, eDiag, permDiagram] at this
  have hχ0p0 : χ0 p0 = 1 := by simp [p0, hχ0_e0, inv_mul_cancel₀ hd]
  have hχ0p1 : χ0 p1 = 0 := by
    simp only [p1, map_sub, map_smul, map_add, map_one, hχ0_s0, hχ0_e0, smul_eq_mul]
    field_simp; ring
  have hχ0p2 : χ0 p2 = 0 := by simp [p2, hχ0_s0]
  have hχ1p0 : χ1 p0 = 0 := by simp [p0, hχ1_e0]
  have hχ1p1 : χ1 p1 = 1 := by
    simp only [p1, map_sub, map_smul, map_add, map_one, hχ1_s0, hχ1_e0, smul_eq_mul]
    field_simp; ring
  have hχ1p2 : χ1 p2 = 0 := by simp [p2, hχ1_s0]
  have hχ2p0 : χ2 p0 = 0 := by simp [p0, hχ2_e0]
  have hχ2p1 : χ2 p1 = 0 := by simp [p1, hχ2_s0, hχ2_e0]
  have hχ2p2 : χ2 p2 = 1 := by
    simp only [p2, map_smul, map_sub, map_one, hχ2_s0, smul_eq_mul]
    field_simp; ring
  -- Decomposition: every a : A equals χ0 a • p0 + χ1 a • p1 + χ2 a • p2
  have hdecomp : ∀ a : A, a = χ0 a • p0 + χ1 a • p1 + χ2 a • p2 := by
    have hlin : (χ0.toLinearMap.smulRight p0 + χ1.toLinearMap.smulRight p1 +
        χ2.toLinearMap.smulRight p2) = LinearMap.id := by
      -- Check on basis diagrams id, s0D, e0D via diagLinearEquiv!
      ext a
      have ha : a = (diagLinearEquiv k 2 d).symm (diagLinearEquiv k 2 d a) :=
        ((diagLinearEquiv k 2 d).symm_apply_apply a).symm
      rw [ha]
      generalize diagLinearEquiv k 2 d a = f
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
      | single x r =>
        have hsym : (diagLinearEquiv k 2 d).symm (Finsupp.single x r) =
            r • BrauerAlgebra.ofDiagram k 2 d x := by
          apply (diagLinearEquiv k 2 d).injective
          rw [LinearEquiv.apply_symm_apply, map_smul, diagLinearEquiv_ofDiagram, Finsupp.smul_single,
            smul_eq_mul, mul_one]
        rw [hsym, map_smul, LinearMap.id_apply]
        congr 1
        simp only [LinearMap.add_apply, LinearMap.smulRight_apply, AlgHom.toLinearMap_apply]
        rcases brauerDiagram_two_cases x with rfl | rfl | rfl
        · rw [ofDiagram_id, map_one, map_one, map_one, one_smul, one_smul, one_smul, hsum_p]
        · change χ0 s0 • p0 + χ1 s0 • p1 + χ2 s0 • p2 = s0
          rw [hχ0_s0, hχ1_s0, hχ2_s0, one_smul, one_smul, neg_one_smul k p2]
          dsimp only [p0, p1, p2]
          have : (2 : k)⁻¹ • ((1 : A) + s0) - (2 : k)⁻¹ • ((1 : A) - s0) = s0 := by
            have hsub : (2 : k)⁻¹ • ((1 : A) + s0) - (2 : k)⁻¹ • ((1 : A) - s0) =
                (2 : k)⁻¹ • (((1 : A) + s0) - ((1 : A) - s0)) := (smul_sub (2 : k)⁻¹ _ _).symm
            rw [hsub]
            have h2s : (1 : A) + s0 - ((1 : A) - s0) = (2 : k) • s0 := by
              rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]; abel
            rw [h2s, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
          calc d⁻¹ • e0 + ((2 : k)⁻¹ • (1 + s0) - d⁻¹ • e0) + -((2 : k)⁻¹ • (1 - s0))
              = (2 : k)⁻¹ • (1 + s0) - (2 : k)⁻¹ • (1 - s0) := by abel
            _ = s0 := this
        · change χ0 e0 • p0 + χ1 e0 • p1 + χ2 e0 • p2 = e0
          rw [hχ0_e0, hχ1_e0, hχ2_e0, zero_smul, zero_smul, add_zero, add_zero]
          dsimp only [p0]
          rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    intro a; exact (LinearMap.congr_fun hlin a).symm
  -- Build ZMod 3 dual Hopf algebra structure on {p0, p1, p2}!
  let t0 : A ⊗[k] A := p0 ⊗ₜ[k] p0 + p1 ⊗ₜ[k] p2 + p2 ⊗ₜ[k] p1
  let t1 : A ⊗[k] A := p0 ⊗ₜ[k] p1 + p1 ⊗ₜ[k] p0 + p2 ⊗ₜ[k] p2
  let t2 : A ⊗[k] A := p0 ⊗ₜ[k] p2 + p2 ⊗ₜ[k] p0 + p1 ⊗ₜ[k] p1
  have ht00 : t0 * t0 = t0 := by
    simp only [t0, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht11 : t1 * t1 = t1 := by
    simp only [t1, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht22 : t2 * t2 = t2 := by
    simp only [t2, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht01 : t0 * t1 = 0 := by
    simp only [t0, t1, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht10 : t1 * t0 = 0 := by
    simp only [t0, t1, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht02 : t0 * t2 = 0 := by
    simp only [t0, t2, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht20 : t2 * t0 = 0 := by
    simp only [t0, t2, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht12 : t1 * t2 = 0 := by
    simp only [t1, t2, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have ht21 : t2 * t1 = 0 := by
    simp only [t1, t2, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  have hsum_t : t0 + t1 + t2 = 1 := by
    have h1 : (1 : A ⊗[k] A) = (p0 + p1 + p2) ⊗ₜ[k] (p0 + p1 + p2) := by
      rw [hsum_p]; rfl
    rw [h1]
    simp only [t0, t1, t2, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  let Δ : A →ₐ[k] A ⊗[k] A :=
    { toFun := fun a => χ0 a • t0 + χ1 a • t1 + χ2 a • t2
      map_one' := by simp [hsum_t]
      map_mul' := fun a b => by
        simp only [add_mul, mul_add, smul_mul_smul_comm, ht00, ht11, ht22, ht01, ht10, ht02, ht20,
          ht12, ht21, smul_zero, add_zero, zero_add, map_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp only [map_add, add_smul]; abel
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        simp only [map_smul, map_one, smul_eq_mul, mul_one, ← smul_add, hsum_t] }
  let S : A →ₗ[k] A :=
    χ0.toLinearMap.smulRight p0 + χ2.toLinearMap.smulRight p1 + χ1.toLinearMap.smulRight p2
  have hΔp0 : Δ p0 = t0 := by simp [Δ, hχ0p0, hχ1p0, hχ2p0]
  have hΔp1 : Δ p1 = t1 := by simp [Δ, hχ0p1, hχ1p1, hχ2p1]
  have hΔp2 : Δ p2 = t2 := by simp [Δ, hχ0p2, hχ1p2, hχ2p2]
  have hSp0 : S p0 = p0 := by simp [S, hχ0p0, hχ1p0, hχ2p0]
  have hSp1 : S p1 = p2 := by simp [S, hχ0p1, hχ1p1, hχ2p1]
  have hSp2 : S p2 = p1 := by simp [S, hχ0p2, hχ1p2, hχ2p2]
  have hco : ∀ x ∈ ({p0, p1, p2} : Set A),
      (((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
          (Algebra.TensorProduct.map Δ (AlgHom.id k A))).comp Δ) x =
        ((Algebra.TensorProduct.map (AlgHom.id k A) Δ).comp Δ) x := by
    rintro x (rfl | rfl | rfl)
    · simp only [AlgHom.comp_apply, hΔp0, t0, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hΔp0, hΔp1, hΔp2, t1, t2, TensorProduct.add_tmul, TensorProduct.tmul_add,
        AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul]; abel
    · simp only [AlgHom.comp_apply, hΔp1, t1, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hΔp0, hΔp1, hΔp2, t0, t2, TensorProduct.add_tmul, TensorProduct.tmul_add,
        AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul]; abel
    · simp only [AlgHom.comp_apply, hΔp2, t2, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hΔp0, hΔp1, hΔp2, t0, t1, TensorProduct.add_tmul, TensorProduct.tmul_add,
        AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul]; abel
  have hlid_p : ∀ x ∈ ({p0, p1, p2} : Set A),
      (((Algebra.TensorProduct.lid k A).toAlgHom.comp
          (Algebra.TensorProduct.map χ0 (AlgHom.id k A))).comp Δ) x = x := by
    rintro x (rfl | rfl | rfl)
    · simp only [AlgHom.comp_apply, hΔp0, t0, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hχ0p0, hχ0p1, hχ0p2, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.lid_tmul, one_smul, zero_smul, add_zero, zero_add]
    · simp only [AlgHom.comp_apply, hΔp1, t1, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hχ0p0, hχ0p1, hχ0p2, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.lid_tmul, one_smul, zero_smul, add_zero, zero_add]
    · simp only [AlgHom.comp_apply, hΔp2, t2, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hχ0p0, hχ0p1, hχ0p2, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.lid_tmul, one_smul, zero_smul, add_zero, zero_add]
  have hrid_p : ∀ x ∈ ({p0, p1, p2} : Set A),
      (((Algebra.TensorProduct.rid k k A).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k A) χ0)).comp Δ) x = x := by
    rintro x (rfl | rfl | rfl)
    · simp only [AlgHom.comp_apply, hΔp0, t0, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hχ0p0, hχ0p1, hχ0p2, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.rid_tmul, one_smul, zero_smul, add_zero, zero_add]
    · simp only [AlgHom.comp_apply, hΔp1, t1, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hχ0p0, hχ0p1, hχ0p2, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.rid_tmul, one_smul, zero_smul, add_zero, zero_add]
    · simp only [AlgHom.comp_apply, hΔp2, t2, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hχ0p0, hχ0p1, hχ0p2, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.rid_tmul, one_smul, zero_smul, add_zero, zero_add]
  have hantL_p : ∀ x ∈ ({p0, p1, p2} : Set A),
      (LinearMap.mul' k A ∘ₗ S.rTensor A ∘ₗ Δ.toLinearMap) x =
        (Algebra.linearMap k A ∘ₗ χ0.toLinearMap) x := by
    rintro x (rfl | rfl | rfl)
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔp0, t0, map_add,
        LinearMap.rTensor_tmul, hSp0, hSp1, hSp2, LinearMap.mul'_apply, hp00, hp11, hp22,
        hχ0p0, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, one_smul]
      rw [add_right_comm]; exact hsum_p
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔp1, t1, map_add,
        LinearMap.rTensor_tmul, hSp0, hSp1, hSp2, LinearMap.mul'_apply, hp01, hp20, hp12,
        hχ0p1, Algebra.linearMap_apply, map_zero, add_zero]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔp2, t2, map_add,
        LinearMap.rTensor_tmul, hSp0, hSp1, hSp2, LinearMap.mul'_apply, hp02, hp10, hp21,
        hχ0p2, Algebra.linearMap_apply, map_zero, add_zero]
  have hantR_p : ∀ x ∈ ({p0, p1, p2} : Set A),
      (LinearMap.mul' k A ∘ₗ S.lTensor A ∘ₗ Δ.toLinearMap) x =
        (Algebra.linearMap k A ∘ₗ χ0.toLinearMap) x := by
    rintro x (rfl | rfl | rfl)
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔp0, t0, map_add,
        LinearMap.lTensor_tmul, hSp0, hSp1, hSp2, LinearMap.mul'_apply, hp00, hp11, hp22,
        hχ0p0, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, one_smul]
      exact hsum_p
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔp1, t1, map_add,
        LinearMap.lTensor_tmul, hSp0, hSp1, hSp2, LinearMap.mul'_apply, hp02, hp10, hp21,
        hχ0p1, Algebra.linearMap_apply, map_zero, add_zero]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔp2, t2, map_add,
        LinearMap.lTensor_tmul, hSp0, hSp1, hSp2, LinearMap.mul'_apply, hp01, hp20, hp12,
        hχ0p2, Algebra.linearMap_apply, map_zero, add_zero]
  refine ⟨Δ, χ0, S, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply AlgHom.ext; intro a
    conv_lhs => rw [hdecomp a]
    conv_rhs => rw [hdecomp a]
    simp only [map_add, map_smul]
    rw [hco p0 (by simp), hco p1 (by simp), hco p2 (by simp)]
  · apply AlgHom.ext; intro a
    conv_lhs => rw [hdecomp a]
    conv_rhs => rw [AlgHom.id_apply, hdecomp a]
    simp only [map_add, map_smul]
    rw [hlid_p p0 (by simp), hlid_p p1 (by simp), hlid_p p2 (by simp)]
  · apply AlgHom.ext; intro a
    conv_lhs => rw [hdecomp a]
    conv_rhs => rw [AlgHom.id_apply, hdecomp a]
    simp only [map_add, map_smul]
    rw [hrid_p p0 (by simp), hrid_p p1 (by simp), hrid_p p2 (by simp)]
  · ext a
    conv_lhs => rw [hdecomp a]
    conv_rhs => rw [hdecomp a]
    simp only [map_add, map_smul]
    rw [hantL_p p0 (by simp), hantL_p p1 (by simp), hantL_p p2 (by simp)]
  · ext a
    conv_lhs => rw [hdecomp a]
    conv_rhs => rw [hdecomp a]
    simp only [map_add, map_smul]
    rw [hantR_p p0 (by simp), hantR_p p1 (by simp), hantR_p p2 (by simp)]

noncomputable def trivChar (R : Type) [CommRing R] (n : ℕ) (d : R) :
    BrauerAlgebra R n d →ₐ[R] R := by
  classical
  let f : BrauerDiagram n → R := fun x =>
    if ∃ σ : Equiv.Perm (Fin n), x = permDiagram σ then 1 else 0
  refine RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, ?_⟩
  intro a b h; cases h with
  | one =>
    simp only [FreeAlgebra.lift_ι_apply, map_one, f]
    have h1 : ∃ σ : Equiv.Perm (Fin n), BrauerDiagram.id n = permDiagram σ :=
      ⟨1, (permDiagram_one n).symm⟩
    rw [if_pos h1]
  | mul x y =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f]
    rcases isPerm_or_cups_caps x with ⟨σ, rfl⟩ | ⟨⟨i, j, hij, hcup⟩, _⟩
    · rcases isPerm_or_cups_caps y with ⟨τ, rfl⟩ | ⟨_, ⟨i, j, hij, hcap⟩⟩
      · have ⟨hc, hl⟩ := permDiagram_comp_and_loops σ τ
        rw [hc, hl, pow_zero, one_smul, if_pos ⟨σ, rfl⟩, if_pos ⟨τ, rfl⟩, if_pos ⟨σ * τ, rfl⟩, mul_one]
      · have hy : ¬ ∃ τ, y = permDiagram τ := by rintro ⟨τ, rfl⟩; simp [permDiagram] at hcap
        have hxy : ¬ ∃ τ, BrauerDiagram.comp (permDiagram σ) y = permDiagram τ := by
          rintro ⟨τ, hτ⟩
          have := comp_preserves_bot_cap (permDiagram σ) y hij hcap
          rw [hτ] at this; simp [permDiagram] at this
        rw [if_neg hy, if_neg hxy, mul_zero, smul_zero]
    · have hx : ¬ ∃ σ, x = permDiagram σ := by rintro ⟨σ, rfl⟩; simp [permDiagram] at hcup
      have hxy : ¬ ∃ τ, BrauerDiagram.comp x y = permDiagram τ := by
        rintro ⟨τ, hτ⟩
        have := comp_preserves_top_cup x y hij hcup
        rw [hτ] at this; simp [permDiagram] at this
      rw [if_neg hx, if_neg hxy, zero_mul, smul_zero]

lemma trivChar_perm (R : Type) [CommRing R] (n : ℕ) (d : R) (σ : Equiv.Perm (Fin n)) :
    trivChar R n d (BrauerAlgebra.ofDiagram R n d (permDiagram σ)) = 1 := by
  classical
  dsimp only [trivChar, BrauerAlgebra.ofDiagram]
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, if_pos ⟨σ, rfl⟩]

lemma trivChar_nonperm (R : Type) [CommRing R] (n : ℕ) (d : R) (x : BrauerDiagram n)
    (hx : ¬ ∃ σ : Equiv.Perm (Fin n), x = permDiagram σ) :
    trivChar R n d (BrauerAlgebra.ofDiagram R n d x) = 0 := by
  classical
  simp only [trivChar, BrauerAlgebra.ofDiagram, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, if_neg hx]

-- Key 3-strand relations for n ≥ 3!
lemma e0_e1_comp_and_loops {n : ℕ} (hn : 3 ≤ n) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let e0 := eDiag n i0 i1 (by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega)
    let e1 := eDiag n i1 i2 (by intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega)
    BrauerDiagram.loops e0 e1 = 0 ∧
    (∀ x : BrauerDiagram n, x.toFun (Sum.inl i0) = Sum.inl i1 →
      BrauerDiagram.comp (BrauerDiagram.comp e0 e1) x = x ∧
      BrauerDiagram.loops (BrauerDiagram.comp e0 e1) x = 0) ∧
    (BrauerDiagram.comp (BrauerDiagram.comp (permDiagram (Equiv.swap i0 i1)) e1) e0 =
      BrauerDiagram.comp (permDiagram (Equiv.swap i1 i2)) e0 ∧
     BrauerDiagram.loops (permDiagram (Equiv.swap i0 i1)) e1 = 0 ∧
     BrauerDiagram.loops (BrauerDiagram.comp (permDiagram (Equiv.swap i0 i1)) e1) e0 = 0 ∧
     BrauerDiagram.loops (permDiagram (Equiv.swap i1 i2)) e0 = 0) := by
  intro i0 i1 i2 e0 e1
  have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h12 : i1 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
  have h02 : i0 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
  -- Explicit description of e01 := comp e0 e1
  set e01 := BrauerDiagram.comp e0 e1
  have he01_loops : BrauerDiagram.loops e0 e1 = 0 := by
    apply loops_eq_zero_of_all_reach_ext
    rintro ⟨b, x⟩
    cases b with
    | false =>
      cases x with
      | inl k => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
      | inr k =>
        by_cases hk0 : k = i0
        · subst hk0
          exact ⟨(true, Sum.inr i0),
            Relation.EqvGen.trans _ (true, Sum.inl i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
              (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e1, eDiag, h01, h02]))), rfl⟩
        · by_cases hk1 : k = i1
          · subst hk1
            exact ⟨(true, Sum.inr i0),
              Relation.EqvGen.trans _ (false, Sum.inr i0) _
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, h01.symm])))
                (Relation.EqvGen.trans _ (true, Sum.inl i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e1, eDiag, h01, h02])))), rfl⟩
          · exact ⟨(false, Sum.inl k),
              Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, hk0, hk1])), rfl⟩
    | true =>
      cases x with
      | inr k => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
      | inl k =>
        by_cases hk1 : k = i1
        · subst hk1
          exact ⟨(true, Sum.inr i0),
            Relation.EqvGen.trans _ (false, Sum.inr i1) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
              (Relation.EqvGen.trans _ (false, Sum.inr i0) _
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, h01.symm])))
                (Relation.EqvGen.trans _ (true, Sum.inl i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e1, eDiag, h01, h02]))))), rfl⟩
        · by_cases hk2 : k = i2
          · subst hk2
            exact ⟨(false, Sum.inl i2),
              Relation.EqvGen.trans _ (false, Sum.inr i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, h02.symm, h12.symm]))), rfl⟩
          · exact ⟨(true, Sum.inr k),
              Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e1, eDiag, hk1, hk2])), rfl⟩
  have he01_inl0 : e01.toFun (Sum.inl i0) = Sum.inl i1 :=
    comp_preserves_top_cup e0 e1 h01 (by simp [e0, eDiag])
  have he01_inl1 : e01.toFun (Sum.inl i1) = Sum.inl i0 := by rw [← he01_inl0, e01.invol]
  have he01_inr1 : e01.toFun (Sum.inr i1) = Sum.inr i2 :=
    comp_preserves_bot_cap e0 e1 h12 (by simp [e1, eDiag])
  have he01_inr2 : e01.toFun (Sum.inr i2) = Sum.inr i1 := by rw [← he01_inr1, e01.invol]
  have he01_inl2 : e01.toFun (Sum.inl i2) = Sum.inr i0 := by
    apply comp_toFun_eq e0 e1 (Sum.inl i2) (Sum.inr i0) (by simp)
    exact Relation.EqvGen.trans _ (false, Sum.inr i2) _
      (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, extEmbed, h02.symm, h12.symm])))
      (Relation.EqvGen.trans _ (true, Sum.inl i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
        (Relation.EqvGen.trans _ (true, Sum.inl i1) _
          (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e1, eDiag, h12.symm])))
          (Relation.EqvGen.trans _ (false, Sum.inr i1) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.trans _ (false, Sum.inr i0) _
              (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, h01.symm])))
              (Relation.EqvGen.trans _ (true, Sum.inl i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e1, eDiag, extEmbed, h01, h02]))))))))
  have he01_inr0 : e01.toFun (Sum.inr i0) = Sum.inl i2 := by rw [← he01_inl2, e01.invol]
  have he01_other_inl : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → k ≠ i2 → e01.toFun (Sum.inl k) = Sum.inr k := by
    intro k hk0 hk1 hk2
    apply comp_toFun_eq e0 e1 (Sum.inl k) (Sum.inr k) (by simp)
    exact Relation.EqvGen.trans _ (false, Sum.inr k) _
      (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, extEmbed, hk0, hk1])))
      (Relation.EqvGen.trans _ (true, Sum.inl k) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
        (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e1, eDiag, extEmbed, hk1, hk2]))))
  have he01_other_inr : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → k ≠ i2 → e01.toFun (Sum.inr k) = Sum.inl k := by
    intro k hk0 hk1 hk2; rw [← he01_other_inl k hk0 hk1 hk2, e01.invol]
  refine ⟨he01_loops, ?_, ?_⟩
  · -- For any x with x (inl i0) = inl i1: comp e01 x = x and loops e01 x = 0!
    intro x hx01
    have hx10 : x.toFun (Sum.inl i1) = Sum.inl i0 := by rw [← hx01, x.invol]
    -- Key chain in (e01, x): (false, inl i2) ~ (true, inl i2)
    have hchain2 : equivRel (α₂ e01 x) β₂ (false, Sum.inl i2) (true, Sum.inl i2) :=
      Relation.EqvGen.trans _ (false, Sum.inr i0) _
        (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_inl2])))
        (Relation.EqvGen.trans _ (true, Sum.inl i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.trans _ (true, Sum.inl i1) _
            (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hx01])))
            (Relation.EqvGen.trans _ (false, Sum.inr i1) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
              (Relation.EqvGen.trans _ (false, Sum.inr i2) _
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_inr1])))
                (Relation.EqvGen.rel _ _ (Or.inr rfl))))))
    have hchain_k : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → k ≠ i2 →
        equivRel (α₂ e01 x) β₂ (false, Sum.inl k) (true, Sum.inl k) := fun k hk0 hk1 hk2 =>
      Relation.EqvGen.trans _ (false, Sum.inr k) _
        (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_other_inl k hk0 hk1 hk2])))
        (Relation.EqvGen.rel _ _ (Or.inr rfl))
    have hchain_all : ∀ k : Fin n, k ≠ i0 → k ≠ i1 →
        equivRel (α₂ e01 x) β₂ (false, Sum.inl k) (true, Sum.inl k) := fun k hk0 hk1 => by
      by_cases hk2 : k = i2
      · subst hk2; exact hchain2
      · exact hchain_k k hk0 hk1 hk2
    constructor
    · apply BrauerDiagram_ext; funext z
      apply comp_toFun_eq e01 x z (x.toFun z) (x.no_fixed z)
      cases z with
      | inl k =>
        by_cases hk0 : k = i0
        · subst hk0; rw [hx01]; exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, he01_inl0]))
        · by_cases hk1 : k = i1
          · subst hk1; rw [hx10]; exact Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, he01_inl1]))
          · have h1 : equivRel (α₂ e01 x) β₂ (false, Sum.inl k) (true, x.toFun (Sum.inl k)) :=
              Relation.EqvGen.trans _ (true, Sum.inl k) _ (hchain_all k hk0 hk1)
                (Relation.EqvGen.rel _ _ (Or.inl rfl))
            cases hx : x.toFun (Sum.inl k) with
            | inr m => rw [hx] at h1; exact h1
            | inl m =>
              rw [hx] at h1
              have hm0 : m ≠ i0 := fun h => hk1 (by
                have := congrArg x.toFun hx; rw [x.invol, h, hx01] at this; exact Sum.inl.inj this)
              have hm1 : m ≠ i1 := fun h => hk0 (by
                have := congrArg x.toFun hx; rw [x.invol, h, hx10] at this; exact Sum.inl.inj this)
              exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (hchain_all m hm0 hm1))
      | inr k =>
        have h1 : equivRel (α₂ e01 x) β₂ (true, Sum.inr k) (true, x.toFun (Sum.inr k)) :=
          Relation.EqvGen.rel _ _ (Or.inl rfl)
        cases hx : x.toFun (Sum.inr k) with
        | inr m => rw [hx] at h1; exact h1
        | inl m =>
          rw [hx] at h1
          have hm0 : m ≠ i0 := fun h => by
            have := congrArg x.toFun hx; rw [x.invol, h, hx01] at this; exact Sum.inr_ne_inl this
          have hm1 : m ≠ i1 := fun h => by
            have := congrArg x.toFun hx; rw [x.invol, h, hx10] at this; exact Sum.inr_ne_inl this
          exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (hchain_all m hm0 hm1))
    · apply loops_eq_zero_of_all_reach_ext
      rintro ⟨b, z⟩
      cases b with
      | false =>
        cases z with
        | inl k => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
        | inr k =>
          by_cases hk0 : k = i0
          · subst hk0
            exact ⟨(false, Sum.inl i2), Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_inr0])), rfl⟩
          · by_cases hk1 : k = i1
            · subst hk1
              exact ⟨(false, Sum.inl i2),
                Relation.EqvGen.trans _ (false, Sum.inr i2) _
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_inr1])))
                  (Relation.EqvGen.trans _ (true, Sum.inl i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.symm _ _ hchain2)), rfl⟩
            · by_cases hk2 : k = i2
              · subst hk2
                exact ⟨(false, Sum.inl i2),
                  Relation.EqvGen.trans _ (true, Sum.inl i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.symm _ _ hchain2), rfl⟩
              · exact ⟨(false, Sum.inl k),
                  Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_other_inr k hk0 hk1 hk2])), rfl⟩
      | true =>
        cases z with
        | inr k => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
        | inl k =>
          by_cases hk0 : k = i0
          · subst hk0
            exact ⟨(false, Sum.inl i2),
              Relation.EqvGen.trans _ (false, Sum.inr i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_inr0]))), rfl⟩
          · by_cases hk1 : k = i1
            · subst hk1
              exact ⟨(false, Sum.inl i2),
                Relation.EqvGen.trans _ (true, Sum.inl i0) _
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hx10])))
                  (Relation.EqvGen.trans _ (false, Sum.inr i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, he01_inr0])))), rfl⟩
            · exact ⟨(false, Sum.inl k), Relation.EqvGen.symm _ _ (hchain_all k hk0 hk1), rfl⟩
  · -- Mixed relation: s0 * e1 * e0 = s1 * e0, all with 0 loops!
    have hL1 := (comp_perm_left_and_loops (Equiv.swap i0 i1) e1).2.2
    have hR1 := (comp_perm_left_and_loops (Equiv.swap i1 i2) e0).2.2
    -- Notice comp (comp (s0) e1) e0 = comp (s0) (comp e1 e0) by associativity!
    -- Even better: directly prove comp (comp (permDiagram (swap i0 i1)) e1) e0 = comp (permDiagram (swap i1 i2)) e0
    -- AND loops (comp (permDiagram (swap i0 i1)) e1) e0 = 0!
    -- Wait: let s0e1 := comp (permDiagram (swap i0 i1)) e1.
    -- s0e1 has: inl i0 ↔ inl i2, inl i1 ↔ inr i0, inr i1 ↔ inr i2, inl k ↔ inr k (k ∉ {0,1,2})!
    -- Wait: by comp_assoc_and_loops, we can use e1 * e0 + s0, OR direct check!
    -- Let's check direct: compute s0e1 using comp_perm_left_and_loops!
    have ⟨htop, hbot, _⟩ := comp_perm_left_and_loops (Equiv.swap i0 i1) e1
    set s0e1 := BrauerDiagram.comp (permDiagram (Equiv.swap i0 i1)) e1
    have hs0e1_inl0 : s0e1.toFun (Sum.inl i0) = Sum.inl i2 := by
      rw [htop i0]; simp [Equiv.swap_apply_left, e1, eDiag, h01.symm, h12,
        Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    have hs0e1_inl2 : s0e1.toFun (Sum.inl i2) = Sum.inl i0 := by rw [← hs0e1_inl0, s0e1.invol]
    have hs0e1_inl1 : s0e1.toFun (Sum.inl i1) = Sum.inr i0 := by
      rw [htop i1]; simp [Equiv.swap_apply_right, e1, eDiag, h01, h02]
    have hs0e1_inr0 : s0e1.toFun (Sum.inr i0) = Sum.inl i1 := by rw [← hs0e1_inl1, s0e1.invol]
    have hs0e1_inr1 : s0e1.toFun (Sum.inr i1) = Sum.inr i2 := by
      rw [hbot i1]; simp [e1, eDiag]
    have hs0e1_inr2 : s0e1.toFun (Sum.inr i2) = Sum.inr i1 := by rw [← hs0e1_inr1, s0e1.invol]
    have hs0e1_other_inl : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → k ≠ i2 → s0e1.toFun (Sum.inl k) = Sum.inr k := by
      intro k hk0 hk1 hk2
      rw [htop k]; simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1, e1, eDiag, hk1, hk2]
    have hs0e1_other_inr : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → k ≠ i2 → s0e1.toFun (Sum.inr k) = Sum.inl k := by
      intro k hk0 hk1 hk2; rw [← hs0e1_other_inl k hk0 hk1 hk2, s0e1.invol]
    have ⟨htopR, hbotR, _⟩ := comp_perm_left_and_loops (Equiv.swap i1 i2) e0
    refine ⟨?_, hL1, ?_, hR1⟩
    · apply BrauerDiagram_ext; funext z
      cases z with
      | inl k =>
        rw [htopR k]
        by_cases hk0 : k = i0
        · subst hk0
          simp only [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne h01 h02, e0, eDiag, ite_true,
            Equiv.swap_apply_left]
          exact comp_preserves_top_cup s0e1 e0 h02 hs0e1_inl0
        · by_cases hk1 : k = i1
          · subst hk1
            simp only [Equiv.swap_inv, Equiv.swap_apply_left, e0, eDiag, h02.symm, h12.symm, ite_false]
            apply comp_toFun_eq s0e1 e0 (Sum.inl i1) (Sum.inr i2) (by simp)
            exact Relation.EqvGen.trans _ (false, Sum.inr i0) _
              (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hs0e1_inl1])))
              (Relation.EqvGen.trans _ (true, Sum.inl i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                (Relation.EqvGen.trans _ (true, Sum.inl i1) _
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag])))
                  (Relation.EqvGen.trans _ (false, Sum.inr i1) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.trans _ (false, Sum.inr i2) _
                      (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hs0e1_inr1])))
                      (Relation.EqvGen.trans _ (true, Sum.inl i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                        (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, e0, eDiag, h02.symm, h12.symm]))))))))
          · by_cases hk2 : k = i2
            · subst hk2
              simp only [Equiv.swap_inv, Equiv.swap_apply_right, e0, eDiag, h01.symm, ite_false,
                ite_true, Equiv.swap_apply_of_ne_of_ne h01 h02]
              exact comp_preserves_top_cup s0e1 e0 h02.symm hs0e1_inl2
            · simp only [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hk1 hk2, e0, eDiag, hk0, hk1, ite_false]
              apply comp_toFun_eq s0e1 e0 (Sum.inl k) (Sum.inr k) (by simp)
              exact Relation.EqvGen.trans _ (false, Sum.inr k) _
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hs0e1_other_inl k hk0 hk1 hk2])))
                (Relation.EqvGen.trans _ (true, Sum.inl k) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, e0, eDiag, hk0, hk1]))))
      | inr k =>
        rw [hbotR k]
        by_cases hk0 : k = i0
        · subst hk0
          simp only [e0, eDiag, ite_true]
          exact comp_preserves_bot_cap s0e1 e0 h01 (by simp [e0, eDiag])
        · by_cases hk1 : k = i1
          · subst hk1
            simp only [e0, eDiag, h01.symm, ite_false, ite_true]
            exact comp_preserves_bot_cap s0e1 e0 h01.symm (by simp [e0, eDiag, h01.symm])
          · by_cases hk2 : k = i2
            · subst hk2
              simp only [e0, eDiag, h02.symm, h12.symm, ite_false, Equiv.swap_apply_right]
              apply comp_toFun_eq s0e1 e0 (Sum.inr i2) (Sum.inl i1) (by simp)
              exact Relation.EqvGen.symm _ _
                (Relation.EqvGen.trans _ (false, Sum.inr i0) _
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hs0e1_inl1])))
                  (Relation.EqvGen.trans _ (true, Sum.inl i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.trans _ (true, Sum.inl i1) _
                      (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag])))
                      (Relation.EqvGen.trans _ (false, Sum.inr i1) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                        (Relation.EqvGen.trans _ (false, Sum.inr i2) _
                          (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hs0e1_inr1])))
                          (Relation.EqvGen.trans _ (true, Sum.inl i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                            (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, e0, eDiag, h02.symm, h12.symm])))))))))
            · simp only [e0, eDiag, hk0, hk1, ite_false, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
              apply comp_toFun_eq s0e1 e0 (Sum.inr k) (Sum.inl k) (by simp)
              exact Relation.EqvGen.trans _ (true, Sum.inl k) _
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, e0, eDiag, hk0, hk1])))
                (Relation.EqvGen.trans _ (false, Sum.inr k) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, extEmbed, hs0e1_other_inr k hk0 hk1 hk2]))))
    · apply loops_eq_zero_of_all_reach_ext
      rintro ⟨b, z⟩
      cases b with
      | false =>
        cases z with
        | inl k => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
        | inr k =>
          by_cases hk0 : k = i0
          · subst hk0
            exact ⟨(false, Sum.inl i1), Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hs0e1_inr0])), rfl⟩
          · by_cases hk1 : k = i1
            · subst hk1
              exact ⟨(true, Sum.inr i2),
                Relation.EqvGen.trans _ (false, Sum.inr i2) _
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hs0e1_inr1])))
                  (Relation.EqvGen.trans _ (true, Sum.inl i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, h02.symm, h12.symm])))), rfl⟩
            · by_cases hk2 : k = i2
              · subst hk2
                exact ⟨(true, Sum.inr i2),
                  Relation.EqvGen.trans _ (true, Sum.inl i2) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, h02.symm, h12.symm]))), rfl⟩
              · exact ⟨(false, Sum.inl k),
                  Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hs0e1_other_inr k hk0 hk1 hk2])), rfl⟩
      | true =>
        cases z with
        | inr k => exact ⟨_, Relation.EqvGen.refl _, rfl⟩
        | inl k =>
          by_cases hk0 : k = i0
          · subst hk0
            exact ⟨(false, Sum.inl i1),
              Relation.EqvGen.trans _ (false, Sum.inr i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hs0e1_inr0]))), rfl⟩
          · by_cases hk1 : k = i1
            · subst hk1
              exact ⟨(false, Sum.inl i1),
                Relation.EqvGen.trans _ (true, Sum.inl i0) _
                  (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, h01.symm])))
                  (Relation.EqvGen.trans _ (false, Sum.inr i0) _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, hs0e1_inr0])))), rfl⟩
            · exact ⟨(true, Sum.inr k),
                Relation.EqvGen.rel _ _ (Or.inl (by simp [α₂, e0, eDiag, hk0, hk1])), rfl⟩

lemma brauer_chars_two (k : Type) [Field k] [CharZero k] (n : ℕ) (d : k)
    (hcase : (n = 2 ∧ d = 0) ∨ (3 ≤ n ∧ d ≠ 1)) :
    trivChar k n d ≠ signChar k n d ∧
    ∀ χ : BrauerAlgebra k n d →ₐ[k] k, χ = trivChar k n d ∨ χ = signChar k n d := by
  have hn2 : 2 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  let s0 := BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap i0 i1))
  have hne_chars : trivChar k n d ≠ signChar k n d := by
    intro h
    have h1 := AlgHom.congr_fun h s0
    rw [trivChar_perm, signChar_perm, Equiv.Perm.sign_swap h01] at h1
    have h2 : (2 : k) = 0 := by
      have : (1 : k) = -1 := by simpa using h1
      linear_combination this
    exact two_ne_zero h2
  refine ⟨hne_chars, fun χ => ?_⟩
  -- First determine χ on all permutation diagrams
  have hswap_conj : ∀ a b : Fin n, a ≠ b →
      χ (BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap a b))) = χ s0 := by
    intro a b hab
    -- Pick σ ∈ Perm (Fin n) with σ i0 = a and σ i1 = b!
    have hbij : ∃ σ : Equiv.Perm (Fin n), σ i0 = a ∧ σ i1 = b := by
      let σ1 : Equiv.Perm (Fin n) := Equiv.swap i0 a
      by_cases h1 : σ1 i1 = b
      · exact ⟨σ1, by simp [σ1], h1⟩
      · let σ2 : Equiv.Perm (Fin n) := Equiv.swap (σ1 i1) b
        have hσ2a : σ2 a = a := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; exact h01 (σ1.injective (by rw [← h]; simp [σ1]))
          · exact hab
        refine ⟨σ2 * σ1, ?_, ?_⟩
        · simp [σ1, hσ2a]
        · simp [σ2]
    rcases hbij with ⟨σ, hσ0, hσ1⟩
    have hconj : Equiv.swap a b = σ * Equiv.swap i0 i1 * σ⁻¹ := by
      apply Equiv.ext; intro z
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      by_cases hza : z = a
      · subst hza; rw [Equiv.swap_apply_left, ← hσ0, Equiv.symm_apply_apply, Equiv.swap_apply_left, hσ1]
      · by_cases hzb : z = b
        · subst hzb; rw [Equiv.swap_apply_right, ← hσ1, Equiv.symm_apply_apply, Equiv.swap_apply_right, hσ0]
        · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
          have h1 : σ.symm z ≠ i0 := fun h => hza (by rw [← hσ0, ← h]; exact (Equiv.apply_symm_apply σ z).symm)
          have h2 : σ.symm z ≠ i1 := fun h => hzb (by rw [← hσ1, ← h]; exact (Equiv.apply_symm_apply σ z).symm)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact (Equiv.apply_symm_apply σ z).symm
    have hmul1 : BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap a b)) =
        BrauerAlgebra.ofDiagram k n d (permDiagram σ) * s0 *
        BrauerAlgebra.ofDiagram k n d (permDiagram σ⁻¹) := by
      have ⟨hc1, hl1⟩ := permDiagram_comp_and_loops σ (Equiv.swap i0 i1)
      have ⟨hc2, hl2⟩ := permDiagram_comp_and_loops (σ * Equiv.swap i0 i1) σ⁻¹
      rw [ofDiagram_mul, hc1, hl1, pow_zero, one_smul, ofDiagram_mul, hc2, hl2, pow_zero, one_smul,
        ← hconj]
    have hinv : BrauerAlgebra.ofDiagram k n d (permDiagram σ) *
        BrauerAlgebra.ofDiagram k n d (permDiagram σ⁻¹) = 1 := by
      have ⟨hc, hl⟩ := permDiagram_comp_and_loops σ σ⁻¹
      rw [ofDiagram_mul, hc, hl, pow_zero, one_smul, mul_inv_cancel, permDiagram_one, ofDiagram_id]
    have hχinv : χ (BrauerAlgebra.ofDiagram k n d (permDiagram σ)) *
        χ (BrauerAlgebra.ofDiagram k n d (permDiagram σ⁻¹)) = 1 := by
      rw [← map_mul, hinv, map_one]
    rw [hmul1, map_mul, map_mul]
    calc χ (BrauerAlgebra.ofDiagram k n d (permDiagram σ)) * χ s0 *
          χ (BrauerAlgebra.ofDiagram k n d (permDiagram σ⁻¹))
        = (χ (BrauerAlgebra.ofDiagram k n d (permDiagram σ)) *
            χ (BrauerAlgebra.ofDiagram k n d (permDiagram σ⁻¹))) * χ s0 := by ring
      _ = χ s0 := by rw [hχinv, one_mul]
  have hs0_sq : χ s0 = 1 ∨ χ s0 = -1 := by
    have hmul : s0 * s0 = 1 := by
      have ⟨hc, hl⟩ := permDiagram_comp_and_loops (Equiv.swap i0 i1) (Equiv.swap i0 i1)
      rw [ofDiagram_mul, hc, hl, pow_zero, one_smul, Equiv.swap_mul_self, permDiagram_one, ofDiagram_id]
    have hsq : χ s0 * χ s0 = 1 := by rw [← map_mul, hmul, map_one]
    have hfac : (χ s0 - 1) * (χ s0 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  -- Show χ vanishes on EVERY non-permutation diagram!
  have hχ_nonperm : ∀ x : BrauerDiagram n, (¬ ∃ σ, x = permDiagram σ) →
      χ (BrauerAlgebra.ofDiagram k n d x) = 0 := by
    intro x hnp
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hn3, hd1⟩
    · rcases brauerDiagram_two_cases x with rfl | rfl | rfl
      · exact absurd ⟨1, (permDiagram_one 2).symm⟩ hnp
      · exact absurd ⟨Equiv.swap 0 1, rfl⟩ hnp
      · have ⟨hc, hl⟩ := eDiag_comp_self (0 : Fin 2) 1 (by decide)
        have hsq : BrauerAlgebra.ofDiagram k 2 0 (eDiag 2 0 1 (by decide)) *
            BrauerAlgebra.ofDiagram k 2 0 (eDiag 2 0 1 (by decide)) = 0 := by
          rw [ofDiagram_mul, hc, hl, pow_one, zero_smul]
        have hsq' : χ (BrauerAlgebra.ofDiagram k 2 0 (eDiag 2 0 1 (by decide))) *
            χ (BrauerAlgebra.ofDiagram k 2 0 (eDiag 2 0 1 (by decide))) = 0 := by
          rw [← map_mul, hsq, map_zero]
        exact mul_self_eq_zero.mp hsq'
    · let i2 : Fin n := ⟨2, by omega⟩
      have h12 : i1 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
      let e0 := eDiag n i0 i1 h01
      let e1 := eDiag n i1 i2 h12
      have hχ_e0 : χ (BrauerAlgebra.ofDiagram k n d e0) = 0 := by
        have hrel := e0_e1_comp_and_loops hn3
        have hmix : s0 * BrauerAlgebra.ofDiagram k n d e1 * BrauerAlgebra.ofDiagram k n d e0 =
            BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap i1 i2)) *
              BrauerAlgebra.ofDiagram k n d e0 := by
          rw [ofDiagram_mul, hrel.2.2.2.1, pow_zero, one_smul, ofDiagram_mul, hrel.2.2.2.2.1,
            pow_zero, one_smul, hrel.2.2.1, ofDiagram_mul, hrel.2.2.2.2.2, pow_zero, one_smul]
        have hχmix := congrArg χ hmix
        simp only [map_mul] at hχmix
        rw [hswap_conj i1 i2 h12] at hχmix
        have hs0_ne : χ s0 ≠ 0 := by rcases hs0_sq with h | h <;> simp [h]
        have he1e0 : χ (BrauerAlgebra.ofDiagram k n d e1) * χ (BrauerAlgebra.ofDiagram k n d e0) =
            χ (BrauerAlgebra.ofDiagram k n d e0) := by
          have : χ s0 * (χ (BrauerAlgebra.ofDiagram k n d e1) * χ (BrauerAlgebra.ofDiagram k n d e0)) =
              χ s0 * χ (BrauerAlgebra.ofDiagram k n d e0) := by linear_combination hχmix
          exact mul_left_cancel₀ hs0_ne this
        by_contra hne0
        have he1_1 : χ (BrauerAlgebra.ofDiagram k n d e1) = 1 :=
          mul_right_cancel₀ hne0 (by rw [he1e0, one_mul])
        have ⟨hc1, hl1⟩ := eDiag_comp_self i1 i2 h12
        have he1_sq : BrauerAlgebra.ofDiagram k n d e1 * BrauerAlgebra.ofDiagram k n d e1 =
            d • BrauerAlgebra.ofDiagram k n d e1 := by
          rw [ofDiagram_mul, hc1, hl1, pow_one]
        have h1d := congrArg χ he1_sq
        rw [map_mul, map_smul, he1_1, mul_one, smul_eq_mul, mul_one] at h1d
        exact hd1 h1d.symm
      -- Now factor x using a top cup (u, v)!
      rcases isPerm_or_cups_caps x with hperm | ⟨⟨u, v, huv, hcup⟩, _⟩
      · exact absurd hperm hnp
      · have hbij : ∃ σ : Equiv.Perm (Fin n), σ i0 = u ∧ σ i1 = v := by
          let σ1 : Equiv.Perm (Fin n) := Equiv.swap i0 u
          by_cases h1 : σ1 i1 = v
          · exact ⟨σ1, by simp [σ1], h1⟩
          · let σ2 : Equiv.Perm (Fin n) := Equiv.swap (σ1 i1) v
            have hσ2u : σ2 u = u := by
              apply Equiv.swap_apply_of_ne_of_ne
              · intro h; exact h01 (σ1.injective (by rw [← h]; simp [σ1]))
              · exact huv
            exact ⟨σ2 * σ1, by simp [σ1, hσ2u], by simp [σ2]⟩
        rcases hbij with ⟨σ, hσ0, hσ1⟩
        let x' := BrauerDiagram.comp (permDiagram σ⁻¹) x
        have hx'_cup : x'.toFun (Sum.inl i0) = Sum.inl i1 := by
          have ⟨htop, _, _⟩ := comp_perm_left_and_loops σ⁻¹ x
          rw [htop i0]
          simp [hσ0, hcup, show σ⁻¹ v = i1 from by rw [← hσ1]; simp]
        have hrel := e0_e1_comp_and_loops hn3
        have ⟨hcomp_x', hloops_x'⟩ := hrel.2.1 x' hx'_cup
        have hx_eq : BrauerAlgebra.ofDiagram k n d x =
            BrauerAlgebra.ofDiagram k n d (permDiagram σ) *
            (BrauerAlgebra.ofDiagram k n d e0 * BrauerAlgebra.ofDiagram k n d e1 *
              BrauerAlgebra.ofDiagram k n d x') := by
          have h1 : BrauerAlgebra.ofDiagram k n d e0 * BrauerAlgebra.ofDiagram k n d e1 *
              BrauerAlgebra.ofDiagram k n d x' = BrauerAlgebra.ofDiagram k n d x' := by
            rw [ofDiagram_mul, hrel.1, pow_zero, one_smul, ofDiagram_mul, hcomp_x', hloops_x',
              pow_zero, one_smul]
          rw [h1]
          have ⟨_, _, hls⟩ := comp_perm_left_and_loops σ⁻¹ x
          have h2 : BrauerAlgebra.ofDiagram k n d (permDiagram σ⁻¹) * BrauerAlgebra.ofDiagram k n d x =
              BrauerAlgebra.ofDiagram k n d x' := by
            rw [ofDiagram_mul, hls, pow_zero, one_smul]
          rw [← h2, ← mul_assoc, ofDiagram_mul]
          have ⟨hc, hl⟩ := permDiagram_comp_and_loops σ σ⁻¹
          rw [hc, hl, pow_zero, one_smul, mul_inv_cancel, permDiagram_one, ofDiagram_id, one_mul]
        rw [hx_eq, map_mul, map_mul, map_mul, hχ_e0, zero_mul, zero_mul, mul_zero]
  -- Conclude χ = trivChar or χ = signChar!
  rcases hs0_sq with hs1 | hsm1
  · left
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext x
    change χ (BrauerAlgebra.ofDiagram k n d x) = trivChar k n d (BrauerAlgebra.ofDiagram k n d x)
    rcases isPerm_or_cups_caps x with ⟨σ, rfl⟩ | ⟨⟨u, v, huv, hcup⟩, _⟩
    · rw [trivChar_perm]
      induction σ using Equiv.Perm.swap_induction_on with
      | one => rw [permDiagram_one, ofDiagram_id, map_one]
      | swap_mul τ a b hab ih =>
        have ⟨hc, hl⟩ := permDiagram_comp_and_loops (Equiv.swap a b) τ
        have hmul : BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap a b * τ)) =
            BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap a b)) *
            BrauerAlgebra.ofDiagram k n d (permDiagram τ) := by
          rw [ofDiagram_mul, hc, hl, pow_zero, one_smul]
        rw [hmul, map_mul, hswap_conj a b hab, hs1, ih, mul_one]
    · have hnp : ¬ ∃ σ, x = permDiagram σ := by rintro ⟨σ, rfl⟩; simp [permDiagram] at hcup
      rw [hχ_nonperm x hnp, trivChar_nonperm k n d x hnp]
  · right
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext x
    change χ (BrauerAlgebra.ofDiagram k n d x) = signChar k n d (BrauerAlgebra.ofDiagram k n d x)
    rcases isPerm_or_cups_caps x with ⟨σ, rfl⟩ | ⟨⟨u, v, huv, hcup⟩, _⟩
    · rw [signChar_perm]
      induction σ using Equiv.Perm.swap_induction_on with
      | one => rw [permDiagram_one, ofDiagram_id, map_one]; simp
      | swap_mul τ a b hab ih =>
        have ⟨hc, hl⟩ := permDiagram_comp_and_loops (Equiv.swap a b) τ
        have hmul : BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap a b * τ)) =
            BrauerAlgebra.ofDiagram k n d (permDiagram (Equiv.swap a b)) *
            BrauerAlgebra.ofDiagram k n d (permDiagram τ) := by
          rw [ofDiagram_mul, hc, hl, pow_zero, one_smul]
        rw [hmul, map_mul, hswap_conj a b hab, hsm1, ih, map_mul, Equiv.Perm.sign_swap hab]
        simp
    · have hnp : ¬ ∃ σ, x = permDiagram σ := by rintro ⟨σ, rfl⟩; simp [permDiagram] at hcup
      rw [hχ_nonperm x hnp, signChar_nonperm k n d x hnp]

lemma no_hopf_of_ge_three_one (k : Type) [Field k] (n : ℕ) (hn : 3 ≤ n)
    (Δ : BrauerAlgebra k n 1 →ₐ[k] BrauerAlgebra k n 1 ⊗[k] BrauerAlgebra k n 1)
    (ε : BrauerAlgebra k n 1 →ₐ[k] k)
    (S : BrauerAlgebra k n 1 →ₗ[k] BrauerAlgebra k n 1)
    (hH : IsHopfAlgebra Δ ε S) : False := by
  let A := BrauerAlgebra k n 1
  letI instH : HopfAlgebra k A := hopfAlgebraOfIsHopfAlgebra hH
  haveI : Module.Finite k A :=
    Module.Finite.equiv (diagLinearEquiv k n 1).symm
  haveI : Nontrivial A := by
    refine ⟨⟨BrauerAlgebra.ofDiagram k n 1 (BrauerDiagram.id n), 0, ?_⟩⟩
    intro h
    have h1 := congrArg (diagLinearEquiv k n 1) h
    rw [diagLinearEquiv_ofDiagram, map_zero] at h1
    have h2 := Finsupp.ext_iff.mp h1 (BrauerDiagram.id n)
    simp at h2
  obtain ⟨Λ, hΛ_ne, hΛ_int⟩ := @exists_nonzero_left_integral k A _ _ instH _ _
  -- Character allOne : A →ₐ[k] k sending every diagram to 1
  let allOne : A →ₐ[k] k := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun _ => (1 : k)), by
    intro a b h; cases h with
    | one => simp
    | mul _ _ => simp⟩
  have hallOne_diag : ∀ x : BrauerDiagram n, allOne (BrauerAlgebra.ofDiagram k n 1 x) = 1 :=
    fun x => by
      dsimp only [allOne, BrauerAlgebra.ofDiagram]
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  let χS : A →ₐ[k] k :=
    { toFun := fun a => allOne (HopfAlgebra.antipode k a)
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [HopfAlgebra.antipode_mul_antidistrib, map_mul]
        exact mul_comm _ _
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
          map_smul, map_one, smul_eq_mul, mul_one]; rfl }
  -- Winding automorphisms R_{allOne} and R_{χS} are inverses!
  let wind : (A →ₐ[k] k) → (A →ₗ[k] A) := fun f =>
    (TensorProduct.lid k A).toLinearMap ∘ₗ f.toLinearMap.rTensor A ∘ₗ Coalgebra.comul
  have hwind_mul : ∀ (f : A →ₐ[k] k) (a b : A), wind f (a * b) = wind f a * wind f b := by
    intro f a b
    set ra := Coalgebra.Repr.arbitrary k a
    set rb := Coalgebra.Repr.arbitrary k b
    have hab : Coalgebra.comul (R := k) (a * b) =
        ∑ i ∈ ra.index, ∑ j ∈ rb.index, (ra.left i * rb.left j) ⊗ₜ[k] (ra.right i * rb.right j) := by
      rw [Bialgebra.comul_mul, ← ra.eq, ← rb.eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [wind, LinearMap.comp_apply]
    rw [hab, ← ra.eq, ← rb.eq, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul, map_mul, smul_mul_smul_comm]
  have hwind_inv : ∀ a : A, wind χS (wind allOne a) = a := by
    intro a
    set r := Coalgebra.Repr.arbitrary k a
    have hstep : wind χS (wind allOne a) =
        ((TensorProduct.lid k A).toLinearMap ∘ₗ
          (LinearMap.mul' k k ∘ₗ TensorProduct.map allOne.toLinearMap χS.toLinearMap).rTensor A ∘ₗ
          (TensorProduct.assoc k A A A).symm.toLinearMap) ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul a)) := by
      simp only [wind, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hL : (TensorProduct.lid k A) (χS.toLinearMap.rTensor A
            (Coalgebra.comul ((TensorProduct.lid k A) (allOne.toLinearMap.rTensor A (Coalgebra.comul a))))) =
          ∑ i ∈ r.index, (TensorProduct.lid k A) (χS.toLinearMap.rTensor A
            (Coalgebra.comul (allOne (r.left i) • r.right i))) := by
        rw [← r.eq, map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul]
      have hR : (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map allOne.toLinearMap χS.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul a)))) =
          ∑ i ∈ r.index, (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map allOne.toLinearMap χS.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm (r.left i ⊗ₜ[k] Coalgebra.comul (r.right i)))) := by
        rw [← r.eq, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [LinearMap.lTensor_tmul]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun i _ => ?_
      set r2 := Coalgebra.Repr.arbitrary k (r.right i)
      have hL2 : (TensorProduct.lid k A) (χS.toLinearMap.rTensor A
            (Coalgebra.comul (allOne (r.left i) • r.right i))) =
          ∑ j ∈ r2.index, (allOne (r.left i) * χS (r2.left j)) • r2.right j := by
        rw [map_smul, map_smul, map_smul, ← r2.eq, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, mul_smul]
      have hR2 : (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map allOne.toLinearMap χS.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm (r.left i ⊗ₜ[k] Coalgebra.comul (r.right i)))) =
          ∑ j ∈ r2.index, (allOne (r.left i) * χS (r2.left j)) • r2.right j := by
        rw [← r2.eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply,
            TensorProduct.lid_tmul]
      exact hL2.trans hR2.symm
    rw [hstep]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [Coalgebra.coassoc_symm_apply a, ← r.eq, map_sum, map_sum, map_sum]
    have hterm : ∀ i ∈ r.index,
        (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map allOne.toLinearMap χS.toLinearMap).rTensor A)
          (Coalgebra.comul (r.left i) ⊗ₜ[k] r.right i)) =
        Coalgebra.counit (R := k) (r.left i) • r.right i := by
      intro i _
      set r1 := Coalgebra.Repr.arbitrary k (r.left i)
      rw [← r1.eq, TensorProduct.sum_tmul, map_sum, map_sum]
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, LinearMap.mul'_apply, TensorProduct.lid_tmul]
      calc ∑ j ∈ r1.index, (allOne (r1.left j) * χS (r1.right j)) • r.right i
          = (∑ j ∈ r1.index, allOne (r1.left j * HopfAlgebra.antipode k (r1.right j))) • r.right i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by simp [χS]
        _ = allOne (∑ j ∈ r1.index, r1.left j * HopfAlgebra.antipode k (r1.right j)) • r.right i := by
            rw [map_sum]
        _ = Coalgebra.counit (R := k) (r.left i) • r.right i := by
            rw [HopfAlgebra.sum_mul_antipode_eq_smul r1, map_smul, map_one, smul_eq_mul, mul_one]
    have hsum_step : ∑ i ∈ r.index, (TensorProduct.lid k A)
          (((LinearMap.mul' k k ∘ₗ TensorProduct.map allOne.toLinearMap χS.toLinearMap).rTensor A)
            ((Coalgebra.comul (R := k)).rTensor A (r.left i ⊗ₜ[k] r.right i))) =
        ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.left i) • r.right i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [LinearMap.rTensor_tmul]
      exact hterm i hi
    rw [hsum_step]
    have hcou := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) a)
    rw [← r.eq, map_sum, map_sum] at hcou
    simpa using hcou
  have hwind_inv' : ∀ a : A, wind allOne (wind χS a) = a := by
    intro a
    set r := Coalgebra.Repr.arbitrary k a
    have hstep : wind allOne (wind χS a) =
        ((TensorProduct.lid k A).toLinearMap ∘ₗ
          (LinearMap.mul' k k ∘ₗ TensorProduct.map χS.toLinearMap allOne.toLinearMap).rTensor A ∘ₗ
          (TensorProduct.assoc k A A A).symm.toLinearMap) ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul a)) := by
      simp only [wind, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hL : (TensorProduct.lid k A) (allOne.toLinearMap.rTensor A
            (Coalgebra.comul ((TensorProduct.lid k A) (χS.toLinearMap.rTensor A (Coalgebra.comul a))))) =
          ∑ i ∈ r.index, (TensorProduct.lid k A) (allOne.toLinearMap.rTensor A
            (Coalgebra.comul (χS (r.left i) • r.right i))) := by
        rw [← r.eq, map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul]
      have hR : (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χS.toLinearMap allOne.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm ((Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul a)))) =
          ∑ i ∈ r.index, (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χS.toLinearMap allOne.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm (r.left i ⊗ₜ[k] Coalgebra.comul (r.right i)))) := by
        rw [← r.eq, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [LinearMap.lTensor_tmul]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun i _ => ?_
      set r2 := Coalgebra.Repr.arbitrary k (r.right i)
      have hL2 : (TensorProduct.lid k A) (allOne.toLinearMap.rTensor A
            (Coalgebra.comul (χS (r.left i) • r.right i))) =
          ∑ j ∈ r2.index, (χS (r.left i) * allOne (r2.left j)) • r2.right j := by
        rw [map_smul, map_smul, map_smul, ← r2.eq, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, mul_smul]
      have hR2 : (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χS.toLinearMap allOne.toLinearMap).rTensor A)
            ((TensorProduct.assoc k A A A).symm (r.left i ⊗ₜ[k] Coalgebra.comul (r.right i)))) =
          ∑ j ∈ r2.index, (χS (r.left i) * allOne (r2.left j)) • r2.right j := by
        rw [← r2.eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply,
            TensorProduct.lid_tmul]
      exact hL2.trans hR2.symm
    rw [hstep]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [Coalgebra.coassoc_symm_apply a, ← r.eq, map_sum, map_sum, map_sum]
    have hterm : ∀ i ∈ r.index,
        (TensorProduct.lid k A) (((LinearMap.mul' k k ∘ₗ TensorProduct.map χS.toLinearMap allOne.toLinearMap).rTensor A)
          (Coalgebra.comul (r.left i) ⊗ₜ[k] r.right i)) =
        Coalgebra.counit (R := k) (r.left i) • r.right i := by
      intro i _
      set r1 := Coalgebra.Repr.arbitrary k (r.left i)
      rw [← r1.eq, TensorProduct.sum_tmul, map_sum, map_sum]
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, LinearMap.mul'_apply, TensorProduct.lid_tmul]
      calc ∑ j ∈ r1.index, (χS (r1.left j) * allOne (r1.right j)) • r.right i
          = (∑ j ∈ r1.index, allOne (HopfAlgebra.antipode k (r1.left j) * r1.right j)) • r.right i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by simp [χS]
        _ = allOne (∑ j ∈ r1.index, HopfAlgebra.antipode k (r1.left j) * r1.right j) • r.right i := by
            rw [map_sum]
        _ = Coalgebra.counit (R := k) (r.left i) • r.right i := by
            rw [HopfAlgebra.sum_antipode_mul_eq_smul r1, map_smul, map_one, smul_eq_mul, mul_one]
    have hsum_step : ∑ i ∈ r.index, (TensorProduct.lid k A)
          (((LinearMap.mul' k k ∘ₗ TensorProduct.map χS.toLinearMap allOne.toLinearMap).rTensor A)
            ((Coalgebra.comul (R := k)).rTensor A (r.left i ⊗ₜ[k] r.right i))) =
        ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.left i) • r.right i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [LinearMap.rTensor_tmul]
      exact hterm i hi
    rw [hsum_step]
    have hcou := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) a)
    rw [← r.eq, map_sum, map_sum] at hcou
    simpa using hcou
  -- Twist Λ by wind χS to get a nonzero left allOne-integral x!
  let x : A := wind χS Λ
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hΛ_ne
    have := congrArg (wind allOne) hx0
    rw [hwind_inv', map_zero] at this
    exact this
  have hx_int : ∀ y : A, y * x = allOne y • x := by
    intro y
    have hc : Coalgebra.counit (R := k) (wind allOne y) = allOne y := by
      set r := Coalgebra.Repr.arbitrary k y
      simp only [wind, LinearMap.comp_apply]
      rw [← r.eq, map_sum, map_sum, map_sum]
      have hcou := congrArg (TensorProduct.rid k A) (Coalgebra.lTensor_counit_comul (R := k) y)
      rw [← r.eq, map_sum, map_sum] at hcou
      have hy : y = ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i := by
        simpa [TensorProduct.rid_tmul] using hcou.symm
      conv_rhs => rw [hy]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
    calc y * x = wind χS (wind allOne y) * wind χS Λ := by rw [hwind_inv]
      _ = wind χS (wind allOne y * Λ) := (hwind_mul χS _ _).symm
      _ = wind χS (Coalgebra.counit (R := k) (wind allOne y) • Λ) := by rw [hΛ_int]
      _ = allOne y • x := by rw [hc, map_smul]
  -- Now apply e0 and e1 to x!
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h12 : i1 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
  have h02 : i0 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
  let e0 := eDiag n i0 i1 h01
  let e1 := eDiag n i1 i2 h12
  have he0x : BrauerAlgebra.ofDiagram k n 1 e0 * x = x := by
    rw [hx_int, hallOne_diag, one_smul]
  have he1x : BrauerAlgebra.ofDiagram k n 1 e1 * x = x := by
    rw [hx_int, hallOne_diag, one_smul]
  -- Check support in diagLinearEquiv!
  have hsupp_cup : ∀ (u v : Fin n) (huv : u ≠ v) (a : A),
      ∀ d0 : BrauerDiagram n,
        diagLinearEquiv k n 1 (BrauerAlgebra.ofDiagram k n 1 (eDiag n u v huv) * a) d0 ≠ 0 →
        d0.toFun (Sum.inl u) = Sum.inl v := by
    intro u v huv a d0 hne
    have hmul : diagLinearEquiv k n 1 (BrauerAlgebra.ofDiagram k n 1 (eDiag n u v huv) * a) =
        DiagAlg.mulFinsupp k n 1 (Finsupp.single (eDiag n u v huv) 1) (diagLinearEquiv k n 1 a) := by
      change (brauerAlgEquiv k n 1 (BrauerAlgebra.ofDiagram k n 1 (eDiag n u v huv) * a)).toFinsupp = _
      rw [map_mul]
      have h1 : (brauerAlgEquiv k n 1 (BrauerAlgebra.ofDiagram k n 1 (eDiag n u v huv))).toFinsupp =
          Finsupp.single (eDiag n u v huv) 1 := diagLinearEquiv_ofDiagram k n 1 (eDiag n u v huv)
      change DiagAlg.mulFinsupp k n 1
          (brauerAlgEquiv k n 1 (BrauerAlgebra.ofDiagram k n 1 (eDiag n u v huv))).toFinsupp
          (brauerAlgEquiv k n 1 a).toFinsupp = _
      rw [h1]; rfl
    rw [hmul] at hne
    generalize diagLinearEquiv k n 1 a = f at hne
    induction f using Finsupp.induction_linear with
    | zero => simp [DiagAlg.mulFinsupp_zero_right] at hne
    | add f1 f2 ih1 ih2 =>
      rw [DiagAlg.mulFinsupp_add_right, Finsupp.add_apply] at hne
      by_cases h1 : DiagAlg.mulFinsupp k n 1 (Finsupp.single (eDiag n u v huv) 1) f1 d0 = 0
      · rw [h1, zero_add] at hne; exact ih2 hne
      · exact ih1 h1
    | single y r =>
      rw [DiagAlg.mulFinsupp_single, Finsupp.single_apply] at hne
      split_ifs at hne with heq
      · subst heq
        exact comp_preserves_top_cup (eDiag n u v huv) y huv (by simp [eDiag])
      · exact absurd rfl hne
  have hf_ne : diagLinearEquiv k n 1 x ≠ 0 := fun h => hx_ne ((diagLinearEquiv k n 1).injective (by simpa using h))
  obtain ⟨d0, hd0⟩ : ∃ d0 : BrauerDiagram n, diagLinearEquiv k n 1 x d0 ≠ 0 := by
    by_contra h; push_neg at h; exact hf_ne (Finsupp.ext h)
  have hcup0 : d0.toFun (Sum.inl i0) = Sum.inl i1 :=
    hsupp_cup i0 i1 h01 x d0 (by rwa [he0x])
  have hcup0' : d0.toFun (Sum.inl i1) = Sum.inl i0 := by rw [← hcup0, d0.invol]
  have hcup1 : d0.toFun (Sum.inl i1) = Sum.inl i2 :=
    hsupp_cup i1 i2 h12 x d0 (by rwa [he1x])
  exact h02 (Sum.inl.inj (hcup0'.symm.trans hcup1))

theorem proof_part1 (k : Type) [Field k] [CharZero k] (n : ℕ) (d : k) :
    (∃ (Δ : BrauerAlgebra k n d →ₐ[k] BrauerAlgebra k n d ⊗[k] BrauerAlgebra k n d)
       (ε : BrauerAlgebra k n d →ₐ[k] k)
       (S : BrauerAlgebra k n d →ₗ[k] BrauerAlgebra k n d),
      IsHopfAlgebra Δ ε S) ↔ (n ≤ 1 ∨ (n = 2 ∧ d ≠ 0)) := by
  constructor
  · rintro ⟨Δ, ε, S, hH⟩
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨hn2, h2d⟩
    by_cases h2 : n = 2
    · have hd0 : d = 0 := h2d h2
      subst h2; subst hd0
      letI instH : HopfAlgebra k (BrauerAlgebra k 2 0) := hopfAlgebraOfIsHopfAlgebra hH
      haveI : Module.Finite k (BrauerAlgebra k 2 0) :=
        Module.Finite.equiv (diagLinearEquiv k 2 0).symm
      have hfin : Module.finrank k (BrauerAlgebra k 2 0) = Fintype.card (BrauerDiagram 2) := by
        rw [(diagLinearEquiv k 2 0).finrank_eq, Module.finrank_finsupp_self]
      have hodd : Odd (Module.finrank k (BrauerAlgebra k 2 0)) := by
        rw [hfin]; exact card_brauerDiagram_odd 2
      have ⟨hne, hall⟩ := brauer_chars_two k 2 0 (Or.inl ⟨rfl, rfl⟩)
      rcases hall (@Bialgebra.counitAlgHom k (BrauerAlgebra k 2 0) _ _ instH.toBialgebra) with hε | hε
      · exact @no_hopf_of_odd_finrank_two_chars k (BrauerAlgebra k 2 0) _ _ _ instH _ hodd (signChar k 2 0)
          (by rw [hε]; exact hne.symm) (fun f => by rw [hε]; exact hall f)
      · exact @no_hopf_of_odd_finrank_two_chars k (BrauerAlgebra k 2 0) _ _ _ instH _ hodd (trivChar k 2 0)
          (by rw [hε]; exact hne) (fun f => by rw [hε]; exact (hall f).symm)
    · have hn3 : 3 ≤ n := by omega
      by_cases hd1 : d = 1
      · subst hd1; exact no_hopf_of_ge_three_one k n hn3 Δ ε S hH
      · letI instH : HopfAlgebra k (BrauerAlgebra k n d) := hopfAlgebraOfIsHopfAlgebra hH
        haveI : Module.Finite k (BrauerAlgebra k n d) :=
          Module.Finite.equiv (diagLinearEquiv k n d).symm
        have hfin : Module.finrank k (BrauerAlgebra k n d) = Fintype.card (BrauerDiagram n) := by
          rw [(diagLinearEquiv k n d).finrank_eq, Module.finrank_finsupp_self]
        have hodd : Odd (Module.finrank k (BrauerAlgebra k n d)) := by
          rw [hfin]; exact card_brauerDiagram_odd n
        have ⟨hne, hall⟩ := brauer_chars_two k n d (Or.inr ⟨hn3, hd1⟩)
        rcases hall (@Bialgebra.counitAlgHom k (BrauerAlgebra k n d) _ _ instH.toBialgebra) with hε | hε
        · exact @no_hopf_of_odd_finrank_two_chars k (BrauerAlgebra k n d) _ _ _ instH _ hodd (signChar k n d)
            (by rw [hε]; exact hne.symm) (fun f => by rw [hε]; exact hall f)
        · exact @no_hopf_of_odd_finrank_two_chars k (BrauerAlgebra k n d) _ _ _ instH _ hodd (trivChar k n d)
            (by rw [hε]; exact hne) (fun f => by rw [hε]; exact (hall f).symm)
  · rintro (hle | ⟨rfl, hd⟩)
    · exact hopf_of_le_one k n d hle
    · exact hopf_of_two_ne_zero k d hd

end BrauerHopf

end OMA.P_mo_473827_c3

theorem OMA.solution : type_of% @OMA.S_mo_473827_c3.main :=
  ⟨OMA.P_mo_473827_c3.proof_part1, OMA.P_mo_473827_c3.proof_part2, OMA.P_mo_473827_c3.proof_part3⟩
