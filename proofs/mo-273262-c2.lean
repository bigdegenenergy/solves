import OMAStatements.S_mo_273262_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_273262_c2

namespace OMA.P_mo_273262_c2

open Module

section SMulCompat

variable {K A V : Type} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

private lemma smul_comm_alg (c : K) (a : A) (v : V) : c • (a • v) = a • (c • v) := by
  have h1 : c • (a • v) = (algebraMap K A c * a) • v := by
    rw [← smul_assoc, Algebra.smul_def]
  have h2 : a • (c • v) = (a * algebraMap K A c) • v := by
    have hv : c • v = algebraMap K A c • v := by
      have : c • (1 : A) = algebraMap K A c := by rw [Algebra.smul_def, mul_one]
      rw [← this, smul_assoc, one_smul]
    rw [hv, mul_smul]
  rw [h1, h2, Algebra.commutes]

end SMulCompat

section PowSum

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {r : ℕ} (T : Fin r → FD K A)

private abbrev PowSum (c : Fin r → ℕ) : Type :=
  ∀ i : Fin r, Fin (c i) → (T i).V

private lemma powSum_finrank (c : Fin r → ℕ) :
    finrank K (PowSum T c) = ∑ i : Fin r, c i * finrank K (T i).V := by
  classical
  change finrank K (∀ i : Fin r, Fin (c i) → (T i).V) = _
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype]
  simp [Finset.sum_const]

private def powSumZeroEquiv (U : Type) [AddCommGroup U] [Module A U] [Subsingleton U] :
    U ≃ₗ[A] PowSum T 0 where
  toFun _ _ j := j.elim0
  invFun _ := 0
  left_inv u := Subsingleton.elim _ u
  right_inv _ := funext fun _ => funext fun j => j.elim0
  map_add' _ _ := funext fun _ => funext fun j => j.elim0
  map_smul' _ _ := funext fun _ => funext fun j => j.elim0

private def powSumSingleEquiv (i₀ : Fin r) :
    (T i₀).V ≃ₗ[A] PowSum T (Pi.single i₀ 1) := by
  classical
  refine
    { toFun := fun v => Pi.single i₀ (fun _ => v)
      invFun := fun f => f i₀ ⟨0, by simp [Pi.single_eq_same]⟩
      left_inv := fun v => by simp [Pi.single_eq_same]
      right_inv := fun f => by
        funext i j
        by_cases h : i = i₀
        · subst h
          have hj : j = ⟨0, by simp [Pi.single_eq_same]⟩ := by
            ext
            have := j.isLt
            simp [Pi.single_eq_same] at this
            omega
          subst hj
          simp [Pi.single_eq_same]
        · have hj := j.isLt
          simp [Pi.single_eq_of_ne h] at hj
      map_add' := fun u v => by
        funext i j
        by_cases h : i = i₀
        · subst h; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h]
      map_smul' := fun a v => by
        funext i j
        by_cases h : i = i₀
        · subst h; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h] }

private def powSumAddEquiv (c₁ c₂ : Fin r → ℕ) :
    (PowSum T c₁ × PowSum T c₂) ≃ₗ[A] PowSum T (c₁ + c₂) where
  toFun p i j :=
    if h : j.val < c₁ i then
      p.1 i ⟨j.val, h⟩
    else
      p.2 i ⟨j.val - c₁ i, by
        have := j.isLt
        change j.val < c₁ i + c₂ i at this
        omega⟩
  invFun f :=
    (fun i j => f i ⟨j.val, by
        change j.val < c₁ i + c₂ i
        omega⟩,
     fun i j => f i ⟨c₁ i + j.val, by
        change c₁ i + j.val < c₁ i + c₂ i
        omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
    · dsimp
      rw [dif_pos j.isLt]
    · dsimp
      have hnot : ¬ (c₁ i + j.val < c₁ i) := by omega
      rw [dif_neg hnot]
      have : c₁ i + j.val - c₁ i = j.val := by omega
      exact congrArg (p.2 i) (Fin.ext this)
  right_inv f := by
    funext i j
    dsimp
    by_cases h : j.val < c₁ i
    · rw [dif_pos h]
    · rw [dif_neg h]
      congr 1
      ext
      dsimp only
      omega
  map_add' p q := by
    funext i j
    dsimp
    split_ifs <;> rfl
  map_smul' a p := by
    funext i j
    dsimp
    split_ifs <;> rfl

private lemma decomp_below
    (bound : ℕ)
    (hcov : ∀ X : FD K A, Indecomp K A X → finrank K X.V < bound →
      ∃ i, Nonempty (X.V ≃ₗ[A] (T i).V)) :
    ∀ n : ℕ, n < bound → ∀ (U : Type) [AddCommGroup U] [Module K U] [Module A U]
      [IsScalarTower K A U] [FiniteDimensional K U],
      finrank K U = n →
      ∃ c : Fin r → ℕ, Nonempty (U ≃ₗ[A] PowSum T c) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn U _ _ _ _ _ hfin
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton U := by
        have := Module.finrank_zero_iff (R := K) (M := U)
        exact this.mp hfin
      exact ⟨0, ⟨powSumZeroEquiv T U⟩⟩
    · have : Nontrivial U := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have : finrank K U = 0 := Module.finrank_zero_of_subsingleton
        exact h0 (by rw [← hfin, this])
      by_cases hind : Indecomp K A ⟨U⟩
      · obtain ⟨i, ⟨e⟩⟩ := hcov ⟨U⟩ hind (by simpa [hfin] using hn)
        exact ⟨Pi.single i 1, ⟨e.trans (powSumSingleEquiv T i)⟩⟩
      · rw [Indecomp] at hind
        push Not at hind
        obtain ⟨V, W, hcompl, hVne, hWne⟩ := hind inferInstance
        have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hVne
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
        have : FiniteDimensional K V := inferInstanceAs (FiniteDimensional K (V.restrictScalars K))
        have : FiniteDimensional K W := inferInstanceAs (FiniteDimensional K (W.restrictScalars K))
        have ePW : (V × W) ≃ₗ[A] U := Submodule.prodEquivOfIsCompl V W hcompl
        have ePWk : (V × W) ≃ₗ[K] U :=
          { toFun := ePW
            invFun := ePW.symm
            left_inv := ePW.left_inv
            right_inv := ePW.right_inv
            map_add' := ePW.map_add'
            map_smul' := fun c x => by
              have hsc (z : V × W) : c • z = algebraMap K A c • z := by
                have : c • (1 : A) = algebraMap K A c := by rw [Algebra.smul_def, mul_one]
                rw [← this, smul_assoc, one_smul]
              have hsc' (u : U) : c • u = algebraMap K A c • u := by
                have : c • (1 : A) = algebraMap K A c := by rw [Algebra.smul_def, mul_one]
                rw [← this, smul_assoc, one_smul]
              dsimp
              rw [hsc, hsc', ePW.map_smul] }
        have hsum : finrank K V + finrank K W = n := by
          rw [← Module.finrank_prod (R := K), ePWk.finrank_eq, hfin]
        have hVpos : 0 < finrank K V := Module.finrank_pos
        have hWpos : 0 < finrank K W := Module.finrank_pos
        have hVlt : finrank K V < n := by omega
        have hWlt : finrank K W < n := by omega
        obtain ⟨c₁, ⟨e₁⟩⟩ := ih (finrank K V) hVlt (lt_trans hVlt hn) V rfl
        obtain ⟨c₂, ⟨e₂⟩⟩ := ih (finrank K W) hWlt (lt_trans hWlt hn) W rfl
        exact ⟨c₁ + c₂,
          ⟨ePW.symm.trans ((e₁.prodCongr e₂).trans (powSumAddEquiv T c₁ c₂))⟩⟩

end PowSum

section BoundedImpliesRepFinite

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

private lemma repFinite_of_bounded
    (r : ℕ) (T : Fin r → FD K A)
    (hT : ∀ i, Indecomp K A (T i))
    (hbd : ∀ X : FD K A, Indecomp K A X →
      finrank K X.V ≤ finrank K A * (1 + ∑ i, finrank K (T i).V ^ 2) →
      ∃ i, Nonempty (X.V ≃ₗ[A] (T i).V)) :
    RepFinite K A := by
  classical
  refine ⟨r, T, hT, ?_⟩
  have hmain : ∀ n : ℕ, ∀ X : FD K A, finrank K X.V = n → Indecomp K A X →
      ∃ i, Nonempty (X.V ≃ₗ[A] (T i).V) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Y hfinY hYind
      by_contra hYnot
      have hB : finrank K A * (1 + ∑ i, finrank K (T i).V ^ 2) < n := by
        by_contra hle
        push Not at hle
        exact hYnot (hbd Y hYind (by simpa [hfinY] using hle))
      have : Nontrivial Y.V := hYind.1
      have hex_max : ∃ U : Submodule A Y.V, U ≠ ⊤ ∧
          ∀ W : Submodule A Y.V, W ≠ ⊤ → finrank K (W.restrictScalars K) ≤ finrank K (U.restrictScalars K) := by
        let S : Set ℕ := {m | ∃ U : Submodule A Y.V, U ≠ ⊤ ∧ finrank K (U.restrictScalars K) = m}
        have hSne : S.Nonempty := ⟨0, ⊥, bot_ne_top, by
          rw [Submodule.restrictScalars_bot]
          exact finrank_bot K Y.V⟩
        have hSbdd : BddAbove S := ⟨n, by
          rintro m ⟨U, _, rfl⟩
          rw [← hfinY]
          exact Submodule.finrank_le (U.restrictScalars K)⟩
        obtain ⟨U, hUne, hUfin⟩ := Nat.sSup_mem hSne hSbdd
        refine ⟨U, hUne, fun W hWne => ?_⟩
        rw [hUfin]
        exact le_csSup hSbdd ⟨W, hWne, rfl⟩
      obtain ⟨U, hUne, hUmax⟩ := hex_max
      have hU_lt : finrank K (U.restrictScalars K) < n := by
        rw [← hfinY]
        exact Submodule.finrank_lt (by
          intro htop
          apply hUne
          ext y
          simp only [Submodule.mem_top, iff_true]
          have : y ∈ U.restrictScalars K := by rw [htop]; trivial
          exact this)
      let Q := Y.V ⧸ U
      let π : Y.V →ₗ[A] Q := U.mkQ
      have hQnt : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hUne
      obtain ⟨s, hs0⟩ := exists_ne (0 : Q)
      let q : A →ₗ[A] Q := (LinearMap.toSpanSingleton A Q s)
      have hq_surj : Function.Surjective q := by
        have hrange_ne : LinearMap.range q ≠ ⊥ := by
          intro hbot
          have hmem : s ∈ LinearMap.range q := ⟨1, by simp [q]⟩
          rw [hbot] at hmem
          exact hs0 hmem
        let P : Submodule A Y.V := (LinearMap.range q).comap π
        have hUP : U ≤ P := by
          intro u hu
          change π u ∈ LinearMap.range q
          have : π u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
          rw [this]
          exact zero_mem _
        have hPgt : U < P := by
          refine lt_of_le_of_ne hUP ?_
          intro heq
          apply hrange_ne
          rw [eq_bot_iff]
          intro x hx
          obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective U x
          have hyP : y ∈ P := by
            change U.mkQ y ∈ LinearMap.range q
            change Submodule.Quotient.mk y ∈ LinearMap.range q
            rwa [hy]
          rw [← heq] at hyP
          change x = 0
          rw [← hy]
          exact (Submodule.Quotient.mk_eq_zero U).mpr hyP
        have hPtop : P = ⊤ := by
          by_contra hPne
          have hle := hUmax P hPne
          have hlt : finrank K (U.restrictScalars K) < finrank K (P.restrictScalars K) := by
            have hsub_lt : U.restrictScalars K < P.restrictScalars K := hPgt
            exact Submodule.finrank_lt_finrank_of_lt hsub_lt
          omega
        intro x
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective U x
        have hyP : y ∈ P := by rw [hPtop]; trivial
        change U.mkQ y ∈ LinearMap.range q at hyP
        change Submodule.Quotient.mk y ∈ LinearMap.range q at hyP
        rwa [hy] at hyP
      let K_id : Submodule A A := LinearMap.ker q
      have hQ_le_A : finrank K Q ≤ finrank K A := by
        let qk : A →ₗ[K] Q := q.restrictScalars K
        have hqk_surj : Function.Surjective qk := hq_surj
        exact LinearMap.finrank_le_finrank_of_surjective hqk_surj
      have hK_le_A : finrank K (K_id.restrictScalars K) ≤ finrank K A :=
        Submodule.finrank_le (K_id.restrictScalars K)
      have hUQ_eq : finrank K (U.restrictScalars K) + finrank K Q = n := by
        have h1 : finrank K (Y.V ⧸ U.restrictScalars K) + finrank K (U.restrictScalars K) = finrank K Y.V :=
          Submodule.finrank_quotient_add_finrank (U.restrictScalars K)
        have hQeq : Q ≃ₗ[K] (Y.V ⧸ U.restrictScalars K) :=
          { toFun := fun x => Quotient.liftOn' x (fun y => Submodule.Quotient.mk y) (fun y₁ y₂ h => by
              exact (Submodule.Quotient.eq _).mpr ((Submodule.quotientRel_def _).mp h))
            invFun := fun x => Quotient.liftOn' x (fun y => Submodule.Quotient.mk y) (fun y₁ y₂ h => by
              exact (Submodule.Quotient.eq _).mpr ((Submodule.quotientRel_def _).mp h))
            left_inv := fun x => by
              obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U x
              rfl
            right_inv := fun x => by
              obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (U.restrictScalars K) x
              rfl
            map_add' := fun x₁ x₂ => by
              obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective U x₁
              obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective U x₂
              rfl
            map_smul' := fun c x => by
              obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U x
              rfl }
        rw [hQeq.finrank_eq, add_comm, h1, hfinY]
      obtain ⟨c, ⟨Φ0⟩⟩ := decomp_below T n (fun X hXind hXlt => ih (finrank K X.V) hXlt X rfl hXind)
        (finrank K (U.restrictScalars K)) hU_lt (U.restrictScalars K) rfl
      let Φ : U ≃ₗ[A] PowSum T c := Φ0
      obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective U s
      let f : K_id →ₗ[A] U :=
        { toFun := fun a => ⟨a.val • y₀, by
            rw [← Submodule.Quotient.mk_eq_zero]
            have : π (a.val • y₀) = q a.val := by
              change a.val • π y₀ = a.val • s
              rw [show π y₀ = s from hy₀]
            change π (a.val • y₀) = 0
            rw [this]
            exact a.property⟩
          map_add' := fun a b => by
            ext
            exact add_smul a.val b.val y₀
          map_smul' := fun b a => by
            ext
            exact mul_smul b a.val y₀ }
      have hci : ∀ i : Fin r, c i ≤ finrank K (K_id.restrictScalars K →ₗ[K] (T i).V) := by
        intro i
        let fam : Fin (c i) → (K_id.restrictScalars K →ₗ[K] (T i).V) := fun j =>
          { toFun := fun a => Φ (f a) i j
            map_add' := fun a b => by
              change Φ (f ⟨a.val + b.val, K_id.add_mem a.property b.property⟩) i j =
                Φ (f ⟨a.val, a.property⟩) i j + Φ (f ⟨b.val, b.property⟩) i j
              have hab : (⟨a.val + b.val, K_id.add_mem a.property b.property⟩ : K_id) =
                  ⟨a.val, a.property⟩ + ⟨b.val, b.property⟩ := rfl
              rw [hab, f.map_add, Φ.map_add]
              rfl
            map_smul' := fun k a => by
              change Φ (f (k • a)) i j = k • Φ (f a) i j
              have hsc1 : k • a = algebraMap K A k • a := by
                ext
                change k • a.val = algebraMap K A k * a.val
                exact Algebra.smul_def k a.val
              have : f (algebraMap K A k • a) = algebraMap K A k • f a := f.map_smul _ _
              rw [hsc1, this, Φ.map_smul]
              change algebraMap K A k • Φ (f a) i j = k • Φ (f a) i j
              have h1 : k • (1 : A) = algebraMap K A k := by rw [Algebra.smul_def, mul_one]
              rw [← h1, smul_assoc, one_smul] }
        have hli : LinearIndependent K fam := by
          rw [Fintype.linearIndependent_iff]
          intro α hα
          by_contra hnotzero
          push Not at hnotzero
          obtain ⟨j₀, hj₀⟩ := hnotzero
          let ψ : U →ₗ[A] (T i).V :=
            { toFun := fun u => ∑ j : Fin (c i), α j • (Φ u i j)
              map_add' := fun u v => by
                simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
              map_smul' := fun a u => by
                simp only [RingHom.id_apply, Finset.smul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Φ.map_smul]
                exact smul_comm_alg (α j) a (Φ u i j) }
          let mkVec (v : (T i).V) : PowSum T c :=
            Pi.single (M := fun i' => Fin (c i') → (T i').V) i
              (Pi.single (M := fun _ => (T i).V) j₀ ((α j₀)⁻¹ • v))
          have hmk_add : ∀ t₁ t₂ : (T i).V, mkVec (t₁ + t₂) = mkVec t₁ + mkVec t₂ := by
            intro t₁ t₂
            funext i' j'
            by_cases hi : i' = i
            · subst hi
              by_cases hj : j' = j₀
              · subst hj; simp [mkVec, Pi.single_eq_same, smul_add]
              · simp [mkVec, Pi.single_eq_same, Pi.single_eq_of_ne hj]
            · simp [mkVec, Pi.single_eq_of_ne hi]
          have hmk_smul : ∀ (a : A) (t : (T i).V), mkVec (a • t) = a • mkVec t := by
            intro a t
            funext i' j'
            by_cases hi : i' = i
            · subst hi
              by_cases hj : j' = j₀
              · simp only [mkVec, Pi.single_eq_same, Pi.smul_apply, hj]
                exact smul_comm_alg (α j₀)⁻¹ a t
              · simp [mkVec, Pi.single_eq_same, Pi.single_eq_of_ne hj]
            · simp [mkVec, Pi.single_eq_of_ne hi]
          let s_sec : (T i).V →ₗ[A] U :=
            { toFun := fun t => Φ.symm (mkVec t)
              map_add' := fun t₁ t₂ => by rw [hmk_add, Φ.symm.map_add]
              map_smul' := fun a t => by
                change Φ.symm (mkVec (a • t)) = a • Φ.symm (mkVec t)
                rw [hmk_smul, Φ.symm.map_smul] }
          have hψs : ∀ t : (T i).V, ψ (s_sec t) = t := by
            intro t
            change ∑ j : Fin (c i), α j • (Φ (Φ.symm (mkVec t)) i j) = t
            rw [Φ.apply_symm_apply]
            have hsum_single : ∑ j : Fin (c i), α j • (mkVec t i j) =
                α j₀ • ((α j₀)⁻¹ • t) := by
              rw [Finset.sum_eq_single j₀]
              · simp [mkVec, Pi.single_eq_same]
              · intro j _ hj
                simp [mkVec, Pi.single_eq_same, Pi.single_eq_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ j₀) h
            rw [hsum_single, smul_smul, mul_inv_cancel₀ hj₀, one_smul]
          have hψf : ∀ a : K_id, ψ (f a) = 0 := by
            intro a
            have h0 := LinearMap.congr_fun hα ⟨a.val, a.property⟩
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h0
            exact h0
          have hsub_ext : ∀ y : Y.V, ∃ a : A, y - a • y₀ ∈ U := by
            intro y
            obtain ⟨a, ha⟩ := hq_surj (π y)
            refine ⟨a, ?_⟩
            rw [← Submodule.Quotient.mk_eq_zero]
            have : π (y - a • y₀) = π y - q a := by
              change π (y - a • y₀) = π y - a • s
              rw [map_sub, map_smul, show π y₀ = s from hy₀]
            change π (y - a • y₀) = 0
            rw [this, ha, sub_self]
          have hwell : ∀ y : Y.V, ∀ a₁ a₂ : A,
              ∀ h₁ : y - a₁ • y₀ ∈ U, ∀ h₂ : y - a₂ • y₀ ∈ U,
              ψ ⟨y - a₁ • y₀, h₁⟩ = ψ ⟨y - a₂ • y₀, h₂⟩ := by
            intro y a₁ a₂ h₁ h₂
            have hk : a₂ - a₁ ∈ K_id := by
              change q (a₂ - a₁) = 0
              have : π ((a₂ - a₁) • y₀) = 0 := by
                have heq : (a₂ - a₁) • y₀ = (y - a₁ • y₀) - (y - a₂ • y₀) := by
                  rw [sub_smul]; abel
                rw [heq]
                exact (Submodule.Quotient.mk_eq_zero U).mpr (U.sub_mem h₁ h₂)
              have hqeq : q (a₂ - a₁) = π ((a₂ - a₁) • y₀) := by
                change (a₂ - a₁) • s = (a₂ - a₁) • π y₀
                rw [show π y₀ = s from hy₀]
              rw [hqeq, this]
            have hdiff : (⟨y - a₁ • y₀, h₁⟩ : U) - ⟨y - a₂ • y₀, h₂⟩ = f ⟨a₂ - a₁, hk⟩ := by
              ext
              change (y - a₁ • y₀) - (y - a₂ • y₀) = (a₂ - a₁) • y₀
              rw [sub_smul]; abel
            have : ψ ⟨y - a₁ • y₀, h₁⟩ - ψ ⟨y - a₂ • y₀, h₂⟩ = 0 := by
              rw [← map_sub, hdiff, hψf]
            exact sub_eq_zero.mp this
          let psiExt : Y.V →ₗ[A] (T i).V :=
            { toFun := fun y =>
                let h := hsub_ext y
                ψ ⟨y - h.choose • y₀, h.choose_spec⟩
              map_add' := fun y₁ y₂ => by
                dsimp
                let h₁ := hsub_ext y₁
                let h₂ := hsub_ext y₂
                let h₁₂ := hsub_ext (y₁ + y₂)
                have hmem : (y₁ + y₂) - (h₁.choose + h₂.choose) • y₀ ∈ U := by
                  have : (y₁ + y₂) - (h₁.choose + h₂.choose) • y₀ =
                      (y₁ - h₁.choose • y₀) + (y₂ - h₂.choose • y₀) := by
                    rw [add_smul]; abel
                  rw [this]
                  exact U.add_mem h₁.choose_spec h₂.choose_spec
                rw [hwell (y₁ + y₂) h₁₂.choose (h₁.choose + h₂.choose) h₁₂.choose_spec hmem]
                rw [← map_add]
                congr 1
                ext
                change (y₁ + y₂) - (h₁.choose + h₂.choose) • y₀ =
                  (y₁ - h₁.choose • y₀) + (y₂ - h₂.choose • y₀)
                rw [add_smul]; abel
              map_smul' := fun b y => by
                dsimp
                let h := hsub_ext y
                let hby := hsub_ext (b • y)
                have hmem : b • y - (b * h.choose) • y₀ ∈ U := by
                  have : b • y - (b * h.choose) • y₀ = b • (y - h.choose • y₀) := by
                    rw [smul_sub, mul_smul]
                  rw [this]
                  exact U.smul_mem b h.choose_spec
                rw [hwell (b • y) hby.choose (b * h.choose) hby.choose_spec hmem]
                rw [← map_smul]
                congr 1
                ext
                change b • y - (b * h.choose) • y₀ = b • (y - h.choose • y₀)
                rw [smul_sub, mul_smul] }
          let ιs : (T i).V →ₗ[A] Y.V := U.subtype.comp s_sec
          have hretr : ∀ t : (T i).V, psiExt (ιs t) = t := by
            intro t
            dsimp [psiExt, ιs]
            let h := hsub_ext (s_sec t).val
            have h0mem : (s_sec t).val - (0 : A) • y₀ ∈ U := by
              simp [(s_sec t).property]
            rw [hwell (s_sec t).val h.choose 0 h.choose_spec h0mem]
            have : (⟨(s_sec t).val - (0 : A) • y₀, h0mem⟩ : U) = s_sec t := by
              ext; simp
            rw [this, hψs]
          have hcompl : IsCompl (LinearMap.range ιs) (LinearMap.ker psiExt) := by
            refine ⟨?_, ?_⟩
            · rw [disjoint_iff_inf_le]
              rintro y ⟨⟨t, rfl⟩, hyker⟩
              have ht0 : t = 0 := by
                have := hretr t
                rw [show psiExt (ιs t) = 0 from hyker] at this
                exact this.symm
              subst ht0
              simp
            · rw [codisjoint_iff_le_sup]
              intro y _
              have : y = ιs (psiExt y) + (y - ιs (psiExt y)) := by abel
              rw [this]
              refine Submodule.add_mem_sup ⟨psiExt y, rfl⟩ ?_
              change psiExt (y - ιs (psiExt y)) = 0
              rw [map_sub, hretr, sub_self]
          have hrange_ne : LinearMap.range ιs ≠ ⊥ := by
            have : Nontrivial (T i).V := (hT i).1
            obtain ⟨t, ht0⟩ := exists_ne (0 : (T i).V)
            intro hbot
            have hmem : ιs t ∈ LinearMap.range ιs := ⟨t, rfl⟩
            rw [hbot] at hmem
            have : t = 0 := by
              rw [← hretr t, show ιs t = 0 from hmem, map_zero]
            exact ht0 this
          have hker_bot : LinearMap.ker psiExt = ⊥ :=
            (hYind.2 (LinearMap.range ιs) (LinearMap.ker psiExt) hcompl).resolve_left hrange_ne
          have hbij : Function.Bijective psiExt :=
            ⟨LinearMap.ker_eq_bot.mp hker_bot, fun t => ⟨ιs t, hretr t⟩⟩
          exact hYnot ⟨i, ⟨LinearEquiv.ofBijective psiExt hbij⟩⟩
        have hle := hli.fintype_card_le_finrank
        simpa [Fintype.card_fin] using hle
      have hU_le : finrank K (U.restrictScalars K) ≤ finrank K A * ∑ i : Fin r, finrank K (T i).V ^ 2 := by
        let Φk : U.restrictScalars K ≃ₗ[K] PowSum T c :=
          { toFun := Φ
            invFun := Φ.symm
            left_inv := Φ.left_inv
            right_inv := Φ.right_inv
            map_add' := Φ.map_add'
            map_smul' := fun s u => by
              dsimp
              have hsc1 : s • u = algebraMap K A s • u := by
                have h1 : s • (1 : A) = algebraMap K A s := by rw [Algebra.smul_def, mul_one]
                change s • (u : U) = algebraMap K A s • (u : U)
                rw [← h1, smul_assoc, one_smul]
              have hsc2 : s • Φ u = algebraMap K A s • Φ u := by
                funext i j
                have h1 : s • (1 : A) = algebraMap K A s := by rw [Algebra.smul_def, mul_one]
                change s • Φ u i j = algebraMap K A s • Φ u i j
                rw [← h1, smul_assoc, one_smul]
              rw [hsc1, hsc2]
              exact Φ.map_smul (algebraMap K A s) u }
        rw [Φk.finrank_eq, powSum_finrank T c]
        calc
          ∑ i : Fin r, c i * finrank K (T i).V
            ≤ ∑ i : Fin r, (finrank K (K_id.restrictScalars K →ₗ[K] (T i).V)) * finrank K (T i).V := by
              refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hci i)
          _ = ∑ i : Fin r, (finrank K (K_id.restrictScalars K) * finrank K (T i).V) * finrank K (T i).V := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Module.finrank_linearMap]
          _ ≤ ∑ i : Fin r, (finrank K A * finrank K (T i).V) * finrank K (T i).V := by
              refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_le_A)
          _ = finrank K A * ∑ i : Fin r, finrank K (T i).V ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
      have hn_le : n ≤ finrank K A * (1 + ∑ i : Fin r, finrank K (T i).V ^ 2) := by
        rw [← hUQ_eq]
        calc
          finrank K (U.restrictScalars K) + finrank K Q
            ≤ finrank K A * ∑ i : Fin r, finrank K (T i).V ^ 2 + finrank K A :=
              Nat.add_le_add hU_le hQ_le_A
          _ = finrank K A * (1 + ∑ i : Fin r, finrank K (T i).V ^ 2) := by ring
      omega
  intro X hXind
  exact hmain (finrank K X.V) X rfl hXind

end BoundedImpliesRepFinite

section TableAndFinite

variable {K M : Type} [Field K] [Monoid M]

omit [Monoid M] in
private lemma nonempty_fintype_of_fd (h : FiniteDimensional K (MonoidAlgebra K M)) :
    Nonempty (Fintype M) := by
  have : Module.Finite K (MonoidAlgebra K M) := h
  have : Finite M := Module.Finite.finite_basis (MonoidAlgebra.basis M K)
  exact ⟨Fintype.ofFinite M⟩

omit [Monoid M] in
private lemma fd_of_fintype [Fintype M] : FiniteDimensional K (MonoidAlgebra K M) := by
  exact Module.Finite.of_basis (MonoidAlgebra.basis M K)

omit [Monoid M] in
private lemma finrank_monoidAlgebra [Fintype M] :
    finrank K (MonoidAlgebra K M) = Fintype.card M := by
  exact Module.finrank_eq_card_basis (MonoidAlgebra.basis M K)

private lemma coeff_sum_single [Fintype M] [DecidableEq M] (v : M → K) (y : M) :
    (∑ z : M, v z • MonoidAlgebra.single z (1 : K)).coeff y = v y := by
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single, smul_eq_mul, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma expand_monoidAlgebra [Fintype M] [DecidableEq M] (f : MonoidAlgebra K M) :
    f = ∑ x : M, f.coeff x • MonoidAlgebra.single x (1 : K) := by
  ext x
  exact (coeff_sum_single (fun z => f.coeff z) x).symm

private lemma bilin_apply_eq_sum [Fintype M] [DecidableEq M]
    (B : LinearMap.BilinForm K (MonoidAlgebra K M)) (f g : MonoidAlgebra K M) :
    B f g = ∑ x : M, f.coeff x * ∑ y : M, g.coeff y *
      B (MonoidAlgebra.single x (1 : K)) (MonoidAlgebra.single y (1 : K)) := by
  have hf := expand_monoidAlgebra f
  have hg := expand_monoidAlgebra g
  calc
    B f g = B (∑ x : M, f.coeff x • MonoidAlgebra.single x (1 : K)) g := by
      rw [← hf]
    _ = ∑ x : M, f.coeff x * B (MonoidAlgebra.single x (1 : K)) g := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ x : M, f.coeff x * ∑ y : M, g.coeff y *
          B (MonoidAlgebra.single x (1 : K)) (MonoidAlgebra.single y (1 : K)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      calc
        B (MonoidAlgebra.single x (1 : K)) g
          = B (MonoidAlgebra.single x (1 : K)) (∑ y : M, g.coeff y • MonoidAlgebra.single y (1 : K)) := by
            rw [← hg]
        _ = ∑ y : M, g.coeff y *
              B (MonoidAlgebra.single x (1 : K)) (MonoidAlgebra.single y (1 : K)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [map_smul, smul_eq_mul]

private lemma tableTest_of_symmetric [Fintype M] [DecidableEq M]
    (h : SymmetricAlgebraOver K (MonoidAlgebra K M)) : TableTest K M := by
  obtain ⟨_, B, hnd, hsym, hassoc⟩ := h
  let w : M → K := fun x => B (MonoidAlgebra.single x 1) 1
  have hBxy : ∀ x y : M, B (MonoidAlgebra.single x (1 : K)) (MonoidAlgebra.single y (1 : K)) = w (x * y) := by
    intro x y
    have hmul : MonoidAlgebra.single x (1 : K) * MonoidAlgebra.single y (1 : K) = MonoidAlgebra.single (x * y) (1 : K) := by
      simp [MonoidAlgebra.single_mul_single]
    have h1 : B (MonoidAlgebra.single x (1 : K) * MonoidAlgebra.single y (1 : K)) 1 =
        B (MonoidAlgebra.single x (1 : K)) (MonoidAlgebra.single y (1 : K)) := by
      rw [hassoc, mul_one]
    rw [← h1, hmul]
  refine ⟨w, ?_, ?_⟩
  · intro x y
    rw [← hBxy x y, ← hBxy y x, hsym]
  · intro hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let g : MonoidAlgebra K M := ∑ y : M, v y • MonoidAlgebra.single y (1 : K)
    have hgc : ∀ y : M, g.coeff y = v y := coeff_sum_single v
    have hg0 : g ≠ 0 := by
      intro hgz
      apply hv0
      funext y
      rw [← hgc y, hgz, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rfl
    have hBg : ∀ f : MonoidAlgebra K M, B f g = 0 := by
      intro f
      rw [bilin_apply_eq_sum B f g]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : ∑ y : M, g.coeff y * B (MonoidAlgebra.single x (1 : K)) (MonoidAlgebra.single y (1 : K)) = 0 := by
        have := congrFun hMv x
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simpa [hgc, hBxy, mul_comm] using this
      rw [hx, mul_zero]
    exact hg0 (hnd.2 g (fun f => hBg f))

private lemma symmetric_of_tableTest [Fintype M] [DecidableEq M]
    (h : TableTest K M) : SymmetricAlgebraOver K (MonoidAlgebra K M) := by
  obtain ⟨w, hwsym, hwdet⟩ := h
  let wLin : MonoidAlgebra K M →ₗ[K] K :=
    (Finsupp.linearCombination K w).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have hwLin_single : ∀ x : M, wLin (MonoidAlgebra.single x (1 : K)) = w x := by
    intro x
    change Finsupp.linearCombination K w ((MonoidAlgebra.single x (1 : K)).coeff) = w x
    rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul]
  let B : LinearMap.BilinForm K (MonoidAlgebra K M) :=
    LinearMap.mk₂ K (fun f g => wLin (f * g))
      (fun f₁ f₂ g => by rw [add_mul, map_add])
      (fun c f g => by rw [smul_mul_assoc, map_smul, smul_eq_mul])
      (fun f g₁ g₂ => by rw [mul_add, map_add])
      (fun c f g => by rw [mul_smul_comm, map_smul, smul_eq_mul])
  have hBxy : ∀ x y : M, B (MonoidAlgebra.single x (1 : K)) (MonoidAlgebra.single y (1 : K)) = w (x * y) := by
    intro x y
    change wLin (MonoidAlgebra.single x (1 : K) * MonoidAlgebra.single y (1 : K)) = w (x * y)
    rw [MonoidAlgebra.single_mul_single, one_mul, hwLin_single]
  have hsym : ∀ f g : MonoidAlgebra K M, B f g = B g f := by
    intro f g
    rw [bilin_apply_eq_sum B f g, bilin_apply_eq_sum B g f]
    simp_rw [hBxy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hwsym x y]
    ring
  have hassoc : ∀ f g h : MonoidAlgebra K M, B (f * g) h = B f (g * h) := by
    intro f g h
    change wLin (f * g * h) = wLin (f * (g * h))
    rw [mul_assoc]
  have hleft : ∀ f : MonoidAlgebra K M, (∀ g, B f g = 0) → f = 0 := by
    intro f hf
    let fv : M → K := fun x => f.coeff x
    have hMf : (Matrix.of (fun y x : M => w (y * x))).mulVec fv = 0 := by
      funext y
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have h0 : B f (MonoidAlgebra.single y (1 : K)) = 0 := hf _
      rw [bilin_apply_eq_sum B f (MonoidAlgebra.single y (1 : K))] at h0
      simp only [hBxy, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_mul, one_mul,
        zero_mul] at h0
      simpa [fv, hwsym, mul_comm] using h0
    have hf0 : fv = 0 := by
      by_contra hne
      exact hwdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fv, hne, hMf⟩)
    ext x
    have := congrFun hf0 x
    simpa [fv] using this
  refine ⟨fd_of_fintype, B, ⟨hleft, fun g hg => hleft g (fun f => by rw [hsym]; exact hg f)⟩,
    hsym, hassoc⟩

end TableAndFinite

end OMA.P_mo_273262_c2

theorem OMA.solution : type_of% @OMA.S_mo_273262_c2.main := by
  intro k m _ _
  constructor
  · rintro ⟨hsym, hrep⟩
    obtain ⟨fm⟩ := OMA.P_mo_273262_c2.nonempty_fintype_of_fd hsym.1
    let : Fintype m := fm
    let : DecidableEq m := Classical.decEq m
    refine ⟨fm, inferInstance, OMA.P_mo_273262_c2.tableTest_of_symmetric hsym, ?_⟩
    obtain ⟨r, T, hT, hcov⟩ := hrep
    exact ⟨r, T, hT, fun X hX _ => hcov X hX⟩
  · rintro ⟨fm, dm, htab, r, T, hT, hbd⟩
    let : Fintype m := fm
    let : DecidableEq m := dm
    have : FiniteDimensional k (MonoidAlgebra k m) := OMA.P_mo_273262_c2.fd_of_fintype
    refine ⟨OMA.P_mo_273262_c2.symmetric_of_tableTest htab, ?_⟩
    exact OMA.P_mo_273262_c2.repFinite_of_bounded r T hT (fun X hX hle =>
      hbd X hX (by rwa [← OMA.P_mo_273262_c2.finrank_monoidAlgebra (K := k) (M := m)]))
