import OMAStatements.S_arxiv_1905_07554_c3
import Mathlib

/-!
Proof of Conjecture 1 of arXiv:1905.07554 (The Lie algebra of classical mechanics).

Strategy:
1. Smooth phase-space observables under `poisson` form a real Lie algebra, and `evalObs`
   factors through `L(A, B) / classPIdeal`, proving the backward direction of `main`.
2. By Dynkin-Specht-Wever, `FreeLieAlgebra ℝ α → FreeAlgebra ℝ α` is injective.
3. For any `N`, we construct an explicit representation `toEndN N` of `FreeLN N` on the PBW
   space `USpace N = span (List (GenPos N) × Multiset (ComMagma N))` and prove
   `x ∈ classPIdealN N ↔ toEndN N x = 0`.
4. Using `toEndN`, bracketing with a fresh degree-0 generator `B_{last}` is injective modulo
   `classPIdealN` in every positive degree `m ≥ 1` (via a degree-counting projection for `m ≥ 2`,
   and via caterpillar injectivity in `ComMagma` for `m = 1`).
5. In degree `0`, exponential potentials `V_a(q) = exp ⟨λ_a, q⟩` evaluate `embedX u` to the
   unrooted-tree sum `unrooted u` weighted by edge products `∏ ⟨λ_a, λ_b⟩`. Edge-indicator
   vectors `λ` extract every single tree coefficient.
6. The map `ComMag[N] → Unrooted[N]` is injective via `ComMag[N] → Rooted[N] → DendN N`
   (using the Loday-Ronco dendriform algebra on planar binary trees, our closed-form surjectivity
   of `As ∘ Mag → Dend`, and the symmetric `B_+` map in any pre-Lie algebra).
7. Bi-homogeneity and polarization reduce an arbitrary relation in `FreeL` to a multilinear
   degree-0 relation in `FreeLN (k + m)`, completing the forward direction.

The phase-space setup `Obs`, `poisson`, `kinetic` is reused from `arxiv-1905.07554-c2`.
-/

namespace OMA.P_arxiv_1905_07554_c3

open OMA.S_arxiv_1905_07554_c3

/-! Section 1: Loday-Ronco dendriform algebra on planar binary trees -/

inductive PBT
  | leaf
  | node (l r : PBT)
  deriving DecidableEq

def PBT.size : PBT → ℕ
  | .leaf => 0
  | .node l r => l.size + r.size + 1

def PBT.x : PBT := .node .leaf .leaf

abbrev Dend0 : Type := PBT →₀ ℝ

noncomputable def mapDomainL {α β : Type*} (f : α → β) : (α →₀ ℝ) →ₗ[ℝ] (β →₀ ℝ) where
  toFun := Finsupp.mapDomain f
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' _ _ := Finsupp.mapDomain_smul _ _

lemma mapDomainL_apply {α β : Type*} (f : α → β) (x : α →₀ ℝ) :
    mapDomainL f x = Finsupp.mapDomain f x := rfl

lemma mapDomainL_single {α β : Type*} (f : α → β) (a : α) (c : ℝ) :
    mapDomainL f (Finsupp.single a c) = Finsupp.single (f a) c := Finsupp.mapDomain_single

lemma mem_support_mapDomain {α β : Type*} [DecidableEq β] {f : α → β} {s : α →₀ ℝ} {b : β}
    (hb : b ∈ (Finsupp.mapDomain f s).support) : ∃ a ∈ s.support, f a = b :=
  Finset.mem_image.mp (Finsupp.mapDomain_support hb)

noncomputable def nodeRight (l : PBT) : Dend0 →ₗ[ℝ] Dend0 :=
  mapDomainL (fun r => PBT.node l r)

noncomputable def nodeLeft (r : PBT) : Dend0 →ₗ[ℝ] Dend0 :=
  mapDomainL (fun l => PBT.node l r)

noncomputable def dendOps : ℕ → PBT → PBT → Dend0 × Dend0
  | 0, .leaf, t₂ => (0, Finsupp.single t₂ 1)
  | 0, _, _ => (0, 0)
  | _ + 1, .leaf, t₂ => (0, Finsupp.single t₂ 1)
  | _ + 1, t₁, .leaf => (Finsupp.single t₁ 1, 0)
  | n + 1, .node l₁ r₁, .node l₂ r₂ =>
    let p₁ := dendOps n r₁ (.node l₂ r₂)
    let p₂ := dendOps n (.node l₁ r₁) l₂
    (nodeRight l₁ (p₁.1 + p₁.2), nodeLeft r₂ (p₂.1 + p₂.2))

lemma dendOps_eq_of_le {n m : ℕ} {t₁ t₂ : PBT} (h₁ : t₁.size + t₂.size ≤ n)
    (h₂ : t₁.size + t₂.size ≤ m) : dendOps n t₁ t₂ = dendOps m t₁ t₂ := by
  induction n generalizing m t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂
    · cases m <;> rfl
    · simp [PBT.size] at h₁
    · simp [PBT.size] at h₁
    · simp [PBT.size] at h₁
  | succ n ih =>
    cases m with
    | zero =>
      cases t₁ <;> cases t₂
      · rfl
      · simp [PBT.size] at h₂
      · simp [PBT.size] at h₂
      · simp [PBT.size] at h₂
    | succ m =>
      cases t₁ with
      | leaf => rfl
      | node l₁ r₁ =>
        cases t₂ with
        | leaf => rfl
        | node l₂ r₂ =>
          simp only [dendOps]
          have ha : r₁.size + (PBT.node l₂ r₂).size ≤ n := by simp [PBT.size] at h₁ ⊢; omega
          have hb : r₁.size + (PBT.node l₂ r₂).size ≤ m := by simp [PBT.size] at h₂ ⊢; omega
          have hc : (PBT.node l₁ r₁).size + l₂.size ≤ n := by simp [PBT.size] at h₁ ⊢; omega
          have hd : (PBT.node l₁ r₁).size + l₂.size ≤ m := by simp [PBT.size] at h₂ ⊢; omega
          rw [ih ha hb, ih hc hd]

noncomputable def precT (t₁ t₂ : PBT) : Dend0 := (dendOps (t₁.size + t₂.size) t₁ t₂).1
noncomputable def succT (t₁ t₂ : PBT) : Dend0 := (dendOps (t₁.size + t₂.size) t₁ t₂).2
noncomputable def starT (t₁ t₂ : PBT) : Dend0 := precT t₁ t₂ + succT t₁ t₂

lemma precT_leaf_left (t : PBT) : precT .leaf t = 0 := by
  unfold precT
  cases h : t.size with
  | zero =>
    cases t with
    | leaf => rfl
    | node l r => simp [PBT.size] at h
  | succ n => simp [PBT.size, h, dendOps]

lemma succT_leaf_left (t : PBT) : succT .leaf t = Finsupp.single t 1 := by
  unfold succT
  cases h : t.size with
  | zero =>
    cases t with
    | leaf => rfl
    | node l r => simp [PBT.size] at h
  | succ n => simp [PBT.size, h, dendOps]

lemma precT_leaf_right {t : PBT} (ht : t ≠ .leaf) : precT t .leaf = Finsupp.single t 1 := by
  unfold precT
  cases t with
  | leaf => exact absurd rfl ht
  | node l r => simp [PBT.size, dendOps]

lemma succT_leaf_right {t : PBT} (ht : t ≠ .leaf) : succT t .leaf = 0 := by
  unfold succT
  cases t with
  | leaf => exact absurd rfl ht
  | node l r => simp [PBT.size, dendOps]

lemma starT_leaf_left (t : PBT) : starT .leaf t = Finsupp.single t 1 := by
  simp [starT, precT_leaf_left, succT_leaf_left]

lemma starT_leaf_right (t : PBT) : starT t .leaf = Finsupp.single t 1 := by
  by_cases h : t = .leaf
  · subst h; exact starT_leaf_left .leaf
  · simp [starT, precT_leaf_right h, succT_leaf_right h]

lemma precT_node (l₁ r₁ l₂ r₂ : PBT) :
    precT (.node l₁ r₁) (.node l₂ r₂) = nodeRight l₁ (starT r₁ (.node l₂ r₂)) := by
  unfold precT starT precT succT
  have h1 : (PBT.node l₁ r₁).size + (PBT.node l₂ r₂).size =
      (l₁.size + r₁.size + (l₂.size + r₂.size + 1)) + 1 := by simp [PBT.size]; omega
  rw [h1]
  simp only [dendOps]
  have hle : r₁.size + (PBT.node l₂ r₂).size ≤ l₁.size + r₁.size + (l₂.size + r₂.size + 1) := by
    dsimp [PBT.size]; omega
  rw [dendOps_eq_of_le hle le_rfl]

lemma succT_node (l₁ r₁ l₂ r₂ : PBT) :
    succT (.node l₁ r₁) (.node l₂ r₂) = nodeLeft r₂ (starT (.node l₁ r₁) l₂) := by
  unfold succT starT precT succT
  have h1 : (PBT.node l₁ r₁).size + (PBT.node l₂ r₂).size =
      (l₁.size + r₁.size + (l₂.size + r₂.size + 1)) + 1 := by simp [PBT.size]; omega
  rw [h1]
  simp only [dendOps]
  have hle : (PBT.node l₁ r₁).size + l₂.size ≤ l₁.size + r₁.size + (l₂.size + r₂.size + 1) := by
    dsimp [PBT.size]; omega
  rw [dendOps_eq_of_le hle le_rfl]

lemma dendOps_size : ∀ n : ℕ, ∀ t₁ t₂ : PBT, t₁.size + t₂.size ≤ n →
    (∀ t ∈ (dendOps n t₁ t₂).1.support, t.size = t₁.size + t₂.size) ∧
    (∀ t ∈ (dendOps n t₁ t₂).2.support, t.size = t₁.size + t₂.size) := by
  intro n
  induction n with
  | zero =>
    intro t₁ t₂ h
    cases t₁ <;> cases t₂
    · constructor
      · intro t ht; simp [dendOps] at ht
      · intro t ht; simp only [dendOps] at ht
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
        subst this; rfl
    all_goals simp [PBT.size] at h
  | succ n ih =>
    intro t₁ t₂ h
    cases t₁ with
    | leaf =>
      constructor
      · intro t ht; simp [dendOps] at ht
      · intro t ht; simp only [dendOps] at ht
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
        subst this; simp [PBT.size]
    | node l₁ r₁ =>
      cases t₂ with
      | leaf =>
        constructor
        · intro t ht; simp only [dendOps] at ht
          have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
          subst this; simp [PBT.size]
        · intro t ht; simp [dendOps] at ht
      | node l₂ r₂ =>
        simp only [dendOps]
        have ha : r₁.size + (PBT.node l₂ r₂).size ≤ n := by simp [PBT.size] at h ⊢; omega
        have hb : (PBT.node l₁ r₁).size + l₂.size ≤ n := by simp [PBT.size] at h ⊢; omega
        have iha := ih r₁ (.node l₂ r₂) ha
        have ihb := ih (.node l₁ r₁) l₂ hb
        constructor
        · intro t ht
          obtain ⟨r, hr, rfl⟩ := mem_support_mapDomain ht
          rcases Finset.mem_union.mp (Finsupp.support_add hr) with h1 | h2
          · have := iha.1 r h1; simp [PBT.size] at this ⊢; omega
          · have := iha.2 r h2; simp [PBT.size] at this ⊢; omega
        · intro t ht
          obtain ⟨l, hl, rfl⟩ := mem_support_mapDomain ht
          rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
          · have := ihb.1 l h1; simp [PBT.size] at this ⊢; omega
          · have := ihb.2 l h2; simp [PBT.size] at this ⊢; omega

lemma precT_support_size {t₁ t₂ t : PBT} (ht : t ∈ (precT t₁ t₂).support) :
    t.size = t₁.size + t₂.size :=
  (dendOps_size (t₁.size + t₂.size) t₁ t₂ le_rfl).1 t ht

lemma succT_support_size {t₁ t₂ t : PBT} (ht : t ∈ (succT t₁ t₂).support) :
    t.size = t₁.size + t₂.size :=
  (dendOps_size (t₁.size + t₂.size) t₁ t₂ le_rfl).2 t ht

noncomputable def precL : Dend0 →ₗ[ℝ] Dend0 →ₗ[ℝ] Dend0 :=
  Finsupp.linearCombination ℝ (fun t₁ => Finsupp.linearCombination ℝ (fun t₂ => precT t₁ t₂))

noncomputable def succL : Dend0 →ₗ[ℝ] Dend0 →ₗ[ℝ] Dend0 :=
  Finsupp.linearCombination ℝ (fun t₁ => Finsupp.linearCombination ℝ (fun t₂ => succT t₁ t₂))

noncomputable def starL (a b : Dend0) : Dend0 := precL a b + succL a b
noncomputable def sqL (a b : Dend0) : Dend0 := precL a b - succL a b

lemma precL_single (t₁ t₂ : PBT) : precL (Finsupp.single t₁ 1) (Finsupp.single t₂ 1) = precT t₁ t₂ := by
  simp [precL]

lemma succL_single (t₁ t₂ : PBT) : succL (Finsupp.single t₁ 1) (Finsupp.single t₂ 1) = succT t₁ t₂ := by
  simp [succL]

lemma starL_single (t₁ t₂ : PBT) : starL (Finsupp.single t₁ 1) (Finsupp.single t₂ 1) = starT t₁ t₂ := by
  simp [starL, starT, precL_single, succL_single]

lemma precL_nodeRight (l : PBT) (a : Dend0) (t : PBT) :
    precL (nodeRight l a) (Finsupp.single t 1) =
      nodeRight l (starL a (Finsupp.single t 1)) := by
  cases t with
  | leaf =>
    refine Finsupp.induction_linear a (by simp [starL]) (fun x y hx hy => by
      simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]; abel) ?_
    intro r c
    rw [show Finsupp.single r c = c • Finsupp.single r 1 by simp [Finsupp.smul_single]]
    simp only [starL, map_smul, LinearMap.smul_apply, nodeRight, mapDomainL_single, precL_single,
      succL_single, precT_leaf_right (by simp : PBT.node l r ≠ .leaf), ← smul_add,
      show precT r .leaf + succT r .leaf = starT r .leaf from rfl, starT_leaf_right]
  | node l₂ r₂ =>
    refine Finsupp.induction_linear a (by simp [starL]) (fun x y hx hy => by
      simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]; abel) ?_
    intro r c
    rw [show Finsupp.single r c = c • Finsupp.single r 1 by simp [Finsupp.smul_single]]
    simp only [starL, map_smul, LinearMap.smul_apply, nodeRight, mapDomainL_single, precL_single,
      succL_single, precT_node, ← smul_add,
      show precT r (.node l₂ r₂) + succT r (.node l₂ r₂) = starT r (.node l₂ r₂) from rfl]

lemma succL_nodeLeft (r : PBT) (t : PBT) (a : Dend0) :
    succL (Finsupp.single t 1) (nodeLeft r a) =
      nodeLeft r (starL (Finsupp.single t 1) a) := by
  cases t with
  | leaf =>
    refine Finsupp.induction_linear a (by simp [starL]) (fun x y hx hy => by
      simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]; abel) ?_
    intro l c
    rw [show Finsupp.single l c = c • Finsupp.single l 1 by simp [Finsupp.smul_single]]
    simp only [starL, map_smul, nodeLeft, mapDomainL_single, precL_single, succL_single,
      succT_leaf_left, precT_leaf_left, smul_zero, zero_add]
  | node l₁ r₁ =>
    refine Finsupp.induction_linear a (by simp [starL]) (fun x y hx hy => by
      simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]; abel) ?_
    intro l c
    rw [show Finsupp.single l c = c • Finsupp.single l 1 by simp [Finsupp.smul_single]]
    simp only [starL, map_smul, LinearMap.smul_apply, nodeLeft, mapDomainL_single, precL_single,
      succL_single, succT_node, ← smul_add,
      show precT (.node l₁ r₁) l + succT (.node l₁ r₁) l = starT (.node l₁ r₁) l from rfl]

lemma precL_nodeLeft_gen (r : PBT) (a : Dend0) (t : PBT) (ht : t ≠ .leaf) :
    precL (nodeLeft r a) (Finsupp.single t 1) =
      Finsupp.linearCombination ℝ (fun l₁ => nodeRight l₁ (starT r t)) a := by
  cases t with
  | leaf => exact absurd rfl ht
  | node l₂ r₂ =>
    refine Finsupp.induction_linear a (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
    intro l₁ c
    simp [nodeLeft, mapDomainL_single, precL, precT_node, map_smul]

lemma succL_nodeRight_gen (l : PBT) (t : PBT) (ht : t ≠ .leaf) (a : Dend0) :
    succL (Finsupp.single t 1) (nodeRight l a) =
      Finsupp.linearCombination ℝ (fun r₂ => nodeLeft r₂ (starT t l)) a := by
  cases t with
  | leaf => exact absurd rfl ht
  | node l₁ r₁ =>
    refine Finsupp.induction_linear a (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
    intro r₂ c
    simp [nodeRight, mapDomainL_single, succL, succT_node, map_smul]

lemma dend_laws_PBT (n : ℕ) :
    ∀ t₁ t₂ t₃ : PBT, t₁.size + t₂.size + t₃.size ≤ n →
      (precL (precT t₁ t₂) (Finsupp.single t₃ 1) = precL (Finsupp.single t₁ 1) (starT t₂ t₃)) ∧
      (precL (succT t₁ t₂) (Finsupp.single t₃ 1) = succL (Finsupp.single t₁ 1) (precT t₂ t₃)) ∧
      (succL (starT t₁ t₂) (Finsupp.single t₃ 1) = succL (Finsupp.single t₁ 1) (succT t₂ t₃)) ∧
      (starL (starT t₁ t₂) (Finsupp.single t₃ 1) = starL (Finsupp.single t₁ 1) (starT t₂ t₃)) := by
  induction n with
  | zero =>
    intro t₁ t₂ t₃ h
    cases t₁ <;> cases t₂ <;> cases t₃
    · simp [precT_leaf_left, succT_leaf_left, starT_leaf_left, precL, succL, starL]
    all_goals simp [PBT.size] at h
  | succ n ih =>
    have ih_star : ∀ a b c : PBT, a.size + b.size + c.size ≤ n →
        starL (starT a b) (Finsupp.single c 1) = starL (Finsupp.single a 1) (starT b c) :=
      fun a b c h => (ih a b c h).2.2.2
    intro t₁ t₂ t₃ h
    have h123 :
        (precL (precT t₁ t₂) (Finsupp.single t₃ 1) = precL (Finsupp.single t₁ 1) (starT t₂ t₃)) ∧
        (precL (succT t₁ t₂) (Finsupp.single t₃ 1) = succL (Finsupp.single t₁ 1) (precT t₂ t₃)) ∧
        (succL (starT t₁ t₂) (Finsupp.single t₃ 1) = succL (Finsupp.single t₁ 1) (succT t₂ t₃)) := by
      refine ⟨?_, ?_, ?_⟩
      · cases t₁ with
        | leaf =>
          rw [precT_leaf_left, map_zero, LinearMap.zero_apply]
          symm
          refine Finsupp.induction_linear (starT t₂ t₃) (by simp) (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) ?_
          intro t c; simp [precL, precT_leaf_left]
        | node l₁ r₁ =>
          cases t₂ with
          | leaf => rw [precT_leaf_right (by simp), starT_leaf_left]
          | node l₂ r₂ =>
            rw [precT_node, precL_nodeRight]
            cases t₃ with
            | leaf =>
              rw [starT_leaf_right, precL_single, precT_node]
              have : starL (starT r₁ (.node l₂ r₂)) (Finsupp.single .leaf 1) = starT r₁ (.node l₂ r₂) := by
                refine Finsupp.induction_linear (starT r₁ (.node l₂ r₂)) (by simp [starL]) ?_ ?_
                · intro x y hx hy; simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; conv_rhs => rw [← hx, ← hy]
                  abel
                · intro t c
                  rw [show Finsupp.single t c = c • Finsupp.single t 1 by simp [Finsupp.smul_single]]
                  simp only [starL, map_smul, LinearMap.smul_apply, precL_single, succL_single, ← smul_add,
                    show precT t .leaf + succT t .leaf = starT t .leaf from rfl, starT_leaf_right]
              rw [this]
            | node l₃ r₃ =>
              have hsz : r₁.size + (PBT.node l₂ r₂).size + (PBT.node l₃ r₃).size ≤ n := by
                simp [PBT.size] at h ⊢; omega
              rw [ih_star _ _ _ hsz]
              have hgen : ∀ u : Dend0, (∀ t ∈ u.support, t ≠ .leaf) →
                  precL (Finsupp.single (.node l₁ r₁) 1) u = nodeRight l₁ (starL (Finsupp.single r₁ 1) u) := by
                intro u
                refine Finsupp.induction u (fun _ => by simp [starL]) ?_
                intro t c f ht hc ihf hu
                have ht' : t ≠ .leaf := hu t (by
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.notMem_support_iff.mp ht, add_zero]; exact hc)
                have hf' : ∀ s ∈ f.support, s ≠ .leaf := fun s hs => hu s (by
                  have hne : s ≠ t := fun heq => ht (heq ▸ hs)
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
                  exact Finsupp.mem_support_iff.mp hs)
                simp only [starL, map_add]
                rw [ihf hf']
                rw [show Finsupp.single t c = c • Finsupp.single t 1 by simp [Finsupp.smul_single]]
                cases t with
                | leaf => exact absurd rfl ht'
                | node lt rt =>
                  simp only [starL, map_smul, map_add, precL_single, succL_single, precT_node, starT, smul_add]
                  abel
              have hsupp : ∀ t ∈ (starT (.node l₂ r₂) (.node l₃ r₃)).support, t ≠ .leaf := by
                intro t ht
                simp only [starT, precT_node, succT_node] at ht
                rcases Finset.mem_union.mp (Finsupp.support_add ht) with h' | h'
                · obtain ⟨r, _, rfl⟩ := mem_support_mapDomain h'; simp
                · obtain ⟨l, _, rfl⟩ := mem_support_mapDomain h'; simp
              rw [hgen _ hsupp]
      · cases t₁ with
        | leaf =>
          rw [succT_leaf_left, precL_single]
          symm
          refine Finsupp.induction_linear (precT t₂ t₃) (by simp) (fun x y hx hy => by rw [map_add, hx, hy]) ?_
          intro t c; simp [succL, succT_leaf_left]
        | node l₁ r₁ =>
          cases t₂ with
          | leaf => rw [succT_leaf_right (by simp), precT_leaf_left, map_zero, map_zero, LinearMap.zero_apply]
          | node l₂ r₂ =>
            cases t₃ with
            | leaf =>
              rw [precT_leaf_right (by simp), succL_single, succT_node]
              refine Finsupp.induction_linear (starT (.node l₁ r₁) l₂) (by simp) (fun x y hx hy => by rw [map_add, map_add, LinearMap.add_apply, hx, hy]) ?_
              intro l c; simp [nodeLeft, mapDomainL_single, precL, precT_leaf_right]
            | node l₃ r₃ =>
              rw [succT_node, precT_node, precL_nodeLeft_gen r₂ _ _ (by simp), succL_nodeRight_gen l₂ _ (by simp)]
              refine Finsupp.induction_linear (starT r₂ (.node l₃ r₃)) (by simp [Finsupp.linearCombination_apply])
                (fun x y hx hy => by
                  simp only [map_add, Finsupp.linearCombination_apply, Finsupp.sum, smul_add,
                    Finset.sum_add_distrib] at hx hy ⊢
                  rw [hx, hy]) ?_
              intro r d
              simp only [Finsupp.linearCombination_single]
              refine Finsupp.induction_linear (starT (.node l₁ r₁) l₂) (by simp)
                (fun x y hx hy => by simp only [map_add, hx, hy, smul_add]) ?_
              intro l c
              simp only [Finsupp.linearCombination_single, nodeRight, nodeLeft, mapDomainL_single,
                Finsupp.smul_single, smul_eq_mul, mul_comm]
      · cases t₃ with
        | leaf =>
          cases t₁ with
          | leaf =>
            cases t₂ with
            | leaf => simp [starT_leaf_left, succT_leaf_left, succL_single]
            | node l₂ r₂ => rw [starT_leaf_left, succL_single, succT_leaf_right (by simp), map_zero]
          | node l₁ r₁ =>
            cases t₂ with
            | leaf => rw [starT_leaf_right, succT_leaf_left, succL_single]
            | node l₂ r₂ =>
              rw [succT_leaf_right (by simp), map_zero]
              have hsupp : ∀ t ∈ (starT (.node l₁ r₁) (.node l₂ r₂)).support, t ≠ .leaf := by
                intro t ht
                simp only [starT, precT_node, succT_node] at ht
                rcases Finset.mem_union.mp (Finsupp.support_add ht) with h' | h'
                · obtain ⟨r, _, rfl⟩ := mem_support_mapDomain h'; simp
                · obtain ⟨l, _, rfl⟩ := mem_support_mapDomain h'; simp
              have hgen : ∀ u : Dend0, (∀ t ∈ u.support, t ≠ .leaf) → succL u (Finsupp.single .leaf 1) = 0 := by
                intro u
                refine Finsupp.induction u (fun _ => by simp) ?_
                intro t c f ht hc ihf hu
                have ht' : t ≠ .leaf := hu t (by
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.notMem_support_iff.mp ht, add_zero]; exact hc)
                have hf' : ∀ s ∈ f.support, s ≠ .leaf := fun s hs => hu s (by
                  have hne : s ≠ t := fun heq => ht (heq ▸ hs)
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
                  exact Finsupp.mem_support_iff.mp hs)
                rw [map_add, LinearMap.add_apply, ihf hf', add_zero,
                  show Finsupp.single t c = c • Finsupp.single t 1 by simp [Finsupp.smul_single],
                  map_smul, LinearMap.smul_apply, succL_single, succT_leaf_right ht', smul_zero]
              exact hgen _ hsupp
        | node l₃ r₃ =>
          cases t₁ with
          | leaf =>
            rw [starT_leaf_left, succL_single]
            symm
            refine Finsupp.induction_linear (succT t₂ (.node l₃ r₃)) (by simp) (fun x y hx hy => by rw [map_add, hx, hy]) ?_
            intro t c; simp [succL, succT_leaf_left]
          | node l₁ r₁ =>
            cases t₂ with
            | leaf => rw [starT_leaf_right, succT_leaf_left, succL_single]
            | node l₂ r₂ =>
              rw [succT_node, succL_nodeLeft]
              have hsz : (PBT.node l₁ r₁).size + (PBT.node l₂ r₂).size + l₃.size ≤ n := by
                simp [PBT.size] at h ⊢; omega
              rw [← ih_star _ _ _ hsz]
              have hsupp : ∀ t ∈ (starT (.node l₁ r₁) (.node l₂ r₂)).support, t ≠ .leaf := by
                intro t ht
                simp only [starT, precT_node, succT_node] at ht
                rcases Finset.mem_union.mp (Finsupp.support_add ht) with h' | h'
                · obtain ⟨r, _, rfl⟩ := mem_support_mapDomain h'; simp
                · obtain ⟨l, _, rfl⟩ := mem_support_mapDomain h'; simp
              have hgen : ∀ u : Dend0, (∀ t ∈ u.support, t ≠ .leaf) →
                  succL u (Finsupp.single (.node l₃ r₃) 1) = nodeLeft r₃ (starL u (Finsupp.single l₃ 1)) := by
                intro u
                refine Finsupp.induction u (fun _ => by simp [starL]) ?_
                intro t c f ht hc ihf hu
                have ht' : t ≠ .leaf := hu t (by
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.notMem_support_iff.mp ht, add_zero]; exact hc)
                have hf' : ∀ s ∈ f.support, s ≠ .leaf := fun s hs => hu s (by
                  have hne : s ≠ t := fun heq => ht (heq ▸ hs)
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
                  exact Finsupp.mem_support_iff.mp hs)
                have hrec := ihf hf'
                cases t with
                | leaf => exact absurd rfl ht'
                | node lt rt =>
                  simp only [starL, map_add, LinearMap.add_apply] at hrec ⊢
                  rw [hrec]
                  rw [show Finsupp.single (PBT.node lt rt) c = c • Finsupp.single (PBT.node lt rt) 1 by simp [Finsupp.smul_single]]
                  simp only [map_smul, LinearMap.smul_apply, precL_single, succL_single, succT_node, starT, map_add, smul_add]
                  abel
              exact hgen _ hsupp
    refine ⟨h123.1, h123.2.1, h123.2.2, ?_⟩
    change precL (precT t₁ t₂ + succT t₁ t₂) (Finsupp.single t₃ 1) + succL (starT t₁ t₂) (Finsupp.single t₃ 1) =
      precL (Finsupp.single t₁ 1) (starT t₂ t₃) + succL (Finsupp.single t₁ 1) (precT t₂ t₃ + succT t₂ t₃)
    rw [map_add, LinearMap.add_apply, map_add, h123.1, h123.2.1, h123.2.2, add_assoc]

lemma dend0_law1 (a b c : Dend0) : precL (precL a b) c = precL a (starL b c) := by
  refine Finsupp.induction_linear a (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro t₁ r₁
  refine Finsupp.induction_linear b (by simp [starL]) (fun x y hx hy => by
    simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]; abel) ?_
  intro t₂ r₂
  refine Finsupp.induction_linear c (by simp [starL]) (fun x y hx hy => by
    simp only [starL, map_add] at hx hy ⊢; rw [hx, hy]; abel) ?_
  intro t₃ r₃
  have h := (dend_laws_PBT (t₁.size + t₂.size + t₃.size) t₁ t₂ t₃ le_rfl).1
  rw [show Finsupp.single t₁ r₁ = r₁ • Finsupp.single t₁ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₂ r₂ = r₂ • Finsupp.single t₂ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₃ r₃ = r₃ • Finsupp.single t₃ 1 by simp [Finsupp.smul_single]]
  simp only [starL, map_smul, LinearMap.smul_apply, precL_single, succL_single]
  rw [← smul_add, ← smul_add, map_smul, map_smul,
    show precT t₂ t₃ + succT t₂ t₃ = starT t₂ t₃ from rfl, h]
  rw [smul_comm r₂ r₁, smul_comm r₃ r₁]

lemma dend0_law2 (a b c : Dend0) : precL (succL a b) c = succL a (precL b c) := by
  refine Finsupp.induction_linear a (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro t₁ r₁
  refine Finsupp.induction_linear b (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro t₂ r₂
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro t₃ r₃
  have h := (dend_laws_PBT (t₁.size + t₂.size + t₃.size) t₁ t₂ t₃ le_rfl).2.1
  simp only [show Finsupp.single t₁ r₁ = r₁ • Finsupp.single t₁ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₂ r₂ = r₂ • Finsupp.single t₂ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₃ r₃ = r₃ • Finsupp.single t₃ 1 by simp [Finsupp.smul_single],
    map_smul, LinearMap.smul_apply, precL_single, succL_single]
  rw [h]

lemma dend0_law3 (a b c : Dend0) : succL (starL a b) c = succL a (succL b c) := by
  refine Finsupp.induction_linear a (by simp [starL]) (fun x y hx hy => by
    simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; rw [← hx, ← hy]; abel) ?_
  intro t₁ r₁
  refine Finsupp.induction_linear b (by simp [starL]) (fun x y hx hy => by
    simp only [starL, map_add, LinearMap.add_apply] at hx hy ⊢; rw [← hx, ← hy]; abel) ?_
  intro t₂ r₂
  refine Finsupp.induction_linear c (by simp [starL]) (fun x y hx hy => by
    simp only [starL, map_add] at hx hy ⊢; rw [← hx, ← hy]) ?_
  intro t₃ r₃
  have h := (dend_laws_PBT (t₁.size + t₂.size + t₃.size) t₁ t₂ t₃ le_rfl).2.2.1
  rw [show Finsupp.single t₁ r₁ = r₁ • Finsupp.single t₁ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₂ r₂ = r₂ • Finsupp.single t₂ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₃ r₃ = r₃ • Finsupp.single t₃ 1 by simp [Finsupp.smul_single]]
  simp only [starL, map_smul, LinearMap.smul_apply, precL_single, succL_single]
  rw [← smul_add, ← smul_add, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    show precT t₁ t₂ + succT t₁ t₂ = starT t₁ t₂ from rfl, h]

/-! Section 2: Surjectivity of `As ∘ Mag → Dend` and Injectivity of `Mag → Dend` -/

section AbstractDend

variable {D : Type*} [AddCommGroup D] [Module ℝ D]
variable (prec succ : D →ₗ[ℝ] D →ₗ[ℝ] D)

def dStar (a b : D) : D := prec a b + succ a b
def dSq (a b : D) : D := prec a b - succ a b

lemma dStar_assoc (h1 : ∀ a b c : D, prec (prec a b) c = prec a (dStar prec succ b c))
    (h2 : ∀ a b c : D, prec (succ a b) c = succ a (prec b c))
    (h3 : ∀ a b c : D, succ (dStar prec succ a b) c = succ a (succ b c))
    (a b c : D) : dStar prec succ (dStar prec succ a b) c = dStar prec succ a (dStar prec succ b c) := by
  have h1' := h1 a b c
  have h2' := h2 a b c
  have h3' := h3 a b c
  simp only [dStar, map_add, LinearMap.add_apply] at h1' h2' h3' ⊢
  rw [h1', h2', h3']; abel

def rlistStar : List D → D
  | [] => 0
  | [x] => x
  | x :: y :: rest => dStar prec succ x (rlistStar (y :: rest))

lemma rlistStar_append (h1 : ∀ a b c : D, prec (prec a b) c = prec a (dStar prec succ b c))
    (h2 : ∀ a b c : D, prec (succ a b) c = succ a (prec b c))
    (h3 : ∀ a b c : D, succ (dStar prec succ a b) c = succ a (succ b c))
    (l₁ l₂ : List D) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    rlistStar prec succ (l₁ ++ l₂) = dStar prec succ (rlistStar prec succ l₁) (rlistStar prec succ l₂) := by
  induction l₁ with
  | nil => exact absurd rfl hl₁
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl hl₂
      | cons y ys => rfl
    | cons y ys =>
      have hne : y :: ys ≠ [] := by simp
      change dStar prec succ x (rlistStar prec succ ((y :: ys) ++ l₂)) =
        dStar prec succ (dStar prec succ x (rlistStar prec succ (y :: ys))) (rlistStar prec succ l₂)
      rw [ih hne, dStar_assoc prec succ h1 h2 h3]

def S_le (M : Submodule ℝ D) (n : ℕ) : Submodule ℝ D :=
  Submodule.span ℝ {z : D | ∃ l : List D, 1 ≤ l.length ∧ l.length ≤ n ∧ (∀ x ∈ l, x ∈ M) ∧ z = rlistStar prec succ l}

lemma S_le_mono (M : Submodule ℝ D) {m n : ℕ} (h : m ≤ n) : S_le prec succ M m ≤ S_le prec succ M n := by
  apply Submodule.span_mono
  rintro z ⟨l, h1, h2, hm, rfl⟩
  exact ⟨l, h1, h2.trans h, hm, rfl⟩

lemma mem_S_le_of_mem (M : Submodule ℝ D) {n : ℕ} {l : List D} (h1 : 1 ≤ l.length) (h2 : l.length ≤ n)
    (hm : ∀ x ∈ l, x ∈ M) : rlistStar prec succ l ∈ S_le prec succ M n :=
  Submodule.subset_span ⟨l, h1, h2, hm, rfl⟩

lemma S_le_one (M : Submodule ℝ D) {x : D} (hx : x ∈ M) : x ∈ S_le prec succ M 1 :=
  mem_S_le_of_mem prec succ M (l := [x]) (by simp) (by simp) (by simpa)

theorem dend_surj_step
    (h1 : ∀ a b c : D, prec (prec a b) c = prec a (dStar prec succ b c))
    (h2 : ∀ a b c : D, prec (succ a b) c = succ a (prec b c))
    (h3 : ∀ a b c : D, succ (dStar prec succ a b) c = succ a (succ b c))
    (M : Submodule ℝ D)
    (hM : ∀ x ∈ M, ∀ y ∈ M, dSq prec succ x y ∈ M) :
    ∀ n : ℕ, 2 ≤ n →
      (∀ l₁ l₂ : List D, 1 ≤ l₁.length → 1 ≤ l₂.length → l₁.length + l₂.length = n →
        (∀ x ∈ l₁, x ∈ M) → (∀ y ∈ l₂, y ∈ M) →
        prec (rlistStar prec succ l₁) (rlistStar prec succ l₂) -
          ((l₁.length : ℝ) / (n : ℝ)) • rlistStar prec succ (l₁ ++ l₂) ∈ S_le prec succ M (n - 1)) ∧
      (∀ l₁ l₂ : List D, 1 ≤ l₁.length → 1 ≤ l₂.length → l₁.length + l₂.length = n →
        (∀ x ∈ l₁, x ∈ M) → (∀ y ∈ l₂, y ∈ M) →
        succ (rlistStar prec succ l₁) (rlistStar prec succ l₂) -
          ((l₂.length : ℝ) / (n : ℝ)) • rlistStar prec succ (l₁ ++ l₂) ∈ S_le prec succ M (n - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hclosed : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b < n →
        ∀ u ∈ S_le prec succ M a, ∀ v ∈ S_le prec succ M b,
          prec u v ∈ S_le prec succ M (a + b) ∧ succ u v ∈ S_le prec succ M (a + b) := by
      intro a b ha hb hab u hu v hv
      refine Submodule.span_induction (p := fun u _ => prec u v ∈ S_le prec succ M (a + b) ∧ succ u v ∈ S_le prec succ M (a + b)) ?_ ?_ ?_ ?_ hu
      · rintro u ⟨l₁, hl₁1, hl₁a, hm₁, rfl⟩
        refine Submodule.span_induction (p := fun v _ => prec (rlistStar prec succ l₁) v ∈ S_le prec succ M (a + b) ∧ succ (rlistStar prec succ l₁) v ∈ S_le prec succ M (a + b)) ?_ ?_ ?_ ?_ hv
        · rintro v ⟨l₂, hl₂1, hl₂b, hm₂, rfl⟩
          have hsub := ih (l₁.length + l₂.length) (by omega) (by omega)
          have hL := hsub.1 l₁ l₂ hl₁1 hl₂1 rfl hm₁ hm₂
          have hR := hsub.2 l₁ l₂ hl₁1 hl₂1 rfl hm₁ hm₂
          have hW : rlistStar prec succ (l₁ ++ l₂) ∈ S_le prec succ M (a + b) :=
            mem_S_le_of_mem prec succ M (by simp; omega) (by simp; omega)
              (by intro x hx; rcases List.mem_append.mp hx with h | h; exact hm₁ x h; exact hm₂ x h)
          have hL' := S_le_mono prec succ M (by omega : l₁.length + l₂.length - 1 ≤ a + b) hL
          have hR' := S_le_mono prec succ M (by omega : l₁.length + l₂.length - 1 ≤ a + b) hR
          exact ⟨by simpa using Submodule.add_mem _ hL' (Submodule.smul_mem _ ((l₁.length : ℝ) / ((l₁.length + l₂.length : ℕ) : ℝ)) hW),
                 by simpa using Submodule.add_mem _ hR' (Submodule.smul_mem _ ((l₂.length : ℝ) / ((l₁.length + l₂.length : ℕ) : ℝ)) hW)⟩
        · simp
        · intro v₁ v₂ _ _ ⟨h1L, h1R⟩ ⟨h2L, h2R⟩
          exact ⟨by rw [map_add]; exact Submodule.add_mem _ h1L h2L, by rw [map_add]; exact Submodule.add_mem _ h1R h2R⟩
        · intro c v₁ _ ⟨h1L, h1R⟩
          exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ c h1L, by rw [map_smul]; exact Submodule.smul_mem _ c h1R⟩
      · simp
      · intro u₁ u₂ _ _ ⟨h1L, h1R⟩ ⟨h2L, h2R⟩
        exact ⟨by simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1L h2L,
               by simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1R h2R⟩
      · intro c u₁ _ ⟨h1L, h1R⟩
        exact ⟨by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h1L,
               by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h1R⟩
    by_cases hn2 : n = 2
    · subst hn2
      constructor
      · intro l₁ l₂ hl₁ hl₂ hlen hm₁ hm₂
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : l₁.length = 1)
        obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (by omega : l₂.length = 1)
        have hsq : dSq prec succ x y ∈ M := hM x (hm₁ x (by simp)) y (hm₂ y (by simp))
        have heq : prec x y - ((1 : ℝ) / (2 : ℝ)) • dStar prec succ x y = ((1 : ℝ) / (2 : ℝ)) • dSq prec succ x y := by
          simp only [dStar, dSq, smul_add, smul_sub]; module
        have hmem := Submodule.smul_mem (S_le prec succ M 1) ((1 : ℝ) / 2) (S_le_one prec succ M hsq)
        rw [← heq] at hmem
        simpa [rlistStar] using hmem
      · intro l₁ l₂ hl₁ hl₂ hlen hm₁ hm₂
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : l₁.length = 1)
        obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (by omega : l₂.length = 1)
        have hsq : dSq prec succ x y ∈ M := hM x (hm₁ x (by simp)) y (hm₂ y (by simp))
        have heq : succ x y - ((1 : ℝ) / (2 : ℝ)) • dStar prec succ x y = (-(1 : ℝ) / (2 : ℝ)) • dSq prec succ x y := by
          simp only [dStar, dSq, smul_add, smul_sub]; module
        have hmem := Submodule.smul_mem (S_le prec succ M 1) (-(1 : ℝ) / 2) (S_le_one prec succ M hsq)
        rw [← heq] at hmem
        simpa [rlistStar] using hmem
    · have hn3 : 3 ≤ n := by omega
      have hmain : ∀ l : List D, l.length = n → (∀ x ∈ l, x ∈ M) →
          ∀ k : ℕ, 1 ≤ k → k < n →
            prec (rlistStar prec succ (l.take k)) (rlistStar prec succ (l.drop k)) -
              ((k : ℝ) / (n : ℝ)) • rlistStar prec succ l ∈ S_le prec succ M (n - 1) ∧
            succ (rlistStar prec succ (l.take k)) (rlistStar prec succ (l.drop k)) -
              (((n - k : ℕ) : ℝ) / (n : ℝ)) • rlistStar prec succ l ∈ S_le prec succ M (n - 1) := by
        intro l hlen hm
        set L : ℕ → D := fun k => prec (rlistStar prec succ (l.take k)) (rlistStar prec succ (l.drop k))
        set R : ℕ → D := fun k => succ (rlistStar prec succ (l.take k)) (rlistStar prec succ (l.drop k))
        set W : D := rlistStar prec succ l
        have hLR : ∀ k, 1 ≤ k → k < n → L k + R k = W := by
          intro k hk1 hkn
          have hne1 : l.take k ≠ [] := by intro h; have := congrArg List.length h; simp [hlen] at this; omega
          have hne2 : l.drop k ≠ [] := by intro h; have := congrArg List.length h; simp [hlen] at this; omega
          simpa [L, R, W, dStar, List.take_append_drop] using (rlistStar_append prec succ h1 h2 h3 (l.take k) (l.drop k) hne1 hne2).symm
        have hstepR : ∀ k, 2 ≤ k → k < n →
            R k - (((n - k : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) • R (k - 1) ∈ S_le prec succ M (n - 1) := by
          intro k hk2 hkn
          set A_l := l.take (k - 1)
          set B_l := (l.drop (k - 1)).take 1
          set C_l := l.drop k
          have hlenA : A_l.length = k - 1 := by simp [A_l, hlen]; omega
          have hlenB : B_l.length = 1 := by simp [B_l, hlen]; omega
          have hlenC : C_l.length = n - k := by simp [C_l, hlen]
          have hAB : A_l ++ B_l = l.take k := by
            have : l.take k = l.take ((k - 1) + 1) := by congr 1; omega
            rw [this, List.take_add]
          have hBC : B_l ++ C_l = l.drop (k - 1) := by
            have : l.drop k = (l.drop (k - 1)).drop 1 := by rw [List.drop_drop]; congr 1; omega
            rw [show C_l = (l.drop (k - 1)).drop 1 from this, List.take_append_drop]
          have hneA : A_l ≠ [] := by intro h; rw [h] at hlenA; simp at hlenA; omega
          have hneB : B_l ≠ [] := by intro h; rw [h] at hlenB; simp at hlenB
          have hneC : C_l ≠ [] := by intro h; rw [h] at hlenC; simp at hlenC; omega
          have hmA : ∀ x ∈ A_l, x ∈ M := fun x hx => hm x (List.mem_of_mem_take hx)
          have hmB : ∀ x ∈ B_l, x ∈ M := fun x hx => hm x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          have hmC : ∀ x ∈ C_l, x ∈ M := fun x hx => hm x (List.mem_of_mem_drop hx)
          have hRk : R k = succ (rlistStar prec succ A_l) (succ (rlistStar prec succ B_l) (rlistStar prec succ C_l)) := by
            have hR1 : R k = succ (rlistStar prec succ (A_l ++ B_l)) (rlistStar prec succ C_l) := by rw [hAB]
            rw [hR1, rlistStar_append prec succ h1 h2 h3 A_l B_l hneA hneB, h3]
          have hihBC := (ih (1 + (n - k)) (by omega) (by omega)).2 B_l C_l (by omega) (by omega) (by omega) hmB hmC
          set c : ℝ := ((n - k : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)
          have hsub_u : succ (rlistStar prec succ B_l) (rlistStar prec succ C_l) - c • rlistStar prec succ (l.drop (k - 1)) ∈
              S_le prec succ M (n - k) := by
            have h1' : (1 + (n - k)) - 1 = n - k := by omega
            have h2' : ((1 + (n - k) : ℕ) : ℝ) = ((n - k + 1 : ℕ) : ℝ) := by push_cast; ring
            simpa [c, hBC, hlenC, h1', h2'] using hihBC
          have hA_mem : rlistStar prec succ A_l ∈ S_le prec succ M (k - 1) :=
            mem_S_le_of_mem prec succ M (by omega) (by omega) hmA
          have hcl := (hclosed (k - 1) (n - k) (by omega) (by omega) (by omega) _ hA_mem _ hsub_u).2
          rw [show (k - 1) + (n - k) = n - 1 by omega] at hcl
          simpa [hRk, R, A_l, map_sub, map_smul] using hcl
        have hstepL : ∀ k, 2 ≤ k → k < n →
            L (k - 1) - (((k - 1 : ℕ) : ℝ) / (k : ℝ)) • L k ∈ S_le prec succ M (n - 1) := by
          intro k hk2 hkn
          set A_l := l.take (k - 1)
          set B_l := (l.drop (k - 1)).take 1
          set C_l := l.drop k
          have hlenA : A_l.length = k - 1 := by simp [A_l, hlen]; omega
          have hlenB : B_l.length = 1 := by simp [B_l, hlen]; omega
          have hlenC : C_l.length = n - k := by simp [C_l, hlen]
          have hAB : A_l ++ B_l = l.take k := by
            have : l.take k = l.take ((k - 1) + 1) := by congr 1; omega
            rw [this, List.take_add]
          have hBC : B_l ++ C_l = l.drop (k - 1) := by
            have : l.drop k = (l.drop (k - 1)).drop 1 := by rw [List.drop_drop]; congr 1; omega
            rw [show C_l = (l.drop (k - 1)).drop 1 from this, List.take_append_drop]
          have hneA : A_l ≠ [] := by intro h; rw [h] at hlenA; simp at hlenA; omega
          have hneB : B_l ≠ [] := by intro h; rw [h] at hlenB; simp at hlenB
          have hneC : C_l ≠ [] := by intro h; rw [h] at hlenC; simp at hlenC; omega
          have hmA : ∀ x ∈ A_l, x ∈ M := fun x hx => hm x (List.mem_of_mem_take hx)
          have hmB : ∀ x ∈ B_l, x ∈ M := fun x hx => hm x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          have hmC : ∀ x ∈ C_l, x ∈ M := fun x hx => hm x (List.mem_of_mem_drop hx)
          have hLk1 : L (k - 1) = prec (prec (rlistStar prec succ A_l) (rlistStar prec succ B_l)) (rlistStar prec succ C_l) := by
            have hL1 : L (k - 1) = prec (rlistStar prec succ A_l) (rlistStar prec succ (B_l ++ C_l)) := by rw [hBC]
            rw [hL1, rlistStar_append prec succ h1 h2 h3 B_l C_l hneB hneC, h1]
          have hihAB := (ih k (by omega) (by omega)).1 A_l B_l (by omega) (by omega) (by omega) hmA hmB
          set c : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
          have hsub_v : prec (rlistStar prec succ A_l) (rlistStar prec succ B_l) - c • rlistStar prec succ (l.take k) ∈
              S_le prec succ M (k - 1) := by
            simpa [c, hAB, hlenA] using hihAB
          have hC_mem : rlistStar prec succ C_l ∈ S_le prec succ M (n - k) :=
            mem_S_le_of_mem prec succ M (by omega) (by omega) hmC
          have hcl := (hclosed (k - 1) (n - k) (by omega) (by omega) (by omega) _ hsub_v _ hC_mem).1
          rw [show (k - 1) + (n - k) = n - 1 by omega] at hcl
          simpa [hLk1, L, C_l, map_sub, map_smul] using hcl
        have hR2 := hstepR 2 le_rfl (by omega)
        have hL1 := hstepL 2 le_rfl (by omega)
        have hLR1 := hLR 1 le_rfl (by omega)
        have hLR2 := hLR 2 (by omega) (by omega)
        have hR1 : R 1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) • W ∈ S_le prec succ M (n - 1) := by
          have hcomb := Submodule.sub_mem _ hL1 (Submodule.smul_mem _ ((1 : ℝ) / 2) hR2)
          have hcoeff_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnat1 : ((n - 2 + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by congr 1; omega
          have hnat2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
          have hnat3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
          have hn1_ne' : (n : ℝ) - 1 ≠ 0 := by rw [← hnat3]; exact hn1_ne
          have hscal := Submodule.smul_mem _ (-((2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ))) hcomb
          have hid : (-((2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ))) •
              ((L 1 - (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) • L 2) -
                ((1 : ℝ) / 2) • (R 2 - (((n - 2 : ℕ) : ℝ) / ((n - 2 + 1 : ℕ) : ℝ)) • R (2 - 1))) =
              R 1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) • W := by
            have hL1' : L 1 = W - R 1 := eq_sub_of_add_eq hLR1
            have hL2' : L 2 = W - R 2 := eq_sub_of_add_eq hLR2
            rw [hL1', hL2', hnat1]
            have h12 : (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
            rw [h12]; simp only [show 2 - 1 = 1 from rfl]
            have hc1 : (-((2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ))) *
                (-(1 : ℝ) + (1 / 2) * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) = 1 := by
              rw [hnat2, hnat3]; field_simp [hcoeff_ne, hn1_ne']; ring
            have hc2 : (-((2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ))) * ((1 : ℝ) - 1 / 2) =
                -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by field_simp [hcoeff_ne]; ring
            have hexp : ((W - R 1 - (1 / 2 : ℝ) • (W - R 2)) -
                (1 / 2 : ℝ) • (R 2 - (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) • R 1)) =
                ((1 : ℝ) - 1 / 2) • W + (-(1 : ℝ) + (1 / 2) * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) • R 1 := by
              module
            rw [hexp, smul_add, smul_smul, smul_smul, hc1, hc2, one_smul, neg_smul, add_comm, sub_eq_add_neg]
          rwa [hid] at hscal
        have hRk_all : ∀ k, 1 ≤ k → k < n →
            R k - (((n - k : ℕ) : ℝ) / (n : ℝ)) • W ∈ S_le prec succ M (n - 1) := by
          intro k
          induction k with
          | zero => intro hk; omega
          | succ m ihm =>
            intro _ hmn
            by_cases hm0 : m = 0
            · subst hm0; exact hR1
            · have hprev := ihm (by omega) (by omega)
              have hstep := hstepR (m + 1) (by omega) hmn
              have hcomb := Submodule.add_mem _ hstep
                (Submodule.smul_mem _ (((n - (m + 1) : ℕ) : ℝ) / ((n - (m + 1) + 1 : ℕ) : ℝ)) hprev)
              have heq : (R (m + 1) - (((n - (m + 1) : ℕ) : ℝ) / ((n - (m + 1) + 1 : ℕ) : ℝ)) • R (m + 1 - 1)) +
                  (((n - (m + 1) : ℕ) : ℝ) / ((n - (m + 1) + 1 : ℕ) : ℝ)) •
                    (R m - (((n - m : ℕ) : ℝ) / (n : ℝ)) • W) =
                  R (m + 1) - (((n - (m + 1) : ℕ) : ℝ) / (n : ℝ)) • W := by
                have hnm : n - (m + 1) + 1 = n - m := by omega
                have hnm_ne : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                rw [show m + 1 - 1 = m from rfl, hnm, smul_sub, smul_smul]
                have hmul : (((n - (m + 1) : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) * (((n - m : ℕ) : ℝ) / (n : ℝ)) =
                    (((n - (m + 1) : ℕ) : ℝ) / (n : ℝ)) := by field_simp
                rw [hmul]; abel
              rwa [heq] at hcomb
        intro k hk1 hkn
        refine ⟨?_, hRk_all k hk1 hkn⟩
        have hneg := Submodule.neg_mem _ (hRk_all k hk1 hkn)
        have hLRk := hLR k hk1 hkn
        have heq : -(R k - (((n - k : ℕ) : ℝ) / (n : ℝ)) • W) = L k - ((k : ℝ) / (n : ℝ)) • W := by
          have hLk : L k = W - R k := eq_sub_of_add_eq hLRk
          rw [hLk]
          have hsum : ((k : ℝ) / (n : ℝ)) + (((n - k : ℕ) : ℝ) / (n : ℝ)) = 1 := by
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_sub (by omega)]; field_simp; ring
          have h1 : W = ((k : ℝ) / (n : ℝ)) • W + (((n - k : ℕ) : ℝ) / (n : ℝ)) • W := by
            rw [← add_smul, hsum, one_smul]
          calc -(R k - (((n - k : ℕ) : ℝ) / (n : ℝ)) • W)
              = (((n - k : ℕ) : ℝ) / (n : ℝ)) • W - R k := by abel
            _ = (((k : ℝ) / (n : ℝ)) • W + (((n - k : ℕ) : ℝ) / (n : ℝ)) • W) - R k - ((k : ℝ) / (n : ℝ)) • W := by abel
            _ = W - R k - ((k : ℝ) / (n : ℝ)) • W := by rw [← h1]
        rwa [heq] at hneg
      constructor
      · intro l₁ l₂ hl₁ hl₂ hlen hm₁ hm₂
        have h := (hmain (l₁ ++ l₂) (by simp [hlen]) (by intro x hx; rcases List.mem_append.mp hx with h | h; exact hm₁ x h; exact hm₂ x h) l₁.length hl₁ (by omega)).1
        simpa [List.take_left, List.drop_left] using h
      · intro l₁ l₂ hl₁ hl₂ hlen hm₁ hm₂
        have h := (hmain (l₁ ++ l₂) (by simp [hlen]) (by intro x hx; rcases List.mem_append.mp hx with h | h; exact hm₁ x h; exact hm₂ x h) l₁.length hl₁ (by omega)).2
        have hsub : n - l₁.length = l₂.length := by omega
        simpa [List.take_left, List.drop_left, hsub] using h

end AbstractDend

inductive FBT
  | leaf
  | mul (l r : FBT)
  deriving DecidableEq

def FBT.leaves : FBT → ℕ
  | .leaf => 1
  | .mul l r => l.leaves + r.leaves

lemma FBT.leaves_pos (t : FBT) : 1 ≤ t.leaves := by
  induction t with
  | leaf => simp [leaves]
  | mul l r ihl ihr => simp [leaves]; omega

def fbtToPbt : FBT → PBT
  | .leaf => .leaf
  | .mul l r => .node (fbtToPbt l) (fbtToPbt r)

def pbtToFbt : PBT → FBT
  | .leaf => .leaf
  | .node l r => .mul (pbtToFbt l) (pbtToFbt r)

lemma pbtToFbt_fbtToPbt (t : FBT) : pbtToFbt (fbtToPbt t) = t := by
  induction t with
  | leaf => rfl
  | mul l r ihl ihr => simp [fbtToPbt, pbtToFbt, ihl, ihr]

lemma fbtToPbt_pbtToFbt (t : PBT) : fbtToPbt (pbtToFbt t) = t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp [fbtToPbt, pbtToFbt, ihl, ihr]

lemma fbtToPbt_size (t : FBT) : (fbtToPbt t).size + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | mul l r ihl ihr => simp [fbtToPbt, PBT.size, FBT.leaves]; omega

def listFbtToPbt : List FBT → PBT
  | [] => .leaf
  | t :: ts => .node (fbtToPbt t) (listFbtToPbt ts)

def pbtToListFbt : PBT → List FBT
  | .leaf => []
  | .node l r => pbtToFbt l :: pbtToListFbt r

lemma pbtToListFbt_listFbtToPbt (l : List FBT) : pbtToListFbt (listFbtToPbt l) = l := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [listFbtToPbt, pbtToListFbt, pbtToFbt_fbtToPbt, ih]

lemma listFbtToPbt_pbtToListFbt (t : PBT) : listFbtToPbt (pbtToListFbt t) = t := by
  induction t with
  | leaf => rfl
  | node l r _ ihr => simp [listFbtToPbt, pbtToListFbt, fbtToPbt_pbtToFbt, ihr]

lemma listFbtToPbt_size (l : List FBT) : (listFbtToPbt l).size = (l.map FBT.leaves).sum := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp [listFbtToPbt, PBT.size, ih]
    have := fbtToPbt_size t
    omega

def pbtList : ℕ → List PBT
  | 0 => [.leaf]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap fun i =>
      (pbtList i.1).flatMap fun l =>
        (pbtList (n - i.1)).map fun r => PBT.node l r
termination_by n => n
decreasing_by
  all_goals have := i.2; omega

lemma mem_pbtList (n : ℕ) : ∀ t : PBT, t ∈ pbtList n ↔ t.size = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => intro t; cases t <;> simp [pbtList, PBT.size]
    | succ m =>
      intro t
      cases t with
      | leaf => simp [pbtList, PBT.size]
      | node l r =>
        simp only [pbtList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, PBT.node.injEq, PBT.size]
        constructor
        · rintro ⟨i, l', hl', r', hr', rfl, rfl⟩
          have hl := (ih i.1 i.2 l').mp hl'
          have hr := (ih (m - i.1) (by omega) r').mp hr'
          have := i.2
          omega
        · intro h
          refine ⟨⟨l.size, by omega⟩, l, (ih l.size (by omega) l).mpr rfl,
                  r, (ih (m - l.size) (by omega) r).mpr (by omega), rfl, rfl⟩

noncomputable instance fintypePBT (n : ℕ) : Fintype {t : PBT // t.size = n} :=
  Fintype.ofList ((pbtList n).pmap Subtype.mk (fun t ht => (mem_pbtList n t).mp ht))
    (fun ⟨t, ht⟩ => List.mem_pmap.mpr ⟨t, (mem_pbtList n t).mpr ht, rfl⟩)

def asMagEquivPBT (n : ℕ) :
    {l : List FBT // (l.map FBT.leaves).sum = n} ≃ {t : PBT // t.size = n} where
  toFun l := ⟨listFbtToPbt l.1, by rw [listFbtToPbt_size, l.2]⟩
  invFun t := ⟨pbtToListFbt t.1, by rw [← listFbtToPbt_size, listFbtToPbt_pbtToListFbt, t.2]⟩
  left_inv l := Subtype.ext (pbtToListFbt_listFbtToPbt l.1)
  right_inv t := Subtype.ext (listFbtToPbt_pbtToListFbt t.1)

noncomputable instance fintypeAsMag (n : ℕ) : Fintype {l : List FBT // (l.map FBT.leaves).sum = n} :=
  Fintype.ofEquiv _ (asMagEquivPBT n).symm

/-- Evaluation of `FBT` in `Dend0` under `sqL`. -/
noncomputable def evalFBT : FBT → Dend0
  | .leaf => Finsupp.single PBT.x 1
  | .mul l r => sqL (evalFBT l) (evalFBT r)

lemma evalFBT_support_size (t : FBT) : ∀ p ∈ (evalFBT t).support, p.size = t.leaves := by
  induction t with
  | leaf =>
    intro p hp
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    subst this; rfl
  | mul l r ihl ihr =>
    intro p hp
    simp only [evalFBT, sqL] at hp
    have hbin : ∀ (op : Dend0 →ₗ[ℝ] Dend0 →ₗ[ℝ] Dend0),
        (∀ a b c, c ∈ (op (Finsupp.single a 1) (Finsupp.single b 1)).support → c.size = a.size + b.size) →
        ∀ u v : Dend0, ∀ na nb : ℕ, (∀ a ∈ u.support, a.size = na) → (∀ b ∈ v.support, b.size = nb) →
        ∀ c ∈ (op u v).support, c.size = na + nb := by
      intro op hop u v na nb hu hv c hc
      by_contra hne
      have h0 : op u v c = 0 := by
        rw [← Finsupp.sum_single u, ← Finsupp.sum_single v, Finsupp.sum, Finsupp.sum,
          map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [map_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [show Finsupp.single a (u a) = u a • Finsupp.single a 1 by simp [Finsupp.smul_single],
          show Finsupp.single b (v b) = v b • Finsupp.single b 1 by simp [Finsupp.smul_single],
          map_smul, Finsupp.smul_apply, map_smul, LinearMap.smul_apply, Finsupp.smul_apply]
        have hzero : op (Finsupp.single a 1) (Finsupp.single b 1) c = 0 := by
          by_contra hne'
          have := hop a b c (Finsupp.mem_support_iff.mpr hne')
          rw [hu a ha, hv b hb] at this; exact hne this
        rw [hzero]; simp
      exact Finsupp.mem_support_iff.mp hc h0
    rcases Finset.mem_union.mp (Finsupp.support_sub hp) with h1 | h2
    · exact hbin precL (fun a b c hc => by rw [precL_single] at hc; exact precT_support_size hc)
        (evalFBT l) (evalFBT r) l.leaves r.leaves ihl ihr p h1
    · exact hbin succL (fun a b c hc => by rw [succL_single] at hc; exact succT_support_size hc)
        (evalFBT l) (evalFBT r) l.leaves r.leaves ihl ihr p h2

lemma evalListFBT_support_size (l : List FBT) :
    ∀ p ∈ (rlistStar precL succL (l.map evalFBT)).support, p.size = (l.map FBT.leaves).sum := by
  induction l with
  | nil => intro p hp; simp [rlistStar] at hp
  | cons t ts ih =>
    cases ts with
    | nil => simpa [rlistStar] using evalFBT_support_size t
    | cons t' ts' =>
      intro p hp
      change p ∈ (precL (evalFBT t) (rlistStar precL succL ((t' :: ts').map evalFBT)) +
        succL (evalFBT t) (rlistStar precL succL ((t' :: ts').map evalFBT))).support at hp
      have hbin : ∀ (op : Dend0 →ₗ[ℝ] Dend0 →ₗ[ℝ] Dend0),
          (∀ a b c, c ∈ (op (Finsupp.single a 1) (Finsupp.single b 1)).support → c.size = a.size + b.size) →
          ∀ u v : Dend0, ∀ na nb : ℕ, (∀ a ∈ u.support, a.size = na) → (∀ b ∈ v.support, b.size = nb) →
          ∀ c ∈ (op u v).support, c.size = na + nb := by
        intro op hop u v na nb hu hv c hc
        by_contra hne
        have h0 : op u v c = 0 := by
          rw [← Finsupp.sum_single u, ← Finsupp.sum_single v, Finsupp.sum, Finsupp.sum,
            map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [map_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [show Finsupp.single a (u a) = u a • Finsupp.single a 1 by simp [Finsupp.smul_single],
            show Finsupp.single b (v b) = v b • Finsupp.single b 1 by simp [Finsupp.smul_single],
            map_smul, Finsupp.smul_apply, map_smul, LinearMap.smul_apply, Finsupp.smul_apply]
          have hzero : op (Finsupp.single a 1) (Finsupp.single b 1) c = 0 := by
            by_contra hne'
            have := hop a b c (Finsupp.mem_support_iff.mpr hne')
            rw [hu a ha, hv b hb] at this; exact hne this
          rw [hzero]; simp
        exact Finsupp.mem_support_iff.mp hc h0
      rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
      · simpa using hbin precL (fun a b c hc => by rw [precL_single] at hc; exact precT_support_size hc)
          _ _ t.leaves ((t' :: ts').map FBT.leaves).sum (evalFBT_support_size t) ih p h1
      · simpa using hbin succL (fun a b c hc => by rw [succL_single] at hc; exact succT_support_size hc)
          _ _ t.leaves ((t' :: ts').map FBT.leaves).sum (evalFBT_support_size t) ih p h2

/-- Key lemma: every non-leaf `PBT` lies in the span of `rlistStar precL succL (l.map evalFBT)`! -/
lemma single_pbt_mem_asMag {t : PBT} (ht : t ≠ .leaf) :
    Finsupp.single t 1 ∈
      Submodule.span ℝ {z : Dend0 | ∃ l : List FBT, 1 ≤ l.length ∧ z = rlistStar precL succL (l.map evalFBT)} := by
  let M : Submodule ℝ Dend0 := Submodule.span ℝ (Set.range evalFBT)
  have hM : ∀ u ∈ M, ∀ v ∈ M, dSq precL succL u v ∈ M := by
    intro u hu v hv
    refine Submodule.span_induction (p := fun u _ => dSq precL succL u v ∈ M) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨t₁, rfl⟩
      refine Submodule.span_induction (p := fun v _ => dSq precL succL (evalFBT t₁) v ∈ M) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨t₂, rfl⟩
        exact Submodule.subset_span ⟨FBT.mul t₁ t₂, rfl⟩
      · simp [dSq]
      · intro a b _ _ ha hb; simp only [dSq, map_add]; rw [show precL (evalFBT t₁) a + precL (evalFBT t₁) b -
          (succL (evalFBT t₁) a + succL (evalFBT t₁) b) = (precL (evalFBT t₁) a - succL (evalFBT t₁) a) +
          (precL (evalFBT t₁) b - succL (evalFBT t₁) b) by abel]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; simp only [dSq, map_smul, ← smul_sub]; exact Submodule.smul_mem _ c ha
    · simp [dSq]
    · intro a b _ _ ha hb; simp only [dSq, map_add, LinearMap.add_apply]; rw [show precL a v + precL b v -
        (succL a v + succL b v) = (precL a v - succL a v) + (precL b v - succL b v) by abel]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; simp only [dSq, map_smul, LinearMap.smul_apply, ← smul_sub]; exact Submodule.smul_mem _ c ha
  let Sall : Submodule ℝ Dend0 := ⨆ n : ℕ, S_le precL succL M n
  have hSall_eq : Sall ≤ Submodule.span ℝ {z : Dend0 | ∃ l : List FBT, 1 ≤ l.length ∧ z = rlistStar precL succL (l.map evalFBT)} := by
    refine iSup_le fun n => Submodule.span_le.mpr ?_
    rintro _ ⟨l, h1, h2, hlm, rfl⟩
    clear h1 h2
    -- Each element of `l` is in `M = span (range evalFBT)`, so `rlistStar precL succL l` is in the span of `rlistStar (l'.map evalFBT)`!
    induction l with
    | nil => simp [rlistStar]
    | cons a as ih =>
      cases as with
      | nil =>
        have ha : a ∈ M := hlm a (by simp)
        refine Submodule.span_induction (p := fun u _ => u ∈ _) ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨t, rfl⟩; exact Submodule.subset_span ⟨[t], by simp, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; exact Submodule.smul_mem _ c hx
      | cons b bs =>
        have ha : a ∈ M := hlm a (by simp)
        have htail := ih (fun x hx => hlm x (by simp [hx]))
        change dStar precL succL a (rlistStar precL succL (b :: bs)) ∈ _
        refine Submodule.span_induction (p := fun u _ => dStar precL succL u (rlistStar precL succL (b :: bs)) ∈ _) ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨t₁, rfl⟩
          refine Submodule.span_induction (p := fun v _ => dStar precL succL (evalFBT t₁) v ∈ _) ?_ ?_ ?_ ?_ htail
          · rintro _ ⟨l₂, hl₂, rfl⟩
            cases l₂ with
            | nil => simp at hl₂
            | cons t₂ ts₂ =>
              exact Submodule.subset_span ⟨t₁ :: t₂ :: ts₂, by simp, rfl⟩
          · simp [dStar]
          · intro x y _ _ hx hy
            simp only [dStar, map_add]; rw [show precL (evalFBT t₁) x + precL (evalFBT t₁) y +
              (succL (evalFBT t₁) x + succL (evalFBT t₁) y) = dStar precL succL (evalFBT t₁) x + dStar precL succL (evalFBT t₁) y by
              simp [dStar]; abel]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx
            simp only [dStar, map_smul, ← smul_add]; exact Submodule.smul_mem _ c hx
        · simp [dStar]
        · intro x y _ _ hx hy
          simp only [dStar, map_add, LinearMap.add_apply]; rw [show precL x _ + precL y _ + (succL x _ + succL y _) =
            dStar precL succL x _ + dStar precL succL y _ by simp [dStar]; abel]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          simp only [dStar, map_smul, LinearMap.smul_apply, ← smul_add]; exact Submodule.smul_mem _ c hx
  apply hSall_eq
  -- Show Sall is closed under precL and succL!
  have hcl : ∀ u ∈ Sall, ∀ v ∈ Sall, precL u v ∈ Sall ∧ succL u v ∈ Sall := by
    have hstep := dend_surj_step precL succL dend0_law1 dend0_law2 dend0_law3 M hM
    have hle : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ u ∈ S_le precL succL M a, ∀ v ∈ S_le precL succL M b,
        precL u v ∈ S_le precL succL M (a + b) ∧ succL u v ∈ S_le precL succL M (a + b) := by
      intro a b ha hb u hu v hv
      refine Submodule.span_induction (p := fun u _ => precL u v ∈ S_le precL succL M (a + b) ∧ succL u v ∈ S_le precL succL M (a + b)) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨l₁, hl₁, hl₁a, hm₁, rfl⟩
        refine Submodule.span_induction (p := fun v _ => precL (rlistStar precL succL l₁) v ∈ S_le precL succL M (a + b) ∧ succL (rlistStar precL succL l₁) v ∈ S_le precL succL M (a + b)) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨l₂, hl₂, hl₂b, hm₂, rfl⟩
          have hs := hstep (l₁.length + l₂.length) (by omega)
          have hW : rlistStar precL succL (l₁ ++ l₂) ∈ S_le precL succL M (a + b) :=
            mem_S_le_of_mem precL succL M (by simp; omega) (by simp; omega)
              (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hm₁ x h; exact hm₂ x h)
          have hL := S_le_mono precL succL M (by omega : l₁.length + l₂.length - 1 ≤ a + b) (hs.1 l₁ l₂ hl₁ hl₂ rfl hm₁ hm₂)
          have hR := S_le_mono precL succL M (by omega : l₁.length + l₂.length - 1 ≤ a + b) (hs.2 l₁ l₂ hl₁ hl₂ rfl hm₁ hm₂)
          exact ⟨by simpa using Submodule.add_mem _ hL (Submodule.smul_mem _ ((l₁.length : ℝ) / ((l₁.length + l₂.length : ℕ) : ℝ)) hW),
                 by simpa using Submodule.add_mem _ hR (Submodule.smul_mem _ ((l₂.length : ℝ) / ((l₁.length + l₂.length : ℕ) : ℝ)) hW)⟩
        · simp
        · intro v₁ v₂ _ _ ⟨h1L, h1R⟩ ⟨h2L, h2R⟩
          exact ⟨by rw [map_add]; exact Submodule.add_mem _ h1L h2L, by rw [map_add]; exact Submodule.add_mem _ h1R h2R⟩
        · intro c v₁ _ ⟨h1L, h1R⟩
          exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ c h1L, by rw [map_smul]; exact Submodule.smul_mem _ c h1R⟩
      · simp
      · intro u₁ u₂ _ _ ⟨h1L, h1R⟩ ⟨h2L, h2R⟩
        exact ⟨by simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1L h2L,
               by simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1R h2R⟩
      · intro c u₁ _ ⟨h1L, h1R⟩
        exact ⟨by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h1L,
               by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h1R⟩
    have hdir : Directed (· ≤ ·) (S_le precL succL M) := fun i j =>
      ⟨max i j, S_le_mono precL succL M (le_max_left i j), S_le_mono precL succL M (le_max_right i j)⟩
    intro u hu v hv
    obtain ⟨a, ha⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hu
    obtain ⟨b, hb⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hv
    have ha' : u ∈ S_le precL succL M (max a 1) := S_le_mono precL succL M (le_max_left a 1) ha
    have hb' : v ∈ S_le precL succL M (max b 1) := S_le_mono precL succL M (le_max_left b 1) hb
    have hres := hle (max a 1) (max b 1) (le_max_right a 1) (le_max_right b 1) u ha' v hb'
    exact ⟨Submodule.mem_iSup_of_mem _ hres.1, Submodule.mem_iSup_of_mem _ hres.2⟩
  -- Now prove every non-leaf `t` is in `Sall` by induction on `t` using `node l r = (l ≻ x) ≺ r`!
  induction t with
  | leaf => exact absurd rfl ht
  | node l r ihl ihr =>
    have hx : Finsupp.single PBT.x 1 ∈ Sall :=
      Submodule.mem_iSup_of_mem 1 (S_le_one precL succL M (Submodule.subset_span ⟨FBT.leaf, rfl⟩))
    have h1 : Finsupp.single (PBT.node l .leaf) 1 ∈ Sall := by
      cases l with
      | leaf => exact hx
      | node ll lr =>
        have hl := ihl (by simp)
        have heq : succL (Finsupp.single (PBT.node ll lr) 1) (Finsupp.single PBT.x 1) =
            Finsupp.single (PBT.node (PBT.node ll lr) .leaf) 1 := by
          rw [succL_single, PBT.x, succT_node, starT_leaf_right]; simp [nodeLeft, mapDomainL_single]
        rw [← heq]
        exact (hcl _ hl _ hx).2
    cases r with
    | leaf => exact h1
    | node rl rr =>
      have hr := ihr (by simp)
      have heq : precL (Finsupp.single (PBT.node l .leaf) 1) (Finsupp.single (PBT.node rl rr) 1) =
          Finsupp.single (PBT.node l (PBT.node rl rr)) 1 := by
        rw [precL_single, precT_node, starT_leaf_left]; simp [nodeRight, mapDomainL_single]
      rw [← heq]
      exact (hcl _ h1 _ hr).1

/-- **Main Dendriform Injectivity Theorem**: `evalFBT` is linearly independent on `{t : FBT // t.leaves = n}`! -/
theorem evalFBT_linearIndependent (n : ℕ) (hn : 1 ≤ n) :
    LinearIndependent ℝ (fun t : {t : FBT // t.leaves = n} => evalFBT t.1) := by
  -- Define the linear map `Φ_n : ({l : List FBT // sum = n} → ℝ) →ₗ[ℝ] ({t : PBT // t.size = n} → ℝ)`!
  let Φ : ({l : List FBT // (l.map FBT.leaves).sum = n} → ℝ) →ₗ[ℝ] ({t : PBT // t.size = n} → ℝ) :=
    { toFun := fun c p => ∑ l : {l : List FBT // (l.map FBT.leaves).sum = n},
        c l * (rlistStar precL succL (l.1.map evalFBT)) p.1
      map_add' := fun c₁ c₂ => by ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by ext p; simp [mul_assoc, Finset.mul_sum] }
  have hsurj : Function.Surjective Φ := by
    -- Suffices to hit every standard basis vector `Pi.single p₀ 1`!
    have hmem : ∀ p₀ : {t : PBT // t.size = n}, Pi.single p₀ (1 : ℝ) ∈ LinearMap.range Φ := by
      intro p₀
      have hp0_ne : p₀.1 ≠ .leaf := by intro h; have h2 := p₀.2; rw [h] at h2; simp [PBT.size] at h2; omega
      have hspan := single_pbt_mem_asMag hp0_ne
      -- Project onto size-`n` trees!
      have hproj : ∀ z : Dend0,
          z ∈ Submodule.span ℝ {w : Dend0 | ∃ l : List FBT, 1 ≤ l.length ∧ w = rlistStar precL succL (l.map evalFBT)} →
          (fun p : {t : PBT // t.size = n} => z p.1) ∈ LinearMap.range Φ := by
        intro z hz
        refine Submodule.span_induction (p := fun z _ => (fun p : {t : PBT // t.size = n} => z p.1) ∈ LinearMap.range Φ) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨l, hl1, rfl⟩
          by_cases hsum : (l.map FBT.leaves).sum = n
          · refine ⟨Pi.single ⟨l, hsum⟩ 1, ?_⟩
            ext p
            simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single ⟨l, hsum⟩]
            · simp
            · intro l' _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · refine ⟨0, ?_⟩
            ext p
            simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
            symm
            by_contra hne
            have := evalListFBT_support_size l p.1 (Finsupp.mem_support_iff.mpr hne)
            exact hsum (this.symm.trans p.2)
        · exact ⟨0, by ext p; simp [Φ]⟩
        · intro x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩
          exact ⟨cx + cy, by rw [map_add, hx, hy]; rfl⟩
        · intro r x _ ⟨cx, hx⟩
          exact ⟨r • cx, by rw [map_smul, hx]; rfl⟩
      have hres := hproj (Finsupp.single p₀.1 1) hspan
      have heq : (fun p : {t : PBT // t.size = n} => (Finsupp.single p₀.1 (1 : ℝ)) p.1) = Pi.single p₀ 1 := by
        ext p
        by_cases h : p = p₀
        · subst h; simp
        · have hne : p.1 ≠ p₀.1 := fun h1 => h (Subtype.ext h1)
          rw [Pi.single_eq_of_ne h, Finsupp.single_eq_of_ne hne]
      rwa [heq] at hres
    intro f
    have hf : f = ∑ p₀ : {t : PBT // t.size = n}, f p₀ • Pi.single p₀ (1 : ℝ) := by
      ext p; simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    exact Submodule.sum_mem _ fun p₀ _ => Submodule.smul_mem _ _ (hmem p₀)
  have hfin : Module.finrank ℝ ({l : List FBT // (l.map FBT.leaves).sum = n} → ℝ) =
      Module.finrank ℝ ({t : PBT // t.size = n} → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_congr (asMagEquivPBT n)]
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  rw [linearIndependent_iff]
  intro g hg
  let c : {l : List FBT // (l.map FBT.leaves).sum = n} → ℝ := fun l =>
    match h : l.1 with
    | [t] => g ⟨t, by have := l.2; simp [h] at this; exact this⟩
    | _ => 0
  have hΦc : Φ c = 0 := by
    ext p
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hsum_eq : (∑ l : {l : List FBT // (l.map FBT.leaves).sum = n},
        c l * (rlistStar precL succL (l.1.map evalFBT)) p.1) =
        g.sum (fun t r => r * (evalFBT t.1) p.1) := by
      rw [← Finset.sum_subset (Finset.subset_univ (g.support.image (fun t : {t : FBT // t.leaves = n} =>
          (⟨[t.1], by simp [t.2]⟩ : {l : List FBT // (l.map FBT.leaves).sum = n}))))]
      · rw [Finset.sum_image]
        · simp only [Finsupp.sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp [c, rlistStar]
        · intro t₁ _ t₂ _ heq
          have := congrArg (fun x => x.1) heq
          simp at this
          exact Subtype.ext this
      · intro l _ hl_not
        cases h1 : l.1 with
        | nil => simp [c, h1]
        | cons t ts =>
          cases ts with
          | nil =>
            have ht : t.leaves = n := by have := l.2; simp [h1] at this; exact this
            have hnotmem : (⟨t, ht⟩ : {t : FBT // t.leaves = n}) ∉ g.support := by
              intro hmem
              apply hl_not
              rw [Finset.mem_image]
              exact ⟨⟨t, ht⟩, hmem, Subtype.ext (by simp [h1])⟩
            have hg0 : g ⟨t, ht⟩ = 0 := Finsupp.notMem_support_iff.mp hnotmem
            have hc0 : c l = 0 := by
              dsimp only [c]
              split
              · next t' ht' => rw [h1] at ht'; cases ht'; exact hg0
              · rfl
            rw [hc0, zero_mul]
          | cons _ _ => simp [c, h1]
    rw [hsum_eq]
    have hgp := congrArg (fun f : Dend0 => f p.1) hg
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply] using hgp
  have hc0 : c = 0 := hinj (hΦc.trans (map_zero Φ).symm)
  ext t
  have := congrFun hc0 ⟨[t.1], by simp [t.2]⟩
  simpa [c] using this

/-! Section 3: Symmetric `bPlus`, `DendN`, `ComMagma`, and `ComMag[N] ↪ Unrooted[N]` -/

section PreLieBPlus

variable {P : Type*} [AddCommGroup P] [Module ℝ P]
variable (lhd : P →ₗ[ℝ] P →ₗ[ℝ] P)

def graftList (y : P) : List P → List (List P)
  | [] => []
  | a :: as => (lhd a y :: as) :: (graftList y as).map (a :: ·)

lemma graftList_length {y : P} {ys zs : List P} (hz : zs ∈ graftList lhd y ys) :
    zs.length = ys.length := by
  induction ys generalizing zs with
  | nil => simp [graftList] at hz
  | cons a as ih =>
    simp only [graftList, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨ws, hws, rfl⟩
    · simp
    · simp [ih hws]

def bPlusAux (x : P) : ℕ → List P → P
  | 0, _ => x
  | _ + 1, [] => x
  | n + 1, y :: ys => lhd (bPlusAux x n ys) y - ((graftList lhd y ys).map (bPlusAux x n)).sum

def bPlus (x : P) (ys : List P) : P := bPlusAux lhd x ys.length ys

lemma bPlus_nil (x : P) : bPlus lhd x [] = x := rfl

lemma bPlus_cons (x y : P) (ys : List P) :
    bPlus lhd x (y :: ys) = lhd (bPlus lhd x ys) y - ((graftList lhd y ys).map (bPlus lhd x)).sum := by
  simp only [bPlus, List.length_cons, bPlusAux]
  congr 1; congr 1
  apply List.map_congr_left
  intro zs hzs
  rw [bPlus, graftList_length lhd hzs]

lemma bPlus_graft_eq (x y : P) (ys : List P) :
    lhd (bPlus lhd x ys) y = bPlus lhd x (y :: ys) + ((graftList lhd y ys).map (bPlus lhd x)).sum := by
  rw [bPlus_cons]; abel

lemma graftList_add_right (y₁ y₂ : P) (ys : List P) (f : List P → P)
    (hf : ∀ pre a b post, pre.length + 1 + post.length = ys.length →
      f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post)) :
    ((graftList lhd (y₁ + y₂) ys).map f).sum =
      ((graftList lhd y₁ ys).map f).sum + ((graftList lhd y₂ ys).map f).sum := by
  induction ys generalizing f with
  | nil => simp [graftList]
  | cons a as ih =>
    simp only [graftList, List.map_cons, List.sum_cons, List.map_map, map_add]
    have hhead : f ((lhd a y₁ + lhd a y₂) :: as) = f (lhd a y₁ :: as) + f (lhd a y₂ :: as) :=
      hf [] (lhd a y₁) (lhd a y₂) as (by simp; omega)
    rw [hhead]
    have htail := ih (fun l => f (a :: l)) (fun pre b c post hlen =>
      hf (a :: pre) b c post (by simp; omega))
    simp only [Function.comp_def] at htail ⊢
    rw [htail]; abel

lemma graftList_add_slot (y : P) (pre post : List P) (a b : P) (f : List P → P)
    (hf : ∀ p u v q, p.length + 1 + q.length = pre.length + 1 + post.length →
      f (p ++ (u + v) :: q) = f (p ++ u :: q) + f (p ++ v :: q)) :
    ((graftList lhd y (pre ++ (a + b) :: post)).map f).sum =
      ((graftList lhd y (pre ++ a :: post)).map f).sum +
      ((graftList lhd y (pre ++ b :: post)).map f).sum := by
  induction pre generalizing f with
  | nil =>
    simp only [List.nil_append, graftList, List.map_cons, List.sum_cons, List.map_map,
      map_add, LinearMap.add_apply]
    have h1 : f ((lhd a y + lhd b y) :: post) = f (lhd a y :: post) + f (lhd b y :: post) :=
      hf [] (lhd a y) (lhd b y) post (by simp)
    rw [h1]
    have h2 : ((graftList lhd y post).map (f ∘ fun l => (a + b) :: l)).sum =
        ((graftList lhd y post).map (f ∘ fun l => a :: l)).sum +
        ((graftList lhd y post).map (f ∘ fun l => b :: l)).sum := by
      have hgen : ∀ ls : List (List P), (∀ l ∈ ls, l.length = post.length) →
          (ls.map (f ∘ fun l => (a + b) :: l)).sum =
          (ls.map (f ∘ fun l => a :: l)).sum + (ls.map (f ∘ fun l => b :: l)).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons l ls ihls =>
          simp only [List.map_cons, List.sum_cons, Function.comp_def] at ihls ⊢
          have hf0 := hf [] a b l (by simp [hls l (by simp)])
          simp only [List.nil_append] at hf0
          rw [hf0, ihls (fun l' hl' => hls l' (by simp [hl']))]
          abel
      exact hgen (graftList lhd y post) (fun l hl => graftList_length lhd hl)
    rw [h2]; abel
  | cons c cs ih =>
    simp only [List.cons_append, graftList, List.map_cons, List.sum_cons, List.map_map]
    have h1 : f (lhd c y :: (cs ++ (a + b) :: post)) =
        f (lhd c y :: (cs ++ a :: post)) + f (lhd c y :: (cs ++ b :: post)) :=
      hf (lhd c y :: cs) a b post (by simp)
    rw [h1]
    have htail := ih (fun l => f (c :: l)) (fun p u v q hlen =>
      hf (c :: p) u v q (by simp; omega))
    simp only [Function.comp_def] at htail ⊢
    rw [htail]; abel

lemma bPlus_add_slot (x : P) :
    ∀ n : ℕ, ∀ pre post : List P, pre.length + 1 + post.length = n → ∀ a b : P,
      bPlus lhd x (pre ++ (a + b) :: post) =
        bPlus lhd x (pre ++ a :: post) + bPlus lhd x (pre ++ b :: post) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pre post hlen a b
    cases pre with
    | nil =>
      simp only [List.nil_append, bPlus_cons, map_add]
      have hgl := graftList_add_right lhd a b post (bPlus lhd x) (fun p u v q hpq =>
        ih post.length (by simp at hlen; omega) p q hpq u v)
      rw [hgl]; abel
    | cons y ys =>
      simp only [List.cons_append, bPlus_cons]
      have h1 : bPlus lhd x (ys ++ (a + b) :: post) =
          bPlus lhd x (ys ++ a :: post) + bPlus lhd x (ys ++ b :: post) :=
        ih (ys.length + 1 + post.length) (by simp at hlen; omega) ys post rfl a b
      rw [h1, map_add, LinearMap.add_apply]
      have hgl := graftList_add_slot lhd y ys post a b (bPlus lhd x) (fun p u v q hpq =>
        ih (ys.length + 1 + post.length) (by simp at hlen; omega) p q hpq u v)
      rw [hgl]; abel

lemma bPlus_zero_slot (x : P) (pre post : List P) :
    bPlus lhd x (pre ++ (0 : P) :: post) = 0 := by
  have h := bPlus_add_slot lhd x (pre.length + 1 + post.length) pre post rfl 0 0
  rw [add_zero] at h
  have := congrArg (· - bPlus lhd x (pre ++ 0 :: post)) h
  simpa using this.symm

lemma bPlus_sum_slot {ι : Type*} (x : P) (pre post : List P) (s : Finset ι) (f : ι → P) :
    bPlus lhd x (pre ++ (∑ i ∈ s, f i) :: post) = ∑ i ∈ s, bPlus lhd x (pre ++ f i :: post) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bPlus_zero_slot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bPlus_add_slot lhd x _ pre post rfl, ih]

lemma bPlus_sub_slot (x : P) (pre post : List P) (a b : P) :
    bPlus lhd x (pre ++ (a - b) :: post) =
      bPlus lhd x (pre ++ a :: post) - bPlus lhd x (pre ++ b :: post) := by
  have h := bPlus_add_slot lhd x (pre.length + 1 + post.length) pre post rfl (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma graftList_double_comm
    (hpre : ∀ x y z : P, lhd (lhd x y) z - lhd x (lhd y z) = lhd (lhd x z) y - lhd x (lhd z y))
    (x y z : P) (l : List P) :
    ∀ pre : List P,
      (((graftList lhd z l).flatMap (graftList lhd y)).map (fun ws => bPlus lhd x (pre ++ ws))).sum
      - ((graftList lhd (lhd z y) l).map (fun ws => bPlus lhd x (pre ++ ws))).sum =
      (((graftList lhd y l).flatMap (graftList lhd z)).map (fun ws => bPlus lhd x (pre ++ ws))).sum
      - ((graftList lhd (lhd y z) l).map (fun ws => bPlus lhd x (pre ++ ws))).sum := by
  induction l with
  | nil => intro pre; simp [graftList]
  | cons a as ih =>
    intro pre
    have hmap_sum : ∀ (w : P) (ls : List (List P)) (g : List P → P),
        (((ls.map (a :: ·)).flatMap (graftList lhd w)).map g).sum =
        ((ls.map (fun ws => g (lhd a w :: ws))).sum) +
        ((ls.flatMap (graftList lhd w)).map (fun ws => g (a :: ws))).sum := by
      intro w ls g
      induction ls with
      | nil => simp
      | cons u ws ihw =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append,
          graftList, List.map_map, List.sum_cons, Function.comp_def] at ihw ⊢
        rw [ihw]; abel
    have h1 := hmap_sum y (graftList lhd z as) (fun ws => bPlus lhd x (pre ++ ws))
    have h2 := hmap_sum z (graftList lhd y as) (fun ws => bPlus lhd x (pre ++ ws))
    simp only [graftList, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [h1, h2]
    have hih := ih (pre ++ [a])
    simp only [List.append_assoc, List.singleton_append] at hih
    have hhead : bPlus lhd x (pre ++ lhd (lhd a z) y :: as) - bPlus lhd x (pre ++ lhd a (lhd z y) :: as) =
        bPlus lhd x (pre ++ lhd (lhd a y) z :: as) - bPlus lhd x (pre ++ lhd a (lhd y z) :: as) := by
      rw [← bPlus_sub_slot, ← bPlus_sub_slot, hpre a z y]
    have hcomb := congrArg₂ (· + ·) hhead hih
    rw [← sub_eq_zero] at hcomb ⊢
    convert hcomb using 1
    abel

lemma bPlus_swap
    (hpre : ∀ x y z : P, lhd (lhd x y) z - lhd x (lhd y z) = lhd (lhd x z) y - lhd x (lhd z y))
    (x y z : P) (ys : List P) :
    bPlus lhd x (y :: z :: ys) = bPlus lhd x (z :: y :: ys) := by
  have hexpand : ∀ u v : P,
      bPlus lhd x (u :: v :: ys) =
        (lhd (lhd (bPlus lhd x ys) v) u - lhd (bPlus lhd x ys) (lhd v u)) -
        ((graftList lhd v ys).map (fun ws => bPlus lhd x (u :: ws))).sum -
        ((graftList lhd u ys).map (fun ws => bPlus lhd x (v :: ws))).sum -
        ((((graftList lhd v ys).flatMap (graftList lhd u)).map (bPlus lhd x)).sum -
         ((graftList lhd (lhd v u) ys).map (bPlus lhd x)).sum) := by
    intro u v
    conv_lhs => rw [bPlus_cons, bPlus_cons]
    simp only [graftList, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      map_sub, LinearMap.sub_apply]
    have hsum_lhd : ∀ ls : List (List P),
        lhd ((ls.map (bPlus lhd x)).sum) u =
        (ls.map (fun ws => bPlus lhd x (u :: ws))).sum +
        ((ls.flatMap (graftList lhd u)).map (bPlus lhd x)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply,
          List.flatMap_cons, List.map_append, List.sum_append, ih, bPlus_graft_eq]
        abel
    rw [hsum_lhd (graftList lhd v ys), bPlus_cons lhd x (lhd v u) ys]
    abel
  rw [hexpand y z, hexpand z y]
  have h1 := hpre (bPlus lhd x ys) z y
  have h2 := graftList_double_comm lhd hpre x y z ys []
  simp only [List.nil_append] at h2
  have hcomb := congrArg₂ (· - ·) h1 h2
  rw [← sub_eq_zero] at hcomb ⊢
  convert hcomb using 1
  abel

lemma bPlus_perm
    (hpre : ∀ x y z : P, lhd (lhd x y) z - lhd x (lhd y z) = lhd (lhd x z) y - lhd x (lhd z y))
    (x : P) :
    ∀ n : ℕ, ∀ l₁ l₂ : List P, l₁.length = n → l₁.Perm l₂ →
      bPlus lhd x l₁ = bPlus lhd x l₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l₁ l₂ hlen hp
    induction hp with
    | nil => rfl
    | @cons y l₁ l₂ hp' _ =>
      simp only [bPlus_cons]
      have hlen' : l₁.length < n := by simp at hlen; omega
      rw [ih l₁.length hlen' l₁ l₂ rfl hp']
      congr 1
      have hgl : ∀ pre a b : List P, pre.length + a.length = l₁.length → a.Perm b →
          ((graftList lhd y a).map (fun ws => bPlus lhd x (pre ++ ws))).sum =
          ((graftList lhd y b).map (fun ws => bPlus lhd x (pre ++ ws))).sum := by
        intro pre a b halen hab
        induction hab generalizing pre with
        | nil => rfl
        | @cons u as bs h_ab ihas =>
          simp only [graftList, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
          have h1 : bPlus lhd x (pre ++ lhd u y :: as) = bPlus lhd x (pre ++ lhd u y :: bs) :=
            ih l₁.length hlen' _ _ (by simp at halen ⊢; omega)
              (List.Perm.append_left pre (List.Perm.cons _ h_ab))
          rw [h1]; congr 1
          have h2 := ihas (pre ++ [u]) (by simp at halen ⊢; omega)
          simpa [List.append_assoc] using h2
        | swap u v l =>
          simp only [graftList, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
          have h1 : bPlus lhd x (pre ++ lhd v y :: u :: l) = bPlus lhd x (pre ++ u :: lhd v y :: l) :=
            ih l₁.length hlen' _ _ (by simp at halen ⊢; omega)
              (List.Perm.append_left pre (List.Perm.swap u (lhd v y) l))
          have h2 : bPlus lhd x (pre ++ v :: lhd u y :: l) = bPlus lhd x (pre ++ lhd u y :: v :: l) :=
            ih l₁.length hlen' _ _ (by simp at halen ⊢; omega)
              (List.Perm.append_left pre (List.Perm.swap (lhd u y) v l))
          have h3 : ((graftList lhd y l).map (fun ws => bPlus lhd x (pre ++ v :: u :: ws))).sum =
              ((graftList lhd y l).map (fun ws => bPlus lhd x (pre ++ u :: v :: ws))).sum := by
            congr 1; apply List.map_congr_left; intro ws hws
            have hwslen := graftList_length lhd hws
            exact ih l₁.length hlen' _ _ (by simp at halen ⊢; omega)
              (List.Perm.append_left pre (List.Perm.swap u v ws))
          rw [h1, h2, h3]; abel
        | trans h₁ h₂ ih₁ ih₂ =>
          exact (ih₁ pre halen).trans (ih₂ pre (by rw [← h₁.length_eq, halen]))
      simpa using hgl [] l₁ l₂ (by simp) hp'
    | swap y z l => exact bPlus_swap lhd hpre x z y l
    | trans h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ hlen).trans (ih₂ (by rw [← h₁.length_eq, hlen]))

end PreLieBPlus

/-- Labelled Dendriform algebra `DendN N = span (PBT × List (Fin N))`. -/
abbrev DendN (N : ℕ) : Type := (PBT × List (Fin N)) →₀ ℝ

noncomputable def precN {N : ℕ} : DendN N →ₗ[ℝ] DendN N →ₗ[ℝ] DendN N :=
  Finsupp.linearCombination ℝ fun p₁ =>
    Finsupp.linearCombination ℝ fun p₂ =>
      Finsupp.mapDomain (fun t => (t, p₁.2 ++ p₂.2)) (precT p₁.1 p₂.1)

noncomputable def succN {N : ℕ} : DendN N →ₗ[ℝ] DendN N →ₗ[ℝ] DendN N :=
  Finsupp.linearCombination ℝ fun p₁ =>
    Finsupp.linearCombination ℝ fun p₂ =>
      Finsupp.mapDomain (fun t => (t, p₁.2 ++ p₂.2)) (succT p₁.1 p₂.1)

noncomputable def starN {N : ℕ} (a b : DendN N) : DendN N := precN a b + succN a b
noncomputable def sqN {N : ℕ} (a b : DendN N) : DendN N := precN a b - succN a b

noncomputable def lhdN {N : ℕ} : DendN N →ₗ[ℝ] DendN N →ₗ[ℝ] DendN N :=
  { toFun := fun a =>
      { toFun := fun b => precN a b - succN b a
        map_add' := fun b₁ b₂ => by simp only [map_add, LinearMap.add_apply]; abel
        map_smul' := fun r b => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
    map_add' := fun a₁ a₂ => by apply LinearMap.ext; intro b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
    map_smul' := fun r a => by apply LinearMap.ext; intro b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub] }

lemma precN_mapDomain {N : ℕ} (u v : Dend0) (l₁ l₂ : List (Fin N)) :
    precN (Finsupp.mapDomain (·, l₁) u) (Finsupp.mapDomain (·, l₂) v) =
    Finsupp.mapDomain (·, l₁ ++ l₂) (precL u v) := by
  refine Finsupp.induction_linear u (by simp) (fun a b ha hb => by rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, Finsupp.mapDomain_add, ha, hb]) ?_
  intro t₁ r₁
  refine Finsupp.induction_linear v (by simp) (fun a b ha hb => by rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, ha, hb]) ?_
  intro t₂ r₂
  simp only [Finsupp.mapDomain_single, show Finsupp.single (t₁, l₁) r₁ = r₁ • Finsupp.single (t₁, l₁) 1 by simp [Finsupp.smul_single],
    show Finsupp.single (t₂, l₂) r₂ = r₂ • Finsupp.single (t₂, l₂) 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₁ r₁ = r₁ • Finsupp.single t₁ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₂ r₂ = r₂ • Finsupp.single t₂ 1 by simp [Finsupp.smul_single],
    map_smul, LinearMap.smul_apply, precN, precL, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapDomain_smul]

lemma succN_mapDomain {N : ℕ} (u v : Dend0) (l₁ l₂ : List (Fin N)) :
    succN (Finsupp.mapDomain (·, l₁) u) (Finsupp.mapDomain (·, l₂) v) =
    Finsupp.mapDomain (·, l₁ ++ l₂) (succL u v) := by
  refine Finsupp.induction_linear u (by simp) (fun a b ha hb => by rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, Finsupp.mapDomain_add, ha, hb]) ?_
  intro t₁ r₁
  refine Finsupp.induction_linear v (by simp) (fun a b ha hb => by rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, ha, hb]) ?_
  intro t₂ r₂
  simp only [Finsupp.mapDomain_single, show Finsupp.single (t₁, l₁) r₁ = r₁ • Finsupp.single (t₁, l₁) 1 by simp [Finsupp.smul_single],
    show Finsupp.single (t₂, l₂) r₂ = r₂ • Finsupp.single (t₂, l₂) 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₁ r₁ = r₁ • Finsupp.single t₁ 1 by simp [Finsupp.smul_single],
    show Finsupp.single t₂ r₂ = r₂ • Finsupp.single t₂ 1 by simp [Finsupp.smul_single],
    map_smul, LinearMap.smul_apply, succN, succL, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapDomain_smul]

lemma sqN_mapDomain {N : ℕ} (u v : Dend0) (l₁ l₂ : List (Fin N)) :
    sqN (Finsupp.mapDomain (·, l₁) u) (Finsupp.mapDomain (·, l₂) v) =
    Finsupp.mapDomain (·, l₁ ++ l₂) (sqL u v) := by
  simp only [sqN, sqL, precN_mapDomain, succN_mapDomain, Finsupp.mapDomain_sub]

lemma dendN_law1 {N : ℕ} (a b c : DendN N) : precN (precN a b) c = precN a (starN b c) := by
  refine Finsupp.induction_linear a (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro ⟨t₁, l₁⟩ r₁
  refine Finsupp.induction_linear b (by simp [starN]) (fun x y hx hy => by
    simp only [starN, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]; abel) ?_
  intro ⟨t₂, l₂⟩ r₂
  refine Finsupp.induction_linear c (by simp [starN]) (fun x y hx hy => by
    simp only [starN, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]; abel) ?_
  intro ⟨t₃, l₃⟩ r₃
  have h1 : Finsupp.single (t₁, l₁) r₁ = Finsupp.mapDomain (·, l₁) (Finsupp.single t₁ r₁) := by simp [Finsupp.mapDomain_single]
  have h2 : Finsupp.single (t₂, l₂) r₂ = Finsupp.mapDomain (·, l₂) (Finsupp.single t₂ r₂) := by simp [Finsupp.mapDomain_single]
  have h3 : Finsupp.single (t₃, l₃) r₃ = Finsupp.mapDomain (·, l₃) (Finsupp.single t₃ r₃) := by simp [Finsupp.mapDomain_single]
  rw [h1, h2, h3, precN_mapDomain, precN_mapDomain, starN, precN_mapDomain, succN_mapDomain,
    ← Finsupp.mapDomain_add, precN_mapDomain, List.append_assoc, dend0_law1]; rfl

lemma dendN_law2 {N : ℕ} (a b c : DendN N) : precN (succN a b) c = succN a (precN b c) := by
  refine Finsupp.induction_linear a (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro ⟨t₁, l₁⟩ r₁
  refine Finsupp.induction_linear b (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro ⟨t₂, l₂⟩ r₂
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [map_add, hx, hy]) ?_
  intro ⟨t₃, l₃⟩ r₃
  have h1 : Finsupp.single (t₁, l₁) r₁ = Finsupp.mapDomain (·, l₁) (Finsupp.single t₁ r₁) := by simp [Finsupp.mapDomain_single]
  have h2 : Finsupp.single (t₂, l₂) r₂ = Finsupp.mapDomain (·, l₂) (Finsupp.single t₂ r₂) := by simp [Finsupp.mapDomain_single]
  have h3 : Finsupp.single (t₃, l₃) r₃ = Finsupp.mapDomain (·, l₃) (Finsupp.single t₃ r₃) := by simp [Finsupp.mapDomain_single]
  rw [h1, h2, h3, succN_mapDomain, precN_mapDomain, precN_mapDomain, succN_mapDomain,
    List.append_assoc, dend0_law2]

lemma dendN_law3 {N : ℕ} (a b c : DendN N) : succN (starN a b) c = succN a (succN b c) := by
  refine Finsupp.induction_linear a (by simp [starN]) (fun x y hx hy => by
    simp only [starN, map_add, LinearMap.add_apply] at hx hy ⊢; rw [← hx, ← hy]; abel) ?_
  intro ⟨t₁, l₁⟩ r₁
  refine Finsupp.induction_linear b (by simp [starN]) (fun x y hx hy => by
    simp only [starN, map_add, LinearMap.add_apply] at hx hy ⊢; rw [← hx, ← hy]; abel) ?_
  intro ⟨t₂, l₂⟩ r₂
  refine Finsupp.induction_linear c (by simp [starN]) (fun x y hx hy => by
    simp only [starN, map_add] at hx hy ⊢; rw [← hx, ← hy]) ?_
  intro ⟨t₃, l₃⟩ r₃
  have h1 : Finsupp.single (t₁, l₁) r₁ = Finsupp.mapDomain (·, l₁) (Finsupp.single t₁ r₁) := by simp [Finsupp.mapDomain_single]
  have h2 : Finsupp.single (t₂, l₂) r₂ = Finsupp.mapDomain (·, l₂) (Finsupp.single t₂ r₂) := by simp [Finsupp.mapDomain_single]
  have h3 : Finsupp.single (t₃, l₃) r₃ = Finsupp.mapDomain (·, l₃) (Finsupp.single t₃ r₃) := by simp [Finsupp.mapDomain_single]
  rw [h1, h2, h3, starN, precN_mapDomain, succN_mapDomain, ← Finsupp.mapDomain_add,
    succN_mapDomain, succN_mapDomain, succN_mapDomain, List.append_assoc]
  exact congrArg (Finsupp.mapDomain (·, l₁ ++ (l₂ ++ l₃)))
    (dend0_law3 (Finsupp.single t₁ r₁) (Finsupp.single t₂ r₂) (Finsupp.single t₃ r₃))

/-- `lhdN` satisfies the Pre-Lie identity! -/
lemma lhdN_preLie {N : ℕ} (x y z : DendN N) :
    lhdN (lhdN x y) z - lhdN x (lhdN y z) = lhdN (lhdN x z) y - lhdN x (lhdN z y) := by
  have h1 := dendN_law1 x y z
  have h2 := dendN_law2 y x z
  have h3 := dendN_law3 z y x
  have h1' := dendN_law1 x z y
  have h2' := dendN_law2 z x y
  have h3' := dendN_law3 y z x
  simp only [lhdN, LinearMap.coe_mk, AddHom.coe_mk, map_sub, LinearMap.sub_apply]
  simp only [starN, map_add, LinearMap.add_apply] at h1 h3 h1' h3'
  rw [h1, h2, ← h3, h1', h2', ← h3']
  abel

lemma lhdN_symm_eq_sqN {N : ℕ} (x y : DendN N) :
    lhdN x y + lhdN y x = sqN x y + sqN y x := by
  simp only [lhdN, sqN, LinearMap.coe_mk, AddHom.coe_mk]; abel

/-! Section 4: `ComMagma`, unrooted trees, and `ComMag[N] ↪ Unrooted[N]` injectivity -/

inductive MagmaN (N : ℕ)
  | leaf (i : Fin N)
  | mul (u v : MagmaN N)
  deriving DecidableEq

inductive ComRel (N : ℕ) : MagmaN N → MagmaN N → Prop
  | comm (u v : MagmaN N) : ComRel N (.mul u v) (.mul v u)
  | congL {u₁ u₂ : MagmaN N} (v : MagmaN N) : ComRel N u₁ u₂ → ComRel N (.mul u₁ v) (.mul u₂ v)
  | congR (u : MagmaN N) {v₁ v₂ : MagmaN N} : ComRel N v₁ v₂ → ComRel N (.mul u v₁) (.mul u v₂)

abbrev ComMagma (N : ℕ) : Type := Quot (ComRel N)

namespace ComMagma

def leaf {N : ℕ} (i : Fin N) : ComMagma N := Quot.mk _ (.leaf i)

def mul {N : ℕ} : ComMagma N → ComMagma N → ComMagma N :=
  Quot.lift₂ (fun u v => Quot.mk _ (.mul u v))
    (fun u _ _ h => Quot.sound (.congR u h))
    (fun _ _ v h => Quot.sound (.congL v h))

lemma mul_comm {N : ℕ} (u v : ComMagma N) : mul u v = mul v u := by
  induction u using Quot.ind with
  | _ u => induction v using Quot.ind with
    | _ v => exact Quot.sound (.comm u v)

def leavesRaw {N : ℕ} : MagmaN N → Multiset (Fin N)
  | .leaf i => {i}
  | .mul u v => leavesRaw u + leavesRaw v

lemma leavesRaw_comRel {N : ℕ} {a b : MagmaN N} (h : ComRel N a b) :
    leavesRaw a = leavesRaw b := by
  induction h with
  | comm u v => simp [leavesRaw, add_comm]
  | congL v _ ih => simp [leavesRaw, ih]
  | congR u _ ih => simp [leavesRaw, ih]

def leaves {N : ℕ} : ComMagma N → Multiset (Fin N) :=
  Quot.lift leavesRaw (fun _ _ h => leavesRaw_comRel h)

lemma leaves_leaf {N : ℕ} (i : Fin N) : leaves (leaf i) = {i} := rfl
lemma leaves_mul {N : ℕ} (u v : ComMagma N) : leaves (mul u v) = leaves u + leaves v := by
  induction u using Quot.ind with
  | _ u => induction v using Quot.ind with
    | _ v => rfl

def mapRaw {M N : ℕ} (f : Fin M → Fin N) : MagmaN M → MagmaN N
  | .leaf i => .leaf (f i)
  | .mul u v => .mul (mapRaw f u) (mapRaw f v)

lemma mapRaw_comRel {M N : ℕ} (f : Fin M → Fin N) {a b : MagmaN M} (h : ComRel M a b) :
    ComRel N (mapRaw f a) (mapRaw f b) := by
  induction h with
  | comm u v => exact .comm _ _
  | congL v _ ih => exact .congL _ ih
  | congR u _ ih => exact .congR _ ih

def map {M N : ℕ} (f : Fin M → Fin N) : ComMagma M → ComMagma N :=
  Quot.lift (fun u => Quot.mk _ (mapRaw f u)) (fun _ _ h => Quot.sound (mapRaw_comRel f h))

lemma map_leaf {M N : ℕ} (f : Fin M → Fin N) (i : Fin M) : map f (leaf i) = leaf (f i) := rfl
lemma map_mul {M N : ℕ} (f : Fin M → Fin N) (u v : ComMagma M) :
    map f (mul u v) = mul (map f u) (map f v) := by
  induction u using Quot.ind with
  | _ u => induction v using Quot.ind with
    | _ v => rfl

def asPairRaw {N : ℕ} : MagmaN N → Sum (Fin N) (Sym2 (ComMagma N))
  | .leaf i => .inl i
  | .mul u v => .inr s(Quot.mk _ u, Quot.mk _ v)

lemma asPairRaw_comRel {N : ℕ} {a b : MagmaN N} (h : ComRel N a b) :
    asPairRaw a = asPairRaw b := by
  induction h with
  | comm u v => exact congrArg Sum.inr Sym2.eq_swap
  | congL v h' _ => simp [asPairRaw, Quot.sound h']
  | congR u h' _ => simp [asPairRaw, Quot.sound h']

def asPair {N : ℕ} : ComMagma N → Sum (Fin N) (Sym2 (ComMagma N)) :=
  Quot.lift asPairRaw (fun _ _ h => asPairRaw_comRel h)

lemma asPair_leaf {N : ℕ} (i : Fin N) : asPair (leaf i) = .inl i := rfl
lemma asPair_mul {N : ℕ} (u v : ComMagma N) : asPair (mul u v) = .inr s(u, v) := by
  induction u using Quot.ind with
  | _ u => induction v using Quot.ind with
    | _ v => rfl

lemma mul_eq_mul_iff {N : ℕ} {u₁ v₁ u₂ v₂ : ComMagma N} :
    mul u₁ v₁ = mul u₂ v₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro h
    have := congrArg asPair h
    simp only [asPair_mul, Sum.inr.injEq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at this
    exact this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mul_comm u₁ v₁

lemma mul_ne_leaf {N : ℕ} (u v : ComMagma N) (i : Fin N) : mul u v ≠ leaf i := by
  intro h; have := congrArg asPair h; simp [asPair_mul, asPair_leaf] at this

lemma leaf_injective {N : ℕ} : Function.Injective (leaf (N := N)) := by
  intro i j h; have := congrArg asPair h; simpa [asPair_leaf] using this

def caterpillar {N : ℕ} : List (ComMagma N) → ComMagma (N + 1)
  | [] => leaf (Fin.last N)
  | u :: rest => mul (caterpillar rest) (map Fin.castSucc u)

lemma leavesRaw_mapRaw {M N : ℕ} (f : Fin M → Fin N) (u : MagmaN M) :
    leavesRaw (mapRaw f u) = (leavesRaw u).map f := by
  induction u with
  | leaf i => rfl
  | mul a b iha ihb => simp [mapRaw, leavesRaw, iha, ihb]

lemma leaves_map {M N : ℕ} (f : Fin M → Fin N) (u : ComMagma M) :
    leaves (map f u) = (leaves u).map f := by
  induction u using Quot.ind with
  | _ u => exact leavesRaw_mapRaw f u

lemma last_notMem_leaves_map {N : ℕ} (u : ComMagma N) :
    Fin.last N ∉ leaves (map Fin.castSucc u) := by
  rw [leaves_map, Multiset.mem_map]
  rintro ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

lemma last_mem_leaves_caterpillar {N : ℕ} (l : List (ComMagma N)) :
    Fin.last N ∈ leaves (caterpillar l) := by
  induction l with
  | nil => simp [caterpillar, leaves_leaf]
  | cons u rest ih => simp [caterpillar, leaves_mul, ih]

lemma map_castSucc_injective {N : ℕ} : Function.Injective (map (Fin.castSucc : Fin N → Fin (N + 1))) := by
  intro u v h
  induction u using Quot.ind with
  | _ u =>
    induction v using Quot.ind with
    | _ v =>
      revert v h
      induction u with
      | leaf i =>
        intro v h
        cases v with
        | leaf j => exact congrArg leaf (Fin.castSucc_injective N (leaf_injective h))
        | mul a b => exact absurd h.symm (mul_ne_leaf (map Fin.castSucc (Quot.mk _ a)) (map Fin.castSucc (Quot.mk _ b)) (Fin.castSucc i))
      | mul a b iha ihb =>
        intro v h
        cases v with
        | leaf j => exact absurd h (mul_ne_leaf (map Fin.castSucc (Quot.mk _ a)) (map Fin.castSucc (Quot.mk _ b)) (Fin.castSucc j))
        | mul c d =>
          have h' : mul (map Fin.castSucc (Quot.mk _ a)) (map Fin.castSucc (Quot.mk _ b)) =
              mul (map Fin.castSucc (Quot.mk _ c)) (map Fin.castSucc (Quot.mk _ d)) := h
          rw [mul_eq_mul_iff] at h'
          rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · change mul (Quot.mk _ a) (Quot.mk _ b) = mul (Quot.mk _ c) (Quot.mk _ d)
            rw [iha c h1, ihb d h2]
          · change mul (Quot.mk _ a) (Quot.mk _ b) = mul (Quot.mk _ c) (Quot.mk _ d)
            rw [iha d h1, ihb c h2, mul_comm]

lemma caterpillar_injective {N : ℕ} : Function.Injective (caterpillar (N := N)) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons u rest => exact absurd h.symm (mul_ne_leaf _ _ _)
  | cons u₁ rest₁ ih =>
    cases l₂ with
    | nil => exact absurd h (mul_ne_leaf _ _ _)
    | cons u₂ rest₂ =>
      simp only [caterpillar] at h
      rw [mul_eq_mul_iff] at h
      rcases h with ⟨hrest, hu⟩ | ⟨h1, _⟩
      · rw [ih hrest, map_castSucc_injective hu]
      · exfalso
        have hmem := last_mem_leaves_caterpillar rest₁
        rw [h1] at hmem
        exact last_notMem_leaves_map u₂ hmem

end ComMagma

/-- Embedding `ComMagma N → DendN N` sending `leaf i ↦ (x, [i])` and `u * v ↦ lhdN u v + lhdN v u`. -/
noncomputable def embComMagRaw {N : ℕ} : MagmaN N → DendN N
  | .leaf i => Finsupp.single (PBT.x, [i]) 1
  | .mul u v => lhdN (embComMagRaw u) (embComMagRaw v) + lhdN (embComMagRaw v) (embComMagRaw u)

lemma embComMagRaw_comRel {N : ℕ} {a b : MagmaN N} (h : ComRel N a b) :
    embComMagRaw a = embComMagRaw b := by
  induction h with
  | comm u v => simp [embComMagRaw, add_comm]
  | congL v _ ih => simp [embComMagRaw, ih]
  | congR u _ ih => simp [embComMagRaw, ih]

noncomputable def embComMag {N : ℕ} : ComMagma N → DendN N :=
  Quot.lift embComMagRaw (fun _ _ h => embComMagRaw_comRel h)

/-- Planar shape and leaf-word of a `MagmaN N`. -/
def magmaShape {N : ℕ} : MagmaN N → FBT
  | .leaf _ => .leaf
  | .mul u v => .mul (magmaShape u) (magmaShape v)

def magmaWord {N : ℕ} : MagmaN N → List (Fin N)
  | .leaf i => [i]
  | .mul u v => magmaWord u ++ magmaWord v

/-- All planar embeddings `(T, w)` of `m : MagmaN N` (2^{k-1} pairs). -/
def planarList {N : ℕ} : MagmaN N → List (FBT × List (Fin N))
  | .leaf i => [(.leaf, [i])]
  | .mul u v =>
    (planarList u).flatMap (fun p₁ => (planarList v).map (fun p₂ => (.mul p₁.1 p₂.1, p₁.2 ++ p₂.2))) ++
    (planarList v).flatMap (fun p₂ => (planarList u).map (fun p₁ => (.mul p₂.1 p₁.1, p₂.2 ++ p₁.2)))

/-- Reconstruct a `MagmaN N` from its planar shape `T : FBT` and leaf-word `w : List (Fin N)`. -/
def buildMagma {N : ℕ} : FBT → List (Fin N) → Option (MagmaN N × List (Fin N))
  | .leaf, [] => none
  | .leaf, i :: rest => some (.leaf i, rest)
  | .mul l r, w =>
    match buildMagma l w with
    | none => none
    | some (ml, w₁) =>
      match buildMagma r w₁ with
      | none => none
      | some (mr, w₂) => some (.mul ml mr, w₂)

lemma buildMagma_planarList {N : ℕ} (m : MagmaN N) :
    ∀ p ∈ planarList m, ∀ rest : List (Fin N),
      ∃ m' : MagmaN N, buildMagma p.1 (p.2 ++ rest) = some (m', rest) ∧
        Quot.mk (ComRel N) m' = Quot.mk (ComRel N) m := by
  induction m with
  | leaf i =>
    intro p hp rest
    simp only [planarList, List.mem_singleton] at hp
    subst hp; exact ⟨.leaf i, rfl, rfl⟩
  | mul u v ihu ihv =>
    intro p hp rest
    simp only [planarList, List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩ | ⟨p₂, hp₂, p₁, hp₁, rfl⟩
    · obtain ⟨mu, hmu, hqu⟩ := ihu p₁ hp₁ (p₂.2 ++ rest)
      obtain ⟨mv, hmv, hqv⟩ := ihv p₂ hp₂ rest
      refine ⟨.mul mu mv, ?_, ?_⟩
      · simp only [buildMagma, List.append_assoc, hmu, hmv]
      · change ComMagma.mul (Quot.mk _ mu) (Quot.mk _ mv) = ComMagma.mul (Quot.mk _ u) (Quot.mk _ v)
        rw [hqu, hqv]
    · obtain ⟨mv, hmv, hqv⟩ := ihv p₂ hp₂ (p₁.2 ++ rest)
      obtain ⟨mu, hmu, hqu⟩ := ihu p₁ hp₁ rest
      refine ⟨.mul mv mu, ?_, ?_⟩
      · simp only [buildMagma, List.append_assoc, hmv, hmu]
      · change ComMagma.mul (Quot.mk _ mv) (Quot.mk _ mu) = ComMagma.mul (Quot.mk _ u) (Quot.mk _ v)
        rw [hqu, hqv, ComMagma.mul_comm]

lemma planarList_mem_self {N : ℕ} (m : MagmaN N) :
    (magmaShape m, magmaWord m) ∈ planarList m := by
  induction m with
  | leaf i => simp [magmaShape, magmaWord, planarList]
  | mul u v ihu ihv =>
    simp only [magmaShape, magmaWord, planarList, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨(magmaShape u, magmaWord u), ihu, (magmaShape v, magmaWord v), ihv, rfl⟩

lemma planarList_nodup {N : ℕ} (m : MagmaN N) (hnd : (ComMagma.leavesRaw m).Nodup) :
    (planarList m).Nodup := by
  have hleaves : ∀ m' : MagmaN N, ∀ p ∈ planarList m', (p.2 : Multiset (Fin N)) = ComMagma.leavesRaw m' := by
    intro m'
    induction m' with
    | leaf i => intro p hp; simp [planarList] at hp; subst hp; rfl
    | mul u v ihu ihv =>
      intro p hp
      simp only [planarList, List.mem_append, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩ | ⟨p₂, hp₂, p₁, hp₁, rfl⟩
      · simp [ComMagma.leavesRaw, ← ihu p₁ hp₁, ← ihv p₂ hp₂]
      · simp [ComMagma.leavesRaw, ← ihu p₁ hp₁, ← ihv p₂ hp₂, add_comm]
  have hlen : ∀ m' : MagmaN N, ∀ p ∈ planarList m', p.1.leaves = p.2.length := by
    intro m'
    induction m' with
    | leaf i => intro p hp; simp [planarList] at hp; subst hp; rfl
    | mul u v ihu ihv =>
      intro p hp
      simp only [planarList, List.mem_append, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩ | ⟨p₂, hp₂, p₁, hp₁, rfl⟩
      · simp [FBT.leaves, ihu p₁ hp₁, ihv p₂ hp₂]
      · simp [FBT.leaves, ihu p₁ hp₁, ihv p₂ hp₂]
  -- Prove Nodup by induction on m!
  induction m with
  | leaf i => simp [planarList]
  | mul u v ihu ihv =>
    simp only [ComMagma.leavesRaw, Multiset.nodup_add] at hnd
    rcases hnd with ⟨hndu, hndv, hdisj⟩
    have hdisj_elem : ∀ p₁ ∈ planarList u, ∀ p₂ ∈ planarList v, ∀ a, a ∈ p₁.2 → a ∉ p₂.2 := by
      intro p₁ hp₁ p₂ hp₂ a ha hb
      have h1 : a ∈ ComMagma.leavesRaw u := by
        rw [← hleaves u p₁ hp₁]; exact Multiset.mem_coe.mpr ha
      have h2 : a ∈ ComMagma.leavesRaw v := by
        rw [← hleaves v p₂ hp₂]; exact Multiset.mem_coe.mpr hb
      exact Multiset.disjoint_left.mp hdisj h1 h2
    have hnonempty : ∀ {x : MagmaN N}, ∀ p ∈ planarList x, p.2 ≠ [] := by
      intro x p hp
      have hpos := FBT.leaves_pos p.1
      have hl : p.1.leaves = p.2.length := hlen x p hp
      intro hnil; rw [hnil] at hl; simp at hl; omega
    -- Left half and right half are disjoint because the first letter of p₁.2 ++ p₂.2 is in u, while first letter of p₂.2 ++ p₁.2 is in v!
    simp only [planarList, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun p₁ hp₁ => (ihv hndv).map (fun a b h => by
        simp only [Prod.mk.injEq, FBT.mul.injEq, List.append_cancel_left_eq] at h
        exact Prod.ext h.1.2 h.2), ?_⟩
      refine (ihu hndu).imp_of_mem fun {p₁ p₁'} hp₁ hp₁' hne => ?_
      intro x hx hx'
      simp only [List.mem_map] at hx hx'
      obtain ⟨p₂, hp₂, rfl⟩ := hx
      obtain ⟨p₂', hp₂', heq⟩ := hx'
      simp only [Prod.mk.injEq, FBT.mul.injEq] at heq
      have hlen1 : p₁.2.length = p₁'.2.length := by
        have := congrArg FBT.leaves heq.1.1
        have h1 := hlen u p₁ hp₁
        have h2 := hlen u p₁' hp₁'
        omega
      have hlist := List.append_inj heq.2 hlen1.symm
      exact hne (Prod.ext heq.1.1.symm hlist.1.symm)
    · rw [List.nodup_flatMap]
      refine ⟨fun p₂ hp₂ => (ihu hndu).map (fun a b h => by
        simp only [Prod.mk.injEq, FBT.mul.injEq, List.append_cancel_left_eq] at h
        exact Prod.ext h.1.2 h.2), ?_⟩
      refine (ihv hndv).imp_of_mem fun {p₂ p₂'} hp₂ hp₂' hne => ?_
      intro x hx hx'
      simp only [List.mem_map] at hx hx'
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      obtain ⟨p₁', hp₁', heq⟩ := hx'
      simp only [Prod.mk.injEq, FBT.mul.injEq] at heq
      have hlen2 : p₂.2.length = p₂'.2.length := by
        have := congrArg FBT.leaves heq.1.1
        have h1 := hlen v p₂ hp₂
        have h2 := hlen v p₂' hp₂'
        omega
      have hlist := List.append_inj heq.2 hlen2.symm
      exact hne (Prod.ext heq.1.1.symm hlist.1.symm)
    · intro x hx₁ y hy₂ heq
      subst heq
      simp only [List.mem_flatMap, List.mem_map] at hx₁ hy₂
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hx₁
      obtain ⟨q₂, hq₂, q₁, hq₁, heq⟩ := hy₂
      simp only [Prod.mk.injEq] at heq
      cases h1 : p₁.2 with
      | nil => exact hnonempty p₁ hp₁ h1
      | cons a as =>
        cases h2 : q₂.2 with
        | nil => exact hnonempty q₂ hq₂ h2
        | cons b bs =>
          rw [h1, h2] at heq
          have hab : b = a := (List.cons.inj heq.2).1
          subst hab
          exact hdisj_elem p₁ hp₁ q₂ hq₂ b (by simp [h1]) (by simp [h2])

lemma embComMagRaw_eq_planarSum {N : ℕ} (m : MagmaN N) :
    embComMagRaw m = ((planarList m).map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum := by
  induction m with
  | leaf i => simp [embComMagRaw, planarList, evalFBT, Finsupp.mapDomain_single]
  | mul u v ihu ihv =>
    simp only [embComMagRaw, lhdN_symm_eq_sqN, ihu, ihv, planarList, List.map_append, List.sum_append]
    have hsq_sum : ∀ (ls₁ ls₂ : List (FBT × List (Fin N))),
        sqN (ls₁.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum
            (ls₂.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum =
        ((ls₁.flatMap fun p₁ => ls₂.map fun p₂ => (FBT.mul p₁.1 p₂.1, p₁.2 ++ p₂.2)).map
          fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum := by
      intro ls₁ ls₂
      induction ls₁ with
      | nil => simp [sqN]
      | cons p₁ ps₁ ih₁ =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
        have hadd : sqN (Finsupp.mapDomain (·, p₁.2) (evalFBT p₁.1) + (ps₁.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum)
            (ls₂.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum =
            sqN (Finsupp.mapDomain (·, p₁.2) (evalFBT p₁.1)) (ls₂.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum +
            sqN (ps₁.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum (ls₂.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum := by
          simp only [sqN, map_add, LinearMap.add_apply]; abel
        rw [hadd, ih₁]; congr 1
        clear ih₁ hadd
        induction ls₂ with
        | nil => simp [sqN]
        | cons p₂ ps₂ ih₂ =>
          simp only [List.map_cons, List.sum_cons]
          have hadd2 : sqN (Finsupp.mapDomain (·, p₁.2) (evalFBT p₁.1))
              (Finsupp.mapDomain (·, p₂.2) (evalFBT p₂.1) + (ps₂.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum) =
              sqN (Finsupp.mapDomain (·, p₁.2) (evalFBT p₁.1)) (Finsupp.mapDomain (·, p₂.2) (evalFBT p₂.1)) +
              sqN (Finsupp.mapDomain (·, p₁.2) (evalFBT p₁.1)) (ps₂.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum := by
            simp only [sqN, map_add]; abel
          rw [hadd2, ih₂, sqN_mapDomain]; rfl
    rw [hsq_sum, hsq_sum]

/-- **Bergeron-Loday Injectivity**: `embComMag` is linearly independent on multilinear elements of `ComMagma N`! -/
theorem embComMag_multilin_inj {N : ℕ} (hN : 1 ≤ N) (c : ComMagma N →₀ ℝ)
    (hc_ml : ∀ u ∈ c.support, ComMagma.leaves u = Finset.univ.val)
    (hzero : c.sum (fun u r => r • embComMag u) = 0) : c = 0 := by
  ext u₀
  by_contra hne0
  have hu₀ : u₀ ∈ c.support := Finsupp.mem_support_iff.mpr hne0
  set m₀ := u₀.out
  have hq₀ : Quot.mk (ComRel N) m₀ = u₀ := Quot.out_eq u₀
  set w₀ := magmaWord m₀
  set T₀ := magmaShape m₀
  have hT₀_leaves : T₀.leaves = N := by
    have hlen : ∀ m : MagmaN N, (magmaShape m).leaves = (ComMagma.leavesRaw m).card := by
      intro m; induction m with
      | leaf i => rfl
      | mul a b iha ihb => simp [magmaShape, FBT.leaves, ComMagma.leavesRaw, iha, ihb]
    rw [hlen m₀]
    have h1 : ComMagma.leavesRaw m₀ = ComMagma.leaves u₀ := by rw [← hq₀]; rfl
    rw [h1, hc_ml u₀ hu₀]; simp
  -- Project `hzero` onto pairs `(t, w₀)`!
  -- Define linear functional `projW0 : DendN N →ₗ[ℝ] Dend0` picking out the second coordinate `w₀`!
  let projW0 : DendN N →ₗ[ℝ] Dend0 :=
    Finsupp.linearCombination ℝ fun p : PBT × List (Fin N) =>
      if p.2 = w₀ then Finsupp.single p.1 1 else 0
  have hproj_md : ∀ (d : Dend0) (w : List (Fin N)),
      projW0 (Finsupp.mapDomain (·, w) d) = if w = w₀ then d else 0 := by
    intro d w
    refine Finsupp.induction_linear d (by simp) (fun a b ha hb => by
      simp only [Finsupp.mapDomain_add, map_add, ha, hb]; split_ifs <;> simp) ?_
    intro t r
    simp only [Finsupp.mapDomain_single, show Finsupp.single (t, w) r = r • Finsupp.single (t, w) 1 by simp [Finsupp.smul_single],
      map_smul, projW0, Finsupp.linearCombination_single, one_smul]
    split_ifs <;> simp [Finsupp.smul_single]
  have hp0 : projW0 (c.sum (fun u r => r • embComMag u)) = 0 := by rw [hzero, map_zero]
  -- Build a `Finsupp` on `{T : FBT // T.leaves = N}` whose `evalFBT` combination equals `hp0`!
  let g : {T : FBT // T.leaves = N} →₀ ℝ :=
    c.sum fun u r =>
      ((planarList u.out).filter (fun p => p.2 = w₀)).foldr
        (fun p acc =>
          if h : p.1.leaves = N then acc + Finsupp.single ⟨p.1, h⟩ r else acc) 0
  have hg_eval : Finsupp.linearCombination ℝ (fun T : {T : FBT // T.leaves = N} => evalFBT T.1) g = 0 := by
    -- Show LHS = projW0 (c.sum (fun u r => r • embComMag u))!
    have hfold : ∀ (ls : List (FBT × List (Fin N))) (r : ℝ),
        (∀ p ∈ ls, p.1.leaves = N) →
        Finsupp.linearCombination ℝ (fun T : {T : FBT // T.leaves = N} => evalFBT T.1)
          ((ls.filter (fun p => p.2 = w₀)).foldr
            (fun p acc => if h : p.1.leaves = N then acc + Finsupp.single ⟨p.1, h⟩ r else acc) 0) =
        r • projW0 ((ls.map fun p => Finsupp.mapDomain (·, p.2) (evalFBT p.1)).sum) := by
      intro ls r hls
      induction ls with
      | nil => simp
      | cons p ps ih =>
        have hp_l : p.1.leaves = N := hls p (by simp)
        have hps_l : ∀ q ∈ ps, q.1.leaves = N := fun q hq => hls q (by simp [hq])
        simp only [List.filter_cons, List.map_cons, List.sum_cons, map_add, smul_add, hproj_md]
        by_cases hw : p.2 = w₀
        · simp only [hw, decide_true, List.foldr_cons, hp_l, ↓reduceDIte, map_add,
            Finsupp.linearCombination_single, ih hps_l, ↓reduceIte]
          abel
        · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, ih hps_l, smul_zero, zero_add]
    rw [← hp0]
    simp only [g, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_out : Quot.mk (ComRel N) u.out = u := Quot.out_eq u
    have hls : ∀ p ∈ planarList u.out, p.1.leaves = N := by
      intro p hp
      have hlen : ∀ m : MagmaN N, ∀ q ∈ planarList m, q.1.leaves = (ComMagma.leavesRaw m).card := by
        intro m
        induction m with
        | leaf i => intro q hq; simp [planarList] at hq; subst hq; rfl
        | mul a b iha ihb =>
          intro q hq
          simp only [planarList, List.mem_append, List.mem_flatMap, List.mem_map] at hq
          rcases hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩ | ⟨q₂, hq₂, q₁, hq₁, rfl⟩
          · simp [FBT.leaves, ComMagma.leavesRaw, iha q₁ hq₁, ihb q₂ hq₂]
          · simp [FBT.leaves, ComMagma.leavesRaw, iha q₁ hq₁, ihb q₂ hq₂, add_comm]
      rw [hlen u.out p hp]
      have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
        conv_rhs => rw [← hu_out]
        rfl
      rw [h1, hc_ml u hu]; simp
    have hemb : embComMag u = embComMagRaw u.out := by
      conv_lhs => rw [← hu_out]
      rfl
    rw [map_smul, hemb, embComMagRaw_eq_planarSum]
    exact hfold (planarList u.out) (c u) hls
  have hg0 : g = 0 := (linearIndependent_iff.mp (evalFBT_linearIndependent N hN)) g hg_eval
  -- Evaluate `g ⟨T₀, hT₀_leaves⟩`: ONLY `u = u₀` contributes, and it contributes `c u₀` (because planarList u₀.out is Nodup and contains (T₀, w₀)!)
  have hgval := congrArg (fun f : {T : FBT // T.leaves = N} →₀ ℝ => f ⟨T₀, hT₀_leaves⟩) hg0
  simp only [g, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at hgval
  -- Helper: foldr on a Nodup list of pairs with `p.2 = w₀` counts `(T₀, w₀)` once!
  have hfold_apply : ∀ (ls : List (FBT × List (Fin N))) (r : ℝ),
      ls.Nodup →
      (((ls.filter (fun p => p.2 = w₀)).foldr
        (fun p (acc : {T : FBT // T.leaves = N} →₀ ℝ) =>
          if h : p.1.leaves = N then acc + Finsupp.single ⟨p.1, h⟩ r else acc) 0) ⟨T₀, hT₀_leaves⟩) =
      if (T₀, w₀) ∈ ls then r else 0 := by
    intro ls r hnd
    induction ls with
    | nil => simp
    | cons p ps ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons, List.mem_cons]
      by_cases hw : p.2 = w₀
      · simp only [hw, decide_true, ↓reduceIte, List.foldr_cons]
        by_cases hpl : p.1.leaves = N
        · simp only [hpl, ↓reduceDIte, Finsupp.add_apply, ih hnd.2]
          by_cases hT : p.1 = T₀
          · have hpeq : p = (T₀, w₀) := Prod.ext hT hw
            have hnot : (T₀, w₀) ∉ ps := hpeq ▸ hnd.1
            simp [hpeq, hnot]
          · have hpeq : ¬ ((T₀, w₀) = p) := fun h => hT (congrArg Prod.fst h).symm
            have hsub : (⟨T₀, hT₀_leaves⟩ : {T : FBT // T.leaves = N}) ≠ ⟨p.1, hpl⟩ := fun h => hT (congrArg Subtype.val h).symm
            simp [hpeq, Finsupp.single_eq_of_ne hsub]
        · simp only [hpl, ↓reduceDIte, ih hnd.2]
          have hne : (T₀, w₀) ≠ p := fun h => hpl (by rw [← congrArg Prod.fst h]; exact hT₀_leaves)
          simp [hne]
      · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, ih hnd.2]
        have hne : (T₀, w₀) ≠ p := fun h => hw (congrArg Prod.snd h).symm
        simp [hne]
  rw [Finset.sum_eq_single u₀] at hgval
  · have hnd₀ : (ComMagma.leavesRaw m₀).Nodup := by
      have h1 : ComMagma.leavesRaw m₀ = ComMagma.leaves u₀ := by rw [← hq₀]; rfl
      rw [h1, hc_ml u₀ hu₀]; exact Finset.univ.nodup
    rw [hfold_apply (planarList m₀) (c u₀) (planarList_nodup m₀ hnd₀)] at hgval
    simp [T₀, w₀, planarList_mem_self m₀] at hgval
    exact hne0 hgval
  · intro u hu hne
    have hu_out : Quot.mk (ComRel N) u.out = u := Quot.out_eq u
    have hnd : (ComMagma.leavesRaw u.out).Nodup := by
      have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
        conv_rhs => rw [← hu_out]
        rfl
      rw [h1, hc_ml u hu]; exact Finset.univ.nodup
    rw [hfold_apply (planarList u.out) (c u) (planarList_nodup u.out hnd)]
    have hnot : (T₀, w₀) ∉ planarList u.out := by
      intro hmem
      obtain ⟨m1, hm1, hq1⟩ := buildMagma_planarList u.out (T₀, w₀) hmem []
      obtain ⟨m2, hm2, hq2⟩ := buildMagma_planarList m₀ (T₀, w₀) (planarList_mem_self m₀) []
      rw [hm2] at hm1
      have hm12 : m1 = m2 := by simpa using hm1.symm
      subst hm12
      exact hne (by rw [← hu_out, ← hq1, hq2, hq₀])
    simp [hnot]
  · intro hnot; exact absurd hu₀ hnot

/-! Section 4B: Unrooted trees, `IsTreeOn`, `evalGraph`, and `ComMag[N] ↪ Unrooted[N]` -/

/-- Inductive characterization of a tree `E` on vertex set `S ⊆ Fin N`. -/
inductive IsTreeOn {N : ℕ} : Finset (Fin N) → Finset (Sym2 (Fin N)) → Prop
  | leaf (r : Fin N) : IsTreeOn {r} ∅
  | glue {S₁ S₂ : Finset (Fin N)} {E₁ E₂ : Finset (Sym2 (Fin N))} {a b : Fin N} :
      IsTreeOn S₁ E₁ → IsTreeOn S₂ E₂ → Disjoint S₁ S₂ → a ∈ S₁ → b ∈ S₂ →
      IsTreeOn (S₁ ∪ S₂) (insert s(a, b) (E₁ ∪ E₂))

lemma isTreeOn_edges_subset {N : ℕ} {S : Finset (Fin N)} {E : Finset (Sym2 (Fin N))}
    (h : IsTreeOn S E) : ∀ e ∈ E, ∀ x ∈ e, x ∈ S := by
  induction h with
  | leaf r => intro e he; simp at he
  | glue _ _ _ ha hb ih₁ ih₂ =>
    intro e he x hx
    simp only [Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | h1 | h2
    · simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (ih₁ e h1 x hx)
    · exact Finset.mem_union_right _ (ih₂ e h2 x hx)

lemma isTreeOn_loopless {N : ℕ} {S : Finset (Fin N)} {E : Finset (Sym2 (Fin N))}
    (h : IsTreeOn S E) : ∀ e ∈ E, ¬ e.IsDiag := by
  induction h with
  | leaf r => intro e he; simp at he
  | glue _ _ hdisj ha hb ih₁ ih₂ =>
    intro e he
    simp only [Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | h1 | h2
    · rw [Sym2.mk_isDiag_iff]
      intro hab; subst hab; exact Finset.disjoint_left.mp hdisj ha hb
    · exact ih₁ e h1
    · exact ih₂ e h2

lemma isTreeOn_card {N : ℕ} {S : Finset (Fin N)} {E : Finset (Sym2 (Fin N))}
    (h : IsTreeOn S E) : E.card + 1 = S.card := by
  induction h with
  | leaf r => simp
  | @glue S₁ S₂ E₁ E₂ a b h₁ h₂ hdisj ha hb ih₁ ih₂ =>
    have hdisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ x y =>
        exact Finset.disjoint_left.mp hdisj (isTreeOn_edges_subset h₁ _ he₁ x (by simp))
          (isTreeOn_edges_subset h₂ _ he₂ x (by simp))
    have hnot : s(a, b) ∉ E₁ ∪ E₂ := by
      rw [Finset.mem_union]; rintro (h' | h')
      · exact Finset.disjoint_left.mp hdisj (isTreeOn_edges_subset h₁ _ h' b (by simp)) hb
      · exact Finset.disjoint_left.mp hdisj ha (isTreeOn_edges_subset h₂ _ h' a (by simp))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisjE,
      Finset.card_union_of_disjoint hdisj]
    omega

/-- Removing a root `r ∈ S` from a tree `(S, E)` decomposes `S \ {r}` into disjoint child subtrees! -/
lemma isTreeOn_root_decomp {N : ℕ} {S : Finset (Fin N)} {E : Finset (Sym2 (Fin N))}
    (h : IsTreeOn S E) :
    ∀ r ∈ S,
      let nb := Finset.univ.filter fun v => s(r, v) ∈ E
      ∃ (Sv : Fin N → Finset (Fin N)) (Ev : Fin N → Finset (Sym2 (Fin N))),
        (∀ v ∈ nb, IsTreeOn (Sv v) (Ev v) ∧ v ∈ Sv v) ∧
        (∀ v ∈ nb, r ∉ Sv v) ∧
        (Set.PairwiseDisjoint (nb : Set (Fin N)) Sv) ∧
        (S.erase r = nb.biUnion Sv) ∧
        (E.filter (fun e => r ∉ e) = nb.biUnion Ev) := by
  induction h with
  | leaf x =>
    intro r hr
    have rfl' : r = x := Finset.mem_singleton.mp hr
    subst rfl'
    refine ⟨fun _ => ∅, fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | @glue S₁ S₂ E₁ E₂ a b h₁ h₂ hdisj ha hb ih₁ ih₂ =>
    intro r hr
    -- Symmetric helper: assume r ∈ S₁!
    have hside : ∀ {A B : Finset (Fin N)} {EA EB : Finset (Sym2 (Fin N))} {x y : Fin N},
        IsTreeOn A EA → IsTreeOn B EB → Disjoint A B → x ∈ A → y ∈ B → r ∈ A →
        (∀ r' ∈ A, ∃ (Sv : Fin N → Finset (Fin N)) (Ev : Fin N → Finset (Sym2 (Fin N))),
          (∀ v ∈ Finset.univ.filter (fun v => s(r', v) ∈ EA), IsTreeOn (Sv v) (Ev v) ∧ v ∈ Sv v) ∧
          (∀ v ∈ Finset.univ.filter (fun v => s(r', v) ∈ EA), r' ∉ Sv v) ∧
          Set.PairwiseDisjoint ((Finset.univ.filter fun v => s(r', v) ∈ EA) : Set (Fin N)) Sv ∧
          A.erase r' = (Finset.univ.filter fun v => s(r', v) ∈ EA).biUnion Sv ∧
          EA.filter (fun e => r' ∉ e) = (Finset.univ.filter fun v => s(r', v) ∈ EA).biUnion Ev) →
        ∃ (Sv : Fin N → Finset (Fin N)) (Ev : Fin N → Finset (Sym2 (Fin N))),
          (∀ v ∈ Finset.univ.filter (fun v => s(r, v) ∈ insert s(x, y) (EA ∪ EB)), IsTreeOn (Sv v) (Ev v) ∧ v ∈ Sv v) ∧
          (∀ v ∈ Finset.univ.filter (fun v => s(r, v) ∈ insert s(x, y) (EA ∪ EB)), r ∉ Sv v) ∧
          Set.PairwiseDisjoint ((Finset.univ.filter fun v => s(r, v) ∈ insert s(x, y) (EA ∪ EB)) : Set (Fin N)) Sv ∧
          (A ∪ B).erase r = (Finset.univ.filter fun v => s(r, v) ∈ insert s(x, y) (EA ∪ EB)).biUnion Sv ∧
          (insert s(x, y) (EA ∪ EB)).filter (fun e => r ∉ e) =
            (Finset.univ.filter fun v => s(r, v) ∈ insert s(x, y) (EA ∪ EB)).biUnion Ev := by
      intro A B EA EB x y hA hB hdAB hx hy hrA ihA
      obtain ⟨Sv, Ev, htr, hrnot, hpw, hS, hE⟩ := ihA r hrA
      have hrB : r ∉ B := Finset.disjoint_left.mp hdAB hrA
      have hEB_notr : ∀ e ∈ EB, r ∉ e := fun e he hre => hrB (isTreeOn_edges_subset hB e he r hre)
      by_cases hrx : r = x
      · -- Case r = x: y is a NEW neighbor of r with subtree (B, EB)!
        subst hrx
        have hnb : Finset.univ.filter (fun v => s(r, v) ∈ insert s(r, y) (EA ∪ EB)) =
            insert y (Finset.univ.filter fun v => s(r, v) ∈ EA) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro (heq | h1 | h2)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨hry, _⟩
              · exact Or.inl rfl
              · exact absurd hry (fun h => hrB (h ▸ hy))
            · exact Or.inr h1
            · exact absurd (by simp : r ∈ s(r, v)) (hEB_notr _ h2)
          · rintro (rfl | h1)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl h1)
        have hy_not : y ∉ Finset.univ.filter (fun v => s(r, v) ∈ EA) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem; exact hrB (by have := isTreeOn_edges_subset hA _ hmem y (by simp); exact absurd this (Finset.disjoint_right.mp hdAB hy))
        let Sv' : Fin N → Finset (Fin N) := Function.update Sv y B
        let Ev' : Fin N → Finset (Sym2 (Fin N)) := Function.update Ev y EB
        refine ⟨Sv', Ev', ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; rw [hnb, Finset.mem_insert] at hv
          rcases hv with rfl | hv'
          · simp [Sv', Ev', hB, hy]
          · have hvy : v ≠ y := fun h => hy_not (h ▸ hv')
            simp [Sv', Ev', Function.update_of_ne hvy, htr v hv']
        · intro v hv; rw [hnb, Finset.mem_insert] at hv
          rcases hv with rfl | hv'
          · simpa [Sv'] using hrB
          · have hvy : v ≠ y := fun h => hy_not (h ▸ hv')
            simp [Sv', Function.update_of_ne hvy, hrnot v hv']
        · rw [hnb, Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨?_, ?_⟩
          · intro u hu v hv huv
            have huy : u ≠ y := fun h => hy_not (h ▸ hu)
            have hvy : v ≠ y := fun h => hy_not (h ▸ hv)
            simp only [Function.onFun, Sv', Function.update_of_ne huy, Function.update_of_ne hvy]
            exact hpw hu hv huv
          · intro v hv _
            have hvy : v ≠ y := fun h => hy_not (h ▸ hv)
            simp only [Function.onFun, Sv', Function.update_self, Function.update_of_ne hvy]
            have hsub : Sv v ⊆ A := by
              intro z hz
              have : z ∈ A.erase r := by rw [hS]; exact Finset.mem_biUnion.mpr ⟨v, hv, hz⟩
              exact Finset.mem_of_mem_erase this
            exact Disjoint.mono_right hsub hdAB.symm
        · rw [hnb, Finset.biUnion_insert, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hrB, hS, Finset.union_comm]
          simp only [Sv', Function.update_self]
          congr 1
          refine Finset.biUnion_congr rfl fun v hv => ?_
          have hvy : v ≠ y := fun h => hy_not (h ▸ hv)
          rw [Function.update_of_ne hvy]
        · rw [hnb, Finset.biUnion_insert, Finset.filter_insert, if_neg (by simp), Finset.filter_union,
            Finset.filter_true_of_mem hEB_notr, hE, Finset.union_comm]
          simp only [Ev', Function.update_self]
          congr 1
          refine Finset.biUnion_congr rfl fun v hv => ?_
          have hvy : v ≠ y := fun h => hy_not (h ▸ hv)
          rw [Function.update_of_ne hvy]
      · -- Case r ≠ x: x ∈ A.erase r, so x lies in a unique child subtree `Sv v₀`!
        have hx_er : x ∈ A.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrx, hx⟩
        rw [hS, Finset.mem_biUnion] at hx_er
        obtain ⟨v₀, hv₀, hxv₀⟩ := hx_er
        have hnb : Finset.univ.filter (fun v => s(r, v) ∈ insert s(x, y) (EA ∪ EB)) =
            Finset.univ.filter (fun v => s(r, v) ∈ EA) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro (heq | h1 | h2)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hrx
              · exact absurd h1 (fun h => hrB (h ▸ hy))
            · exact h1
            · exact absurd (by simp : r ∈ s(r, v)) (hEB_notr _ h2)
          · exact fun h1 => Or.inr (Or.inl h1)
        let Sv' : Fin N → Finset (Fin N) := Function.update Sv v₀ (Sv v₀ ∪ B)
        let Ev' : Fin N → Finset (Sym2 (Fin N)) := Function.update Ev v₀ (insert s(x, y) (Ev v₀ ∪ EB))
        have hdisj_v0B : Disjoint (Sv v₀) B := by
          have hsub : Sv v₀ ⊆ A := fun z hz => Finset.mem_of_mem_erase (by rw [hS]; exact Finset.mem_biUnion.mpr ⟨v₀, hv₀, hz⟩)
          exact Disjoint.mono_left hsub hdAB
        refine ⟨Sv', Ev', ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; rw [hnb] at hv
          by_cases hvv : v = v₀
          · subst hvv; simp only [Sv', Ev', Function.update_self]
            exact ⟨IsTreeOn.glue (htr v hv).1 hB hdisj_v0B hxv₀ hy, Finset.mem_union_left _ (htr v hv).2⟩
          · simp only [Sv', Ev', Function.update_of_ne hvv]; exact htr v hv
        · intro v hv; rw [hnb] at hv
          by_cases hvv : v = v₀
          · subst hvv; simp [Sv', hrnot v hv, hrB]
          · simp [Sv', Function.update_of_ne hvv, hrnot v hv]
        · rw [hnb]; intro u hu v hv huv
          have hsub : ∀ w ∈ Finset.univ.filter (fun v => s(r, v) ∈ EA), Sv w ⊆ A := fun w hw z hz =>
            Finset.mem_of_mem_erase (by rw [hS]; exact Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)
          by_cases hu0 : u = v₀
          · subst hu0; have hv0 : v ≠ u := Ne.symm huv
            simp only [Function.onFun, Sv', Function.update_self, Function.update_of_ne hv0]
            exact Finset.disjoint_union_left.mpr ⟨hpw hu hv huv, Disjoint.mono_right (hsub v hv) hdAB.symm⟩
          · by_cases hv0 : v = v₀
            · subst hv0; simp only [Function.onFun, Sv', Function.update_self, Function.update_of_ne hu0]
              exact Finset.disjoint_union_right.mpr ⟨hpw hu hv huv, Disjoint.mono_left (hsub u hu) hdAB⟩
            · simp only [Function.onFun, Sv', Function.update_of_ne hu0, Function.update_of_ne hv0]; exact hpw hu hv huv
        · rw [hnb, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hrB, hS]
          ext z; simp only [Finset.mem_union, Finset.mem_biUnion]
          constructor
          · rintro (⟨v, hv, hz⟩ | hzB)
            · refine ⟨v, hv, ?_⟩
              by_cases hvv : v = v₀
              · subst hvv; simp [Sv', hz]
              · simp [Sv', Function.update_of_ne hvv, hz]
            · refine ⟨v₀, hv₀, ?_⟩; simp [Sv', hzB]
          · rintro ⟨v, hv, hz⟩
            by_cases hvv : v = v₀
            · subst hvv; simp only [Sv', Function.update_self, Finset.mem_union] at hz
              rcases hz with h1 | h2
              · exact Or.inl ⟨v, hv, h1⟩
              · exact Or.inr h2
            · simp only [Sv', Function.update_of_ne hvv] at hz
              exact Or.inl ⟨v, hv, hz⟩
        · have hr_not_xy : r ∉ s(x, y) := by
            simp only [Sym2.mem_iff, not_or]; exact ⟨hrx, fun h => hrB (h ▸ hy)⟩
          rw [hnb, Finset.filter_insert, if_pos hr_not_xy, Finset.filter_union,
            Finset.filter_true_of_mem hEB_notr, hE]
          ext e; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
          constructor
          · rintro (rfl | ⟨v, hv, he⟩ | heB)
            · exact ⟨v₀, hv₀, by simp [Ev']⟩
            · refine ⟨v, hv, ?_⟩
              by_cases hvv : v = v₀
              · subst hvv; simp [Ev', he]
              · simp [Ev', Function.update_of_ne hvv, he]
            · exact ⟨v₀, hv₀, by simp [Ev', heB]⟩
          · rintro ⟨v, hv, he⟩
            by_cases hvv : v = v₀
            · subst hvv; simp only [Ev', Function.update_self, Finset.mem_insert, Finset.mem_union] at he
              rcases he with rfl | h1 | h2
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨v, hv, h1⟩)
              · exact Or.inr (Or.inr h2)
            · simp only [Ev', Function.update_of_ne hvv] at he
              exact Or.inr (Or.inl ⟨v, hv, he⟩)
    rcases Finset.mem_union.mp hr with hr₁ | hr₂
    · exact hside h₁ h₂ hdisj ha hb hr₁ ih₁
    · have h := hside h₂ h₁ hdisj.symm hb ha hr₂ ih₂
      simpa [Finset.union_comm, Sym2.eq_swap] using h

/-- Evaluate a rooted tree `(E, r)` in `DendN N` using `bPlus lhdN`! -/
noncomputable def evalGraphAux {N : ℕ} : ℕ → Finset (Sym2 (Fin N)) → Fin N → DendN N
  | 0, _, _ => 0
  | fuel + 1, E, r =>
    let nb := (Finset.univ.filter fun v => s(r, v) ∈ E).sort (· ≤ ·)
    let E' := E.filter fun e => r ∉ e
    bPlus lhdN (Finsupp.single (PBT.x, [r]) 1) (nb.map fun v => evalGraphAux fuel E' v)

lemma evalGraphAux_fuel_irrel {N : ℕ} :
    ∀ k : ℕ, ∀ S : Finset (Fin N), ∀ E : Finset (Sym2 (Fin N)), IsTreeOn S E →
      S.card ≤ k → ∀ r ∈ S, ∀ f₁ f₂ : ℕ, S.card ≤ f₁ → S.card ≤ f₂ →
        evalGraphAux f₁ E r = evalGraphAux f₂ E r := by
  intro k
  induction k with
  | zero =>
    intro S E _ hcard r hr
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | succ k ih =>
    intro S E hT hcard r hr f₁ f₂ hf₁ hf₂
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hr⟩
    obtain ⟨g₁, rfl⟩ : ∃ g₁, f₁ = g₁ + 1 := ⟨f₁ - 1, by omega⟩
    obtain ⟨g₂, rfl⟩ : ∃ g₂, f₂ = g₂ + 1 := ⟨f₂ - 1, by omega⟩
    simp only [evalGraphAux]
    obtain ⟨Sv, Ev, htr, hrnot, hpw, hS, hE⟩ := isTreeOn_root_decomp hT r hr
    have hsub_disj : ∀ (E₁ E₂ : Finset (Sym2 (Fin N))) (S₁ S₂ : Finset (Fin N)),
        (∀ e ∈ E₁, ∀ x ∈ e, x ∈ S₁) → (∀ e ∈ E₂, ∀ x ∈ e, x ∈ S₂) → Disjoint S₁ S₂ →
        ∀ f : ℕ, ∀ x ∈ S₁, evalGraphAux f (E₁ ∪ E₂) x = evalGraphAux f E₁ x := by
      intro E₁ E₂ S₁ S₂ h1 h2 hd f
      induction f generalizing E₁ S₁ with
      | zero => intro x _; rfl
      | succ f ihf =>
        intro x hx
        simp only [evalGraphAux]
        have hnb : Finset.univ.filter (fun v => s(x, v) ∈ E₁ ∪ E₂) =
            Finset.univ.filter (fun v => s(x, v) ∈ E₁) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun h => h.resolve_right (fun h' => Finset.disjoint_left.mp hd hx (h2 _ h' x (by simp))), Or.inl⟩
        have hfilt : (E₁ ∪ E₂).filter (fun e => x ∉ e) = E₁.filter (fun e => x ∉ e) ∪ E₂ := by
          have hE₂ : E₂.filter (fun e => x ∉ e) = E₂ :=
            Finset.filter_true_of_mem fun e he hxe => Finset.disjoint_left.mp hd hx (h2 e he x hxe)
          rw [Finset.filter_union, hE₂]
        rw [hnb, hfilt]
        congr 1; apply List.map_congr_left
        intro v hv
        rw [Finset.mem_sort, Finset.mem_filter] at hv
        have hvS₁ : v ∈ S₁ := h1 _ hv.2 v (by simp)
        exact ihf (E₁.filter fun e => x ∉ e) S₁ (fun e he => h1 e (Finset.mem_of_mem_filter e he)) hd v hvS₁
    congr 1; apply List.map_congr_left
    intro v hv
    rw [Finset.mem_sort] at hv
    -- E.filter (r ∉ ·) = Ev v ∪ (nb.erase v).biUnion Ev!
    have hsplitE : E.filter (fun e => r ∉ e) = Ev v ∪ ((Finset.univ.filter fun w => s(r, w) ∈ E).erase v).biUnion Ev := by
      rw [hE]
      conv_lhs => rw [← Finset.insert_erase hv]
      rw [Finset.biUnion_insert]
    have hdisj_v : Disjoint (Sv v) (((Finset.univ.filter fun w => s(r, w) ∈ E).erase v).biUnion Sv) := by
      rw [Finset.disjoint_biUnion_right]
      intro w hw
      exact hpw hv (Finset.mem_of_mem_erase hw) (Ne.symm (Finset.ne_of_mem_erase hw))
    rw [hsplitE]
    have h1 := hsub_disj (Ev v) _ (Sv v) _ (isTreeOn_edges_subset (htr v hv).1)
      (fun e he x hx => by
        obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_biUnion.mpr ⟨w, hw, isTreeOn_edges_subset (htr w (Finset.mem_of_mem_erase hw)).1 e hew x hx⟩)
      hdisj_v g₁ v (htr v hv).2
    have h2 := hsub_disj (Ev v) _ (Sv v) _ (isTreeOn_edges_subset (htr v hv).1)
      (fun e he x hx => by
        obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_biUnion.mpr ⟨w, hw, isTreeOn_edges_subset (htr w (Finset.mem_of_mem_erase hw)).1 e hew x hx⟩)
      hdisj_v g₂ v (htr v hv).2
    rw [h1, h2]
    have hlt_S : (Sv v).card ≤ S.card - 1 := by
      have hsub : Sv v ⊆ S.erase r := fun z hz => by rw [hS]; exact Finset.mem_biUnion.mpr ⟨v, hv, hz⟩
      have hlt : (Sv v).card ≤ (S.erase r).card := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hr] at hlt
    exact ih (Sv v) (Ev v) (htr v hv).1 (by omega) v (htr v hv).2 g₁ g₂ (by omega) (by omega)

/-- Grafting formula for `evalGraphAux` on trees! -/
lemma evalGraphAux_graft {N : ℕ} :
    ∀ k : ℕ, ∀ S₁ S₂ : Finset (Fin N), ∀ E₁ E₂ : Finset (Sym2 (Fin N)),
      IsTreeOn S₁ E₁ → IsTreeOn S₂ E₂ → Disjoint S₁ S₂ → S₁.card ≤ k →
      ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂,
        ∑ a ∈ S₁, evalGraphAux (N + 1) (insert s(a, r₂) (E₁ ∪ E₂)) r₁ =
        lhdN (evalGraphAux (N + 1) E₁ r₁) (evalGraphAux (N + 1) E₂ r₂) := by
  have hsub_disj : ∀ (E₁ E₂ : Finset (Sym2 (Fin N))) (S₁ S₂ : Finset (Fin N)),
      (∀ e ∈ E₁, ∀ x ∈ e, x ∈ S₁) → (∀ e ∈ E₂, ∀ x ∈ e, x ∈ S₂) → Disjoint S₁ S₂ →
      ∀ f : ℕ, ∀ x ∈ S₁, evalGraphAux f (E₁ ∪ E₂) x = evalGraphAux f E₁ x := by
    intro E₁ E₂ S₁ S₂ h1 h2 hd f
    induction f generalizing E₁ S₁ with
    | zero => intro x _; rfl
    | succ f ihf =>
      intro x hx
      simp only [evalGraphAux]
      have hnb : Finset.univ.filter (fun v => s(x, v) ∈ E₁ ∪ E₂) =
          Finset.univ.filter (fun v => s(x, v) ∈ E₁) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun h => h.resolve_right (fun h' => Finset.disjoint_left.mp hd hx (h2 _ h' x (by simp))), Or.inl⟩
      have hfilt : (E₁ ∪ E₂).filter (fun e => x ∉ e) = E₁.filter (fun e => x ∉ e) ∪ E₂ := by
        have hE₂ : E₂.filter (fun e => x ∉ e) = E₂ :=
          Finset.filter_true_of_mem fun e he hxe => Finset.disjoint_left.mp hd hx (h2 e he x hxe)
        rw [Finset.filter_union, hE₂]
      rw [hnb, hfilt]
      congr 1; apply List.map_congr_left
      intro v hv
      rw [Finset.mem_sort, Finset.mem_filter] at hv
      exact ihf (E₁.filter fun e => x ∉ e) S₁ (fun e he => h1 e (Finset.mem_of_mem_filter e he)) hd v (h1 _ hv.2 v (by simp))
  intro k
  induction k with
  | zero =>
    intro S₁ _ _ _ _ _ _ hcard r₁ hr₁
    have := Finset.card_pos.mpr ⟨r₁, hr₁⟩; omega
  | succ k ih =>
    intro S₁ S₂ E₁ E₂ hT₁ hT₂ hdisj hcard r₁ hr₁ r₂ hr₂
    have hcard_S₁ : S₁.card ≤ N := (Finset.card_le_univ S₁).trans (by simp)
    have hcard_S₂ : S₂.card ≤ N := (Finset.card_le_univ S₂).trans (by simp)
    have hcard_U : (S₁ ∪ S₂).card ≤ N := (Finset.card_le_univ _).trans (by simp)
    obtain ⟨Sv, Ev, htr, hrnot, hpw, hS, hE⟩ := isTreeOn_root_decomp hT₁ r₁ hr₁
    set nb := Finset.univ.filter fun v => s(r₁, v) ∈ E₁
    set nbList := nb.sort (· ≤ ·)
    -- Split `∑ a ∈ S₁` into `a = r₁` and `∑ v ∈ nb, ∑ a ∈ Sv v`!
    rw [← Finset.insert_erase hr₁, Finset.sum_insert (Finset.notMem_erase r₁ S₁), hS,
      Finset.sum_biUnion (fun u hu v hv huv => hpw hu hv huv)]
    -- First compute `evalGraphAux (N + 1) E₁ r₁ = bPlus lhdN (gen r₁) (nbList.map fun v => evalGraphAux (N + 1) (Ev v) v)`!
    have heval1 : evalGraphAux (N + 1) E₁ r₁ =
        bPlus lhdN (Finsupp.single (PBT.x, [r₁]) 1) (nbList.map fun v => evalGraphAux (N + 1) (Ev v) v) := by
      simp only [evalGraphAux]
      congr 1; apply List.map_congr_left
      intro v hv; rw [Finset.mem_sort] at hv
      have hsplitE : E₁.filter (fun e => r₁ ∉ e) = Ev v ∪ (nb.erase v).biUnion Ev := by
        rw [hE]
        have hv' : v ∈ nb := hv
        conv_lhs => rw [← Finset.insert_erase hv']
        rw [Finset.biUnion_insert]
      have hdisj_v : Disjoint (Sv v) ((nb.erase v).biUnion Sv) := by
        rw [Finset.disjoint_biUnion_right]; intro w hw
        exact hpw hv (Finset.mem_of_mem_erase hw) (Ne.symm (Finset.ne_of_mem_erase hw))
      rw [hsplitE, hsub_disj (Ev v) _ (Sv v) _ (isTreeOn_edges_subset (htr v hv).1)
        (fun e he x hx => by obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he; exact Finset.mem_biUnion.mpr ⟨w, hw, isTreeOn_edges_subset (htr w (Finset.mem_of_mem_erase hw)).1 e hew x hx⟩)
        hdisj_v N v (htr v hv).2]
      have hcv : (Sv v).card ≤ N := (Finset.card_le_univ _).trans (by simp)
      exact evalGraphAux_fuel_irrel (Sv v).card (Sv v) (Ev v) (htr v hv).1 le_rfl v (htr v hv).2 N (N + 1) hcv (by omega)
    rw [heval1, bPlus_graft_eq]
    congr 1
    · -- Term `a = r₁`: equals `bPlus lhdN (gen r₁) (evalGraphAux (N + 1) E₂ r₂ :: nbList.map ...)`!
      conv_lhs => rw [evalGraphAux]
      have hr₁_not_S₂ : r₁ ∉ S₂ := Finset.disjoint_left.mp hdisj hr₁
      have hnb' : Finset.univ.filter (fun v => s(r₁, v) ∈ insert s(r₁, r₂) (E₁ ∪ E₂)) = insert r₂ nb := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, nb]
        constructor
        · rintro (heq | h1 | h2)
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨h12, _⟩
            · exact Or.inl rfl
            · exact absurd h12 (fun h => hr₁_not_S₂ (h ▸ hr₂))
          · exact Or.inr h1
          · exact absurd (isTreeOn_edges_subset hT₂ _ h2 r₁ (by simp)) hr₁_not_S₂
        · rintro (rfl | h1)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
      have hr₂_not_nb : r₂ ∉ nb := by
        intro hmem; simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact Finset.disjoint_right.mp hdisj hr₂ (isTreeOn_edges_subset hT₁ _ hmem r₂ (by simp))
      have hfilt' : (insert s(r₁, r₂) (E₁ ∪ E₂)).filter (fun e => r₁ ∉ e) = E₁.filter (fun e => r₁ ∉ e) ∪ E₂ := by
        have hE₂ : E₂.filter (fun e => r₁ ∉ e) = E₂ :=
          Finset.filter_true_of_mem fun e he hre => hr₁_not_S₂ (isTreeOn_edges_subset hT₂ e he r₁ hre)
        rw [Finset.filter_insert, if_neg (by simp), Finset.filter_union, hE₂]
      rw [hnb', hfilt']
      have hperm : ((insert r₂ nb).sort (· ≤ ·)).Perm (r₂ :: nbList) := by
        apply List.Perm.symm
        rw [List.perm_iff_count]
        intro x
        have hnd1 : (r₂ :: nbList).Nodup := List.nodup_cons.mpr ⟨by simp [nbList, hr₂_not_nb], Finset.sort_nodup _ _⟩
        have hnd2 : ((insert r₂ nb).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
        rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
        simp [nbList, Finset.mem_sort]
      rw [bPlus_perm lhdN lhdN_preLie _ _ _ _ rfl (hperm.map _)]
      simp only [List.map_cons]
      congr 1; congr 1
      · rw [Finset.union_comm, hsub_disj E₂ (E₁.filter fun e => r₁ ∉ e) S₂ S₁
          (isTreeOn_edges_subset hT₂) (fun e he => isTreeOn_edges_subset hT₁ e (Finset.mem_of_mem_filter e he))
          hdisj.symm N r₂ hr₂]
        exact evalGraphAux_fuel_irrel S₂.card S₂ E₂ hT₂ le_rfl r₂ hr₂ N (N + 1) hcard_S₂ (by omega)
      · apply List.map_congr_left
        intro v hv; rw [Finset.mem_sort] at hv
        rw [hsub_disj (E₁.filter fun e => r₁ ∉ e) E₂ S₁ S₂
          (fun e he => isTreeOn_edges_subset hT₁ e (Finset.mem_of_mem_filter e he))
          (isTreeOn_edges_subset hT₂) hdisj N v (isTreeOn_edges_subset hT₁ _ (Finset.mem_filter.mp hv).2 v (by simp))]
        have hsplitE : E₁.filter (fun e => r₁ ∉ e) = Ev v ∪ (nb.erase v).biUnion Ev := by
          rw [hE]
          have hv' : v ∈ nb := hv
          conv_lhs => rw [← Finset.insert_erase hv']
          rw [Finset.biUnion_insert]
        have hdisj_v : Disjoint (Sv v) ((nb.erase v).biUnion Sv) := by
          rw [Finset.disjoint_biUnion_right]; intro w hw
          exact hpw hv (Finset.mem_of_mem_erase hw) (Ne.symm (Finset.ne_of_mem_erase hw))
        rw [hsplitE, hsub_disj (Ev v) _ (Sv v) _ (isTreeOn_edges_subset (htr v hv).1)
          (fun e he x hx => by obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he; exact Finset.mem_biUnion.mpr ⟨w, hw, isTreeOn_edges_subset (htr w (Finset.mem_of_mem_erase hw)).1 e hew x hx⟩)
          hdisj_v N v (htr v hv).2]
        have hcv : (Sv v).card ≤ N := (Finset.card_le_univ _).trans (by simp)
        exact evalGraphAux_fuel_irrel (Sv v).card (Sv v) (Ev v) (htr v hv).1 le_rfl v (htr v hv).2 N (N + 1) hcv (by omega)
    · -- Term `∑ v ∈ nb, ∑ a ∈ Sv v`: matches `((graftList lhdN (eval E₂ r₂) (nbList.map ...)).map (bPlus ...)).sum`!
      -- Helper: sum of `graftList y (l.map f)` equals `∑ v ∈ l, bPlus x (l with v replaced by lhd (f v) y)`!
      have hsum_nb : ∑ v ∈ nb, ∑ a ∈ Sv v, evalGraphAux (N + 1) (insert s(a, r₂) (E₁ ∪ E₂)) r₁ =
          (nbList.map fun v => ∑ a ∈ Sv v, evalGraphAux (N + 1) (insert s(a, r₂) (E₁ ∪ E₂)) r₁).sum := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        have hs : (nbList : Multiset (Fin N)) = nb.val := Finset.sort_eq nb (· ≤ ·)
        rw [hs]; rfl
      rw [hsum_nb]
      -- Prove list identity by induction on a split `pre ++ v :: post = nbList`!
      have hgl_eq : ∀ (pre suf : List (Fin N)), (pre ++ suf) = nbList →
          (suf.map fun v => ∑ a ∈ Sv v, evalGraphAux (N + 1) (insert s(a, r₂) (E₁ ∪ E₂)) r₁).sum =
          ((graftList lhdN (evalGraphAux (N + 1) E₂ r₂) (suf.map fun v => evalGraphAux (N + 1) (Ev v) v)).map
            (fun ws => bPlus lhdN (Finsupp.single (PBT.x, [r₁]) 1) ((pre.map fun v => evalGraphAux (N + 1) (Ev v) v) ++ ws))).sum := by
        intro pre suf
        induction suf generalizing pre with
        | nil => intro _; simp [graftList]
        | cons v vs ihs =>
          intro hps
          simp only [List.map_cons, List.sum_cons, graftList, List.map_map, Function.comp_def]
          have htail := ihs (pre ++ [v]) (by simpa [List.append_assoc] using hps)
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] at htail
          rw [htail]; congr 1
          have hv : v ∈ nb := by
            have : v ∈ nbList := by rw [← hps]; simp
            exact (Finset.mem_sort _).mp this
          have hdisj_vS₂ : Disjoint (Sv v) S₂ := by
            have hsub : Sv v ⊆ S₁ := fun z hz => Finset.mem_of_mem_erase (by rw [hS]; exact Finset.mem_biUnion.mpr ⟨v, hv, hz⟩)
            exact Disjoint.mono_left hsub hdisj
          have hcard_v : (Sv v).card ≤ k := by
            have hsub : Sv v ⊆ S₁.erase r₁ := fun z hz => by rw [hS]; exact Finset.mem_biUnion.mpr ⟨v, hv, hz⟩
            have hlt := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hr₁] at hlt; omega
          have hih_v := ih (Sv v) S₂ (Ev v) E₂ (htr v hv).1 hT₂ hdisj_vS₂ hcard_v v (htr v hv).2 r₂ hr₂
          rw [← hih_v, bPlus_sum_slot]
          refine Finset.sum_congr rfl fun a ha => ?_
          -- Compute `evalGraphAux (N + 1) (insert s(a, r₂) (E₁ ∪ E₂)) r₁`!
          conv_lhs => rw [evalGraphAux]
          have ha_ne_r₁ : a ≠ r₁ := fun h => hrnot v hv (h ▸ ha)
          have hr₁_not_S₂ : r₁ ∉ S₂ := Finset.disjoint_left.mp hdisj hr₁
          have hnb_a : Finset.univ.filter (fun w => s(r₁, w) ∈ insert s(a, r₂) (E₁ ∪ E₂)) = nb := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, nb]
            constructor
            · rintro (heq | h1 | h2)
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1.symm ha_ne_r₁
                · exact absurd h1 (fun h => hr₁_not_S₂ (h ▸ hr₂))
              · exact h1
              · exact absurd (isTreeOn_edges_subset hT₂ _ h2 r₁ (by simp)) hr₁_not_S₂
            · exact fun h1 => Or.inr (Or.inl h1)
          have hr₁_not_ar₂ : r₁ ∉ s(a, r₂) := by
            simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm ha_ne_r₁, fun h => hr₁_not_S₂ (h ▸ hr₂)⟩
          have hfilt_a : (insert s(a, r₂) (E₁ ∪ E₂)).filter (fun e => r₁ ∉ e) =
              insert s(a, r₂) (Ev v ∪ E₂) ∪ (nb.erase v).biUnion Ev := by
            have hE₂ : E₂.filter (fun e => r₁ ∉ e) = E₂ :=
              Finset.filter_true_of_mem fun e he hre => hr₁_not_S₂ (isTreeOn_edges_subset hT₂ e he r₁ hre)
            rw [Finset.filter_insert, if_pos hr₁_not_ar₂, Finset.filter_union, hE₂, hE]
            have hv' : v ∈ nb := hv
            conv_lhs => rw [← Finset.insert_erase hv']
            rw [Finset.biUnion_insert]
            ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto
          rw [hnb_a, hfilt_a, show nb.sort (· ≤ ·) = nbList from rfl, ← hps, List.map_append, List.map_cons]
          congr 1; congr 1
          · apply List.map_congr_left
            intro w hw
            have hwnb : w ∈ nb := (Finset.mem_sort (r := (· ≤ ·))).mp (by change w ∈ nbList; rw [← hps]; simp [hw])
            have hne_wv : w ≠ v := by
              have hnd : (pre ++ v :: vs).Nodup := by rw [hps]; exact Finset.sort_nodup _ _
              rw [List.nodup_append] at hnd
              intro heq; subst heq; exact hnd.2.2 w hw w (by simp) rfl
            have hw_er : w ∈ nb.erase v := Finset.mem_erase.mpr ⟨hne_wv, hwnb⟩
            have hsplitW : insert s(a, r₂) (Ev v ∪ E₂) ∪ (nb.erase v).biUnion Ev =
                Ev w ∪ (insert s(a, r₂) (Ev v ∪ E₂) ∪ ((nb.erase v).erase w).biUnion Ev) := by
              have hbi : (nb.erase v).biUnion Ev = Ev w ∪ ((nb.erase v).erase w).biUnion Ev := by
                conv_lhs => rw [← Finset.insert_erase hw_er]
                rw [Finset.biUnion_insert]
              rw [hbi, Finset.union_left_comm]
            have hdisjW : Disjoint (Sv w) ((Sv v ∪ S₂) ∪ ((nb.erase v).erase w).biUnion Sv) := by
              refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hpw hwnb hv hne_wv, ?_⟩, ?_⟩
              · have hsub : Sv w ⊆ S₁ := fun z hz => Finset.mem_of_mem_erase (by rw [hS]; exact Finset.mem_biUnion.mpr ⟨w, hwnb, hz⟩)
                exact Disjoint.mono_left hsub hdisj
              · rw [Finset.disjoint_biUnion_right]; intro u hu
                exact hpw hwnb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)) (Ne.symm (Finset.ne_of_mem_erase hu))
            rw [hsplitW, hsub_disj (Ev w) _ (Sv w) _ (isTreeOn_edges_subset (htr w hwnb).1)
              (fun e he x hx => by
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion] at he
                rcases he with ((rfl | h1 | h2) | ⟨u, hu, heu⟩)
                · simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr₂)
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (isTreeOn_edges_subset (htr v hv).1 e h1 x hx))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (isTreeOn_edges_subset hT₂ e h2 x hx))
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, isTreeOn_edges_subset (htr u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1 e heu x hx⟩))
              hdisjW N w (htr w hwnb).2]
            have hcard_w : (Sv w).card ≤ N := (Finset.card_le_univ _).trans (by simp)
            exact evalGraphAux_fuel_irrel (Sv w).card (Sv w) (Ev w) (htr w hwnb).1 le_rfl w (htr w hwnb).2 N (N + 1)
              hcard_w (by omega)
          · congr 1
            · have hT_v2 : IsTreeOn (Sv v ∪ S₂) (insert s(a, r₂) (Ev v ∪ E₂)) :=
                IsTreeOn.glue (htr v hv).1 hT₂ hdisj_vS₂ ha hr₂
              have hdisj_v2 : Disjoint (Sv v ∪ S₂) ((nb.erase v).biUnion Sv) := by
                rw [Finset.disjoint_biUnion_right]; intro u hu
                have hunb := Finset.mem_of_mem_erase hu
                have hsub : Sv u ⊆ S₁ := fun z hz => Finset.mem_of_mem_erase (by rw [hS]; exact Finset.mem_biUnion.mpr ⟨u, hunb, hz⟩)
                exact Finset.disjoint_union_left.mpr ⟨hpw hv hunb (Ne.symm (Finset.ne_of_mem_erase hu)),
                  Disjoint.mono_right hsub hdisj.symm⟩
              rw [hsub_disj (insert s(a, r₂) (Ev v ∪ E₂)) _ (Sv v ∪ S₂) _ (isTreeOn_edges_subset hT_v2)
                (fun e he x hx => by obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp he; exact Finset.mem_biUnion.mpr ⟨u, hu, isTreeOn_edges_subset (htr u (Finset.mem_of_mem_erase hu)).1 e heu x hx⟩)
                hdisj_v2 N v (Finset.mem_union_left _ (htr v hv).2)]
              have hcard_v2 : (Sv v ∪ S₂).card ≤ N := (Finset.card_le_univ _).trans (by simp)
              exact evalGraphAux_fuel_irrel (Sv v ∪ S₂).card (Sv v ∪ S₂) _ hT_v2 le_rfl v (Finset.mem_union_left _ (htr v hv).2)
                N (N + 1) hcard_v2 (by omega)
            · apply List.map_congr_left
              intro w hw
              have hwnb : w ∈ nb := (Finset.mem_sort (r := (· ≤ ·))).mp (by change w ∈ nbList; rw [← hps]; simp [hw])
              have hne_wv : w ≠ v := by
                have hnd : (pre ++ v :: vs).Nodup := by rw [hps]; exact Finset.sort_nodup _ _
                rw [List.nodup_append] at hnd
                have hnd2 := (List.nodup_cons.mp hnd.2.1).1
                exact fun heq => hnd2 (heq ▸ hw)
              have hw_er : w ∈ nb.erase v := Finset.mem_erase.mpr ⟨hne_wv, hwnb⟩
              have hsplitW : insert s(a, r₂) (Ev v ∪ E₂) ∪ (nb.erase v).biUnion Ev =
                  Ev w ∪ (insert s(a, r₂) (Ev v ∪ E₂) ∪ ((nb.erase v).erase w).biUnion Ev) := by
                have hbi : (nb.erase v).biUnion Ev = Ev w ∪ ((nb.erase v).erase w).biUnion Ev := by
                  conv_lhs => rw [← Finset.insert_erase hw_er]
                  rw [Finset.biUnion_insert]
                rw [hbi, Finset.union_left_comm]
              have hdisjW : Disjoint (Sv w) ((Sv v ∪ S₂) ∪ ((nb.erase v).erase w).biUnion Sv) := by
                refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hpw hwnb hv hne_wv, ?_⟩, ?_⟩
                · have hsub : Sv w ⊆ S₁ := fun z hz => Finset.mem_of_mem_erase (by rw [hS]; exact Finset.mem_biUnion.mpr ⟨w, hwnb, hz⟩)
                  exact Disjoint.mono_left hsub hdisj
                · rw [Finset.disjoint_biUnion_right]; intro u hu
                  exact hpw hwnb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)) (Ne.symm (Finset.ne_of_mem_erase hu))
              rw [hsplitW, hsub_disj (Ev w) _ (Sv w) _ (isTreeOn_edges_subset (htr w hwnb).1)
                (fun e he x hx => by
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion] at he
                  rcases he with ((rfl | h1 | h2) | ⟨u, hu, heu⟩)
                  · simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr₂)
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (isTreeOn_edges_subset (htr v hv).1 e h1 x hx))
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (isTreeOn_edges_subset hT₂ e h2 x hx))
                  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, isTreeOn_edges_subset (htr u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1 e heu x hx⟩))
                hdisjW N w (htr w hwnb).2]
              have hcard_w : (Sv w).card ≤ N := (Finset.card_le_univ _).trans (by simp)
              exact evalGraphAux_fuel_irrel (Sv w).card (Sv w) (Ev w) (htr w hwnb).1 le_rfl w (htr w hwnb).2 N (N + 1)
                hcard_w (by omega)
      simpa using hgl_eq [] nbList rfl

/-- Unrooted tree sum `unrootedRaw : MagmaN N → (Finset (Sym2 (Fin N)) →₀ ℝ)`. -/
noncomputable def unrootedRaw {N : ℕ} : MagmaN N → (Finset (Sym2 (Fin N)) →₀ ℝ)
  | .leaf _ => Finsupp.single ∅ 1
  | .mul u v =>
    (unrootedRaw u).sum fun E₁ c₁ =>
      (unrootedRaw v).sum fun E₂ c₂ =>
        ∑ a ∈ (ComMagma.leavesRaw u).toFinset, ∑ b ∈ (ComMagma.leavesRaw v).toFinset,
          Finsupp.single (insert s(a, b) (E₁ ∪ E₂)) (c₁ * c₂)

lemma unrootedRaw_comRel {N : ℕ} {a b : MagmaN N} (h : ComRel N a b) :
    unrootedRaw a = unrootedRaw b := by
  induction h with
  | comm u v =>
    simp only [unrootedRaw, Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₂ _ => Finset.sum_congr rfl fun E₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Sym2.eq_swap, Finset.union_comm, mul_comm]
  | congL v _ ih =>
    simp only [unrootedRaw, ih, ComMagma.leavesRaw_comRel ‹_›]
  | congR u _ ih =>
    simp only [unrootedRaw, ih, ComMagma.leavesRaw_comRel ‹_›]

noncomputable def unrooted {N : ℕ} : ComMagma N → (Finset (Sym2 (Fin N)) →₀ ℝ) :=
  Quot.lift unrootedRaw (fun _ _ h => unrootedRaw_comRel h)

lemma unrootedRaw_isTreeOn {N : ℕ} (m : MagmaN N) (hnd : (ComMagma.leavesRaw m).Nodup) :
    ∀ E ∈ (unrootedRaw m).support, IsTreeOn (ComMagma.leavesRaw m).toFinset E := by
  induction m with
  | leaf i =>
    intro E hE
    simp only [unrootedRaw] at hE
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hE)
    subst this; simpa [ComMagma.leavesRaw] using IsTreeOn.leaf i
  | mul u v ihu ihv =>
    simp only [ComMagma.leavesRaw, Multiset.nodup_add] at hnd
    rcases hnd with ⟨hndu, hndv, hdisj⟩
    have hdisjF : Disjoint (ComMagma.leavesRaw u).toFinset (ComMagma.leavesRaw v).toFinset := by
      rw [Finset.disjoint_left]; intro x hx hy
      exact Multiset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mp hx) (Multiset.mem_toFinset.mp hy)
    intro E hE
    by_contra hnot
    have h0 : unrootedRaw (.mul u v) E = 0 := by
      simp only [unrootedRaw, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun E₁ hE₁ => Finset.sum_eq_zero fun E₂ hE₂ =>
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      refine Finsupp.single_eq_of_ne fun heq => hnot ?_
      rw [heq, ComMagma.leavesRaw, Multiset.toFinset_add]
      exact IsTreeOn.glue (ihu hndu E₁ hE₁) (ihv hndv E₂ hE₂) hdisjF ha hb
    exact Finsupp.mem_support_iff.mp hE h0

/-- Evaluating `unrootedRaw m` summed over all roots `r ∈ leaves m` via `evalGraphAux (N + 1)` gives `embComMagRaw m`! -/
lemma evalGraph_unrootedRaw {N : ℕ} (m : MagmaN N) (hnd : (ComMagma.leavesRaw m).Nodup) :
    (unrootedRaw m).sum (fun E c => ∑ r ∈ (ComMagma.leavesRaw m).toFinset, c • evalGraphAux (N + 1) E r) =
    embComMagRaw m := by
  induction m with
  | leaf i =>
    simp [unrootedRaw, ComMagma.leavesRaw, evalGraphAux, bPlus_nil, embComMagRaw]
  | mul u v ihu ihv =>
    simp only [ComMagma.leavesRaw, Multiset.nodup_add] at hnd
    rcases hnd with ⟨hndu, hndv, hdisj⟩
    have hdisjF : Disjoint (ComMagma.leavesRaw u).toFinset (ComMagma.leavesRaw v).toFinset := by
      rw [Finset.disjoint_left]; intro x hx hy
      exact Multiset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mp hx) (Multiset.mem_toFinset.mp hy)
    set Su := (ComMagma.leavesRaw u).toFinset
    set Sv := (ComMagma.leavesRaw v).toFinset
    have hlinear : ∀ (f : Finset (Sym2 (Fin N)) →₀ ℝ),
        f.sum (fun E c => ∑ r ∈ Su ∪ Sv, c • evalGraphAux (N + 1) E r) =
        Finsupp.linearCombination ℝ (fun E => ∑ r ∈ Su ∪ Sv, evalGraphAux (N + 1) E r) f := fun f => by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    rw [show ComMagma.leavesRaw (.mul u v) = ComMagma.leavesRaw u + ComMagma.leavesRaw v from rfl,
      Multiset.toFinset_add, hlinear]
    simp only [unrootedRaw, Finsupp.sum, map_sum, Finsupp.linearCombination_single]
    have hsplit_r : ∀ E₁ ∈ (unrootedRaw u).support, ∀ E₂ ∈ (unrootedRaw v).support,
        ∑ a ∈ Su, ∑ b ∈ Sv, (unrootedRaw u E₁ * unrootedRaw v E₂) •
          ∑ r ∈ Su ∪ Sv, evalGraphAux (N + 1) (insert s(a, b) (E₁ ∪ E₂)) r =
        lhdN (∑ r ∈ Su, unrootedRaw u E₁ • evalGraphAux (N + 1) E₁ r)
             (∑ r ∈ Sv, unrootedRaw v E₂ • evalGraphAux (N + 1) E₂ r) +
        lhdN (∑ r ∈ Sv, unrootedRaw v E₂ • evalGraphAux (N + 1) E₂ r)
             (∑ r ∈ Su, unrootedRaw u E₁ • evalGraphAux (N + 1) E₁ r) := by
      intro E₁ hE₁ E₂ hE₂
      have hT₁ := unrootedRaw_isTreeOn u hndu E₁ hE₁
      have hT₂ := unrootedRaw_isTreeOn v hndv E₂ hE₂
      simp only [Finset.sum_union hdisjF, smul_add, Finset.sum_add_distrib]
      congr 1
      · -- r ∈ Su
        trans ∑ r ∈ Su, ∑ b ∈ Sv, (unrootedRaw u E₁ * unrootedRaw v E₂) •
            ∑ a ∈ Su, evalGraphAux (N + 1) (insert s(a, b) (E₁ ∪ E₂)) r
        · simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
          exact Finset.sum_comm
        · simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun r hr => ?_
          rw [← Finset.smul_sum, evalGraphAux_graft Su.card Su Sv E₁ E₂ hT₁ hT₂ hdisjF le_rfl r hr b hb, mul_smul, smul_comm]
      · -- r ∈ Sv
        trans ∑ r ∈ Sv, ∑ a ∈ Su, (unrootedRaw v E₂ * unrootedRaw u E₁) •
            ∑ b ∈ Sv, evalGraphAux (N + 1) (insert s(b, a) (E₂ ∪ E₁)) r
        · simp_rw [Finset.smul_sum]
          refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm (unrootedRaw u E₁), Sym2.eq_swap, Finset.union_comm E₁ E₂]
        · simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun r hr => ?_
          rw [← Finset.smul_sum, evalGraphAux_graft Sv.card Sv Su E₂ E₁ hT₂ hT₁ hdisjF.symm le_rfl r hr a ha, mul_smul, smul_comm]
    rw [Finset.sum_congr rfl fun E₁ hE₁ => Finset.sum_congr rfl fun E₂ hE₂ => hsplit_r E₁ hE₁ E₂ hE₂]
    simp only [Finset.sum_add_distrib]
    have hsum1 : ∑ E₁ ∈ (unrootedRaw u).support, ∑ E₂ ∈ (unrootedRaw v).support,
        lhdN (∑ r ∈ Su, unrootedRaw u E₁ • evalGraphAux (N + 1) E₁ r)
             (∑ r ∈ Sv, unrootedRaw v E₂ • evalGraphAux (N + 1) E₂ r) =
        lhdN (embComMagRaw u) (embComMagRaw v) := by
      rw [← ihu hndu, ← ihv hndv, Finsupp.sum, Finsupp.sum, map_sum lhdN, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun E₁ _ => (map_sum (lhdN _) _ _).symm
    have hsum2 : ∑ E₁ ∈ (unrootedRaw u).support, ∑ E₂ ∈ (unrootedRaw v).support,
        lhdN (∑ r ∈ Sv, unrootedRaw v E₂ • evalGraphAux (N + 1) E₂ r)
             (∑ r ∈ Su, unrootedRaw u E₁ • evalGraphAux (N + 1) E₁ r) =
        lhdN (embComMagRaw v) (embComMagRaw u) := by
      rw [← ihu hndu, ← ihv hndv, Finsupp.sum, Finsupp.sum, map_sum lhdN, LinearMap.sum_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun E₂ _ => (map_sum (lhdN _) _ _).symm
    rw [hsum1, hsum2]; rfl

/-- **Key Degree-0 Injectivity**: `unrooted` is linearly independent on multilinear `ComMagma N`! -/
theorem unrooted_multilin_inj {N : ℕ} (hN : 1 ≤ N) (c : ComMagma N →₀ ℝ)
    (hc_ml : ∀ u ∈ c.support, ComMagma.leaves u = Finset.univ.val)
    (hzero : c.sum (fun u r => r • unrooted u) = 0) : c = 0 := by
  apply embComMag_multilin_inj hN c hc_ml
  let ev : (Finset (Sym2 (Fin N)) →₀ ℝ) →ₗ[ℝ] DendN N :=
    Finsupp.linearCombination ℝ (fun E => ∑ r : Fin N, evalGraphAux (N + 1) E r)
  have hev0 : ev (c.sum (fun u r => r • unrooted u)) = 0 := by rw [hzero, map_zero]
  rw [← hev0]
  simp only [Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  have hq : Quot.mk (ComRel N) u.out = u := Quot.out_eq u
  have hnd : (ComMagma.leavesRaw u.out).Nodup := by
    have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
      conv_rhs => rw [← hq]
      rfl
    rw [h1, hc_ml u hu]; exact Finset.univ.nodup
  have hset : (ComMagma.leavesRaw u.out).toFinset = Finset.univ := by
    have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
      conv_rhs => rw [← hq]
      rfl
    rw [h1, hc_ml u hu]; simp
  have hu_eq : unrooted u = unrootedRaw u.out := by
    conv_lhs => rw [← hq]
    rfl
  have hemb_eq : embComMag u = embComMagRaw u.out := by
    conv_lhs => rw [← hq]
    rfl
  rw [hu_eq, hemb_eq, ← evalGraph_unrootedRaw u.out hnd, hset]
  simp only [ev, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]





/-! Part 2: Dynkin-Specht-Wever injectivity `FreeLieAlgebra ℝ α → FreeAlgebra ℝ α` -/

local instance freeAlgLieRing {α : Type*} : LieRing (FreeAlgebra ℝ α) := LieRing.ofAssociativeRing
local instance freeAlgLieAlgebra {α : Type*} : LieAlgebra ℝ (FreeAlgebra ℝ α) := LieAlgebra.ofAssociativeAlgebra
local instance endLieRing {V : Type*} [AddCommGroup V] [Module ℝ V] : LieRing (Module.End ℝ V) := LieRing.ofAssociativeRing
local instance endLieAlgebra {V : Type*} [AddCommGroup V] [Module ℝ V] : LieAlgebra ℝ (Module.End ℝ V) := LieAlgebra.ofAssociativeAlgebra

section Dynkin

variable {α : Type*}

noncomputable def faEquiv {α : Type*} : FreeAlgebra ℝ α ≃ₐ[ℝ] MonoidAlgebra ℝ (FreeMonoid α) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℝ) (X := α)

lemma faEquiv_ι (a : α) :
    faEquiv (FreeAlgebra.ι ℝ a) = MonoidAlgebra.single (FreeMonoid.of a) (1 : ℝ) := by
  change (FreeAlgebra.lift ℝ fun x : α => MonoidAlgebra.of ℝ (FreeMonoid α) (FreeMonoid.of x))
    (FreeAlgebra.ι ℝ a) = _
  rw [FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]

lemma faEquiv_one :
    faEquiv (1 : FreeAlgebra ℝ α) = MonoidAlgebra.single (1 : FreeMonoid α) (1 : ℝ) := by
  rw [map_one, MonoidAlgebra.one_def]

/-- Canonical Lie algebra homomorphism `FreeLieAlgebra ℝ α → FreeAlgebra ℝ α`. -/
noncomputable def toFA : FreeLieAlgebra ℝ α →ₗ⁅ℝ⁆ FreeAlgebra ℝ α :=
  FreeLieAlgebra.lift ℝ (FreeAlgebra.ι ℝ)

/-- Right adjoint action of a word `l : List α` on `FreeLieAlgebra ℝ α`. -/
noncomputable def ract (x : FreeLieAlgebra ℝ α) : List α → FreeLieAlgebra ℝ α
  | [] => x
  | a :: l => ract ⁅x, FreeLieAlgebra.of ℝ a⁆ l

lemma ract_append (x : FreeLieAlgebra ℝ α) (l₁ l₂ : List α) :
    ract x (l₁ ++ l₂) = ract (ract x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons a l₁ ih => simp [ract, ih]

lemma ract_add (x y : FreeLieAlgebra ℝ α) (l : List α) :
    ract (x + y) l = ract x l + ract y l := by
  induction l generalizing x y with
  | nil => rfl
  | cons a l ih => simp [ract, ih]

lemma ract_smul (c : ℝ) (x : FreeLieAlgebra ℝ α) (l : List α) :
    ract (c • x) l = c • ract x l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [ract, ih]

lemma ract_zero (l : List α) : ract (0 : FreeLieAlgebra ℝ α) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ract, ih]

/-- Lift `ract x` linearly to `FreeAlgebra ℝ α` via `MonoidAlgebra ℝ (FreeMonoid α)`. -/
noncomputable def ractFA (x : FreeLieAlgebra ℝ α) : FreeAlgebra ℝ α →ₗ[ℝ] FreeLieAlgebra ℝ α :=
  (Finsupp.linearCombination ℝ (fun w : FreeMonoid α => ract x (FreeMonoid.toList w))).comp
    ((MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap.comp faEquiv.toLinearMap)

lemma ractFA_one (x : FreeLieAlgebra ℝ α) : ractFA x 1 = x := by
  simp only [ractFA, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
    MonoidAlgebra.coeffLinearEquiv_apply, faEquiv_one, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, one_smul]
  rfl

lemma ractFA_ι (x : FreeLieAlgebra ℝ α) (a : α) :
    ractFA x (FreeAlgebra.ι ℝ a) = ⁅x, FreeLieAlgebra.of ℝ a⁆ := by
  simp only [ractFA, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
    MonoidAlgebra.coeffLinearEquiv_apply, faEquiv_ι, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, one_smul]
  rfl

lemma ractFA_mul (x : FreeLieAlgebra ℝ α) (u v : FreeAlgebra ℝ α) :
    ractFA x (u * v) = ractFA (ractFA x u) v := by
  induction u using FreeAlgebra.induction generalizing x v with
  | grade0 r =>
    have hsm : (algebraMap ℝ (FreeAlgebra ℝ α) r) * v = r • v := by rw [Algebra.smul_def]
    have hr : ractFA x (algebraMap ℝ (FreeAlgebra ℝ α) r) = r • x := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ractFA_one]
    rw [hsm, hr, map_smul]
    simp only [ractFA, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ract_smul, smul_comm]
  | grade1 a =>
    rw [ractFA_ι]
    have hmul : faEquiv (FreeAlgebra.ι ℝ a * v) =
        MonoidAlgebra.single (FreeMonoid.of a) (1 : ℝ) * faEquiv v := by
      rw [map_mul, faEquiv_ι]
    simp only [ractFA, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
      MonoidAlgebra.coeffLinearEquiv_apply, hmul]
    rw [← MonoidAlgebra.ofCoeff_coeff (faEquiv v)]
    generalize (faEquiv v).coeff = fv
    refine Finsupp.induction_linear fv ?_ ?_ ?_
    · change (Finsupp.linearCombination ℝ _) ((MonoidAlgebra.single (FreeMonoid.of a) (1 : ℝ) * 0).coeff) = _
      simp
    · intro f g hf hg
      have hof : MonoidAlgebra.ofCoeff (f + g) = MonoidAlgebra.ofCoeff f + MonoidAlgebra.ofCoeff g := rfl
      rw [hof, mul_add, MonoidAlgebra.coeff_add, map_add, map_add, hf, hg]
    · intro w c
      have hs : MonoidAlgebra.ofCoeff (Finsupp.single w c) = MonoidAlgebra.single w c := rfl
      rw [hs, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      rfl
  | add u₁ u₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, ih₁, ih₂]
    simp only [ractFA, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ract_add, smul_add]
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [mul_assoc, ih₁, ih₂, ih₁]

/-- Induction principle on `FreeLieAlgebra ℝ α`. -/
lemma freeLie_ind {p : FreeLieAlgebra ℝ α → Prop}
    (of : ∀ a, p (FreeLieAlgebra.of ℝ a))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : ℝ) x, p x → p (c • x))
    (bracket : ∀ x y, p x → p y → p ⁅x, y⁆)
    (x : FreeLieAlgebra ℝ α) : p x := by
  let S : LieSubalgebra ℝ (FreeLieAlgebra ℝ α) :=
    LieSubalgebra.lieSpan ℝ (FreeLieAlgebra ℝ α) (Set.range (FreeLieAlgebra.of ℝ))
  have hmem : x ∈ S := by
    let f : FreeLieAlgebra ℝ α →ₗ⁅ℝ⁆ S :=
      FreeLieAlgebra.lift ℝ (fun a => ⟨FreeLieAlgebra.of ℝ a, LieSubalgebra.subset_lieSpan ⟨a, rfl⟩⟩)
    have hcomp : S.incl.comp f = LieHom.id := by
      apply FreeLieAlgebra.hom_ext
      intro a; simp [f, S]
    have hx : (S.incl.comp f) x = x := by rw [hcomp]; rfl
    rw [← hx]; exact (f x).2
  exact LieSubalgebra.lieSpan_induction (R := ℝ) (L := FreeLieAlgebra ℝ α)
    (s := Set.range (FreeLieAlgebra.of ℝ)) (p := fun z _ => p z)
    (fun z hz => by rcases hz with ⟨a, rfl⟩; exact of a)
    zero (fun _ _ _ _ hx hy => add _ _ hx hy)
    (fun c _ _ hx => smul c _ hx)
    (fun _ _ _ _ hx hy => bracket _ _ hx hy) hmem

lemma toFA_of (a : α) : toFA (FreeLieAlgebra.of ℝ a) = FreeAlgebra.ι ℝ a := by
  exact FreeLieAlgebra.lift_of_apply (FreeAlgebra.ι ℝ) a

lemma toFA_bracket (x y : FreeLieAlgebra ℝ α) :
    toFA ⁅x, y⁆ = toFA x * toFA y - toFA y * toFA x := by
  exact LieHom.map_lie toFA x y

lemma ractFA_toFA (x y : FreeLieAlgebra ℝ α) : ractFA x (toFA y) = ⁅x, y⁆ := by
  induction y using freeLie_ind generalizing x with
  | of a => rw [toFA_of, ractFA_ι]
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | smul c y ih => simp [map_smul, ih]
  | bracket y₁ y₂ ih₁ ih₂ =>
    rw [toFA_bracket, map_sub, ractFA_mul, ractFA_mul, ih₁, ih₂, ih₂, ih₁]
    rw [leibniz_lie, ← lie_skew (x := y₁) (y := ⁅x, y₂⁆)]
    abel

/-- Dynkin bracketing map `FreeAlgebra ℝ α →ₗ[ℝ] FreeLieAlgebra ℝ α`. -/
noncomputable def dynkin : FreeAlgebra ℝ α →ₗ[ℝ] FreeLieAlgebra ℝ α :=
  (Finsupp.linearCombination ℝ (fun w : FreeMonoid α =>
    match FreeMonoid.toList w with
    | [] => (0 : FreeLieAlgebra ℝ α)
    | a :: l => ract (FreeLieAlgebra.of ℝ a) l)).comp
    ((MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap.comp faEquiv.toLinearMap)

lemma dynkin_ι (a : α) : dynkin (FreeAlgebra.ι ℝ a) = FreeLieAlgebra.of ℝ a := by
  simp only [dynkin, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
    MonoidAlgebra.coeffLinearEquiv_apply, faEquiv_ι, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, one_smul]
  rfl

lemma dynkin_mul_of_coeff_one_eq_zero {u : FreeAlgebra ℝ α}
    (hu : (faEquiv u).coeff 1 = 0)
    (v : FreeAlgebra ℝ α) :
    dynkin (u * v) = ractFA (dynkin u) v := by
  have hmul : faEquiv (u * v) = faEquiv u * faEquiv v := map_mul faEquiv u v
  set D : (FreeMonoid α →₀ ℝ) →ₗ[ℝ] FreeLieAlgebra ℝ α :=
    Finsupp.linearCombination ℝ (fun w : FreeMonoid α =>
      match FreeMonoid.toList w with
      | [] => (0 : FreeLieAlgebra ℝ α)
      | a :: l => ract (FreeLieAlgebra.of ℝ a) l)
  set R : FreeLieAlgebra ℝ α → (FreeMonoid α →₀ ℝ) →ₗ[ℝ] FreeLieAlgebra ℝ α :=
    fun x => Finsupp.linearCombination ℝ (fun w : FreeMonoid α => ract x (FreeMonoid.toList w))
  have hgen : ∀ f g : FreeMonoid α →₀ ℝ, f 1 = 0 →
      D (MonoidAlgebra.ofCoeff f * MonoidAlgebra.ofCoeff g).coeff = R (D f) g := by
    intro f g hf
    refine Finsupp.induction f ?_ ?_ hf
    · intro _
      change D ((0 : MonoidAlgebra ℝ (FreeMonoid α)) * _).coeff = R (D 0) g
      rw [zero_mul, MonoidAlgebra.coeff_zero, map_zero]
      simp only [R, Finsupp.linearCombination_apply, Finsupp.sum]
      exact (Finset.sum_eq_zero fun w _ => by simp [ract_zero]).symm
    · intro w₁ c₁ f' hw₁ hc₁ ihf hsum
      have hw₁_ne : w₁ ≠ 1 := by
        intro heq; subst heq
        have : (Finsupp.single (1 : FreeMonoid α) c₁ + f') 1 = c₁ := by
          simp [Finsupp.notMem_support_iff.mp hw₁]
        rw [hsum] at this; exact hc₁ this.symm
      have hf' : f' 1 = 0 := by
        have := hsum
        simp [Finsupp.single_eq_of_ne (Ne.symm hw₁_ne)] at this
        exact this
      have hof : MonoidAlgebra.ofCoeff (Finsupp.single w₁ c₁ + f') =
          MonoidAlgebra.single w₁ c₁ + MonoidAlgebra.ofCoeff f' := rfl
      rw [hof, add_mul, MonoidAlgebra.coeff_add, map_add, map_add, ihf hf']
      have hR_add : ∀ x y : FreeLieAlgebra ℝ α, R (x + y) g = R x g + R y g := by
        intro x y; simp only [R, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_; rw [ract_add, smul_add]
      rw [hR_add]; congr 1
      refine Finsupp.induction_linear g ?_ ?_ ?_
      · change D (_ * (0 : MonoidAlgebra ℝ (FreeMonoid α))).coeff = _
        simp
      · intro g₁ g₂ hg₁ hg₂
        have hofg : MonoidAlgebra.ofCoeff (g₁ + g₂) = MonoidAlgebra.ofCoeff g₁ + MonoidAlgebra.ofCoeff g₂ := rfl
        rw [hofg, mul_add, MonoidAlgebra.coeff_add, map_add, map_add, hg₁, hg₂]
      · intro w₂ c₂
        have hs2 : MonoidAlgebra.ofCoeff (Finsupp.single w₂ c₂) = MonoidAlgebra.single w₂ c₂ := rfl
        rw [hs2, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
        cases hl₁ : FreeMonoid.toList w₁ with
        | nil =>
          exfalso; apply hw₁_ne
          exact FreeMonoid.toList.injective hl₁
        | cons a l₁ =>
          have hmul_list : FreeMonoid.toList (w₁ * w₂) = a :: (l₁ ++ FreeMonoid.toList w₂) := by
            rw [FreeMonoid.toList_mul, hl₁]; rfl
          simp only [D, R, Finsupp.linearCombination_single, hl₁, hmul_list, ract_append, ract_smul, smul_smul]
          rw [mul_comm]
  have h := hgen (faEquiv u).coeff (faEquiv v).coeff hu
  rw [MonoidAlgebra.ofCoeff_coeff, MonoidAlgebra.ofCoeff_coeff, ← hmul] at h
  exact h

/-- Homogeneous length-`n` elements of `FreeLieAlgebra ℝ α`. -/
inductive IsHomogLen : ℕ → FreeLieAlgebra ℝ α → Prop
  | of (a : α) : IsHomogLen 1 (FreeLieAlgebra.of ℝ a)
  | zero (n : ℕ) : IsHomogLen n 0
  | add {n : ℕ} {x y} : IsHomogLen n x → IsHomogLen n y → IsHomogLen n (x + y)
  | smul {n : ℕ} (c : ℝ) {x} : IsHomogLen n x → IsHomogLen n (c • x)
  | bracket {n m : ℕ} {x y} : IsHomogLen n x → IsHomogLen m y → IsHomogLen (n + m) ⁅x, y⁆

lemma toFA_homogLen_support [DecidableEq α] {n : ℕ} {x : FreeLieAlgebra ℝ α} (hx : IsHomogLen n x) :
    ∀ w ∈ (faEquiv (toFA x)).coeff.support,
      (FreeMonoid.toList w).length = n := by
  classical
  induction hx with
  | of a =>
    intro w hw
    rw [toFA_of, faEquiv_ι, MonoidAlgebra.coeff_single] at hw
    have hw' := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hw'; simp
  | zero n => intro w hw; simp at hw
  | add _ _ ih₁ ih₂ =>
    intro w hw
    rw [map_add, map_add, MonoidAlgebra.coeff_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact ih₁ w h
    · exact ih₂ w h
  | smul c _ ih =>
    intro w hw
    rw [map_smul, map_smul, MonoidAlgebra.coeff_smul] at hw
    exact ih w (Finsupp.support_smul hw)
  | bracket _ _ ih₁ ih₂ =>
    intro w hw
    rw [toFA_bracket, map_sub, map_mul, map_mul, MonoidAlgebra.coeff_sub] at hw
    rcases Finset.mem_union.mp (Finsupp.support_sub hw) with h | h
    · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ h)
      rw [FreeMonoid.toList_mul, List.length_append, ih₁ w₁ hw₁, ih₂ w₂ hw₂]
    · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ h)
      rw [FreeMonoid.toList_mul, List.length_append, ih₂ w₁ hw₁, ih₁ w₂ hw₂, add_comm]

lemma isHomogLen_zero_eq_zero {x : FreeLieAlgebra ℝ α} (hx : IsHomogLen 0 x) : x = 0 := by
  suffices ∀ n y, IsHomogLen n y → n = 0 → y = 0 from this 0 x hx rfl
  intro n y h
  induction h with
  | of a => intro hn; omega
  | zero _ => intro _; rfl
  | add _ _ ih₁ ih₂ => intro hn; rw [ih₁ hn, ih₂ hn, add_zero]
  | smul c _ ih => intro hn; rw [ih hn, smul_zero]
  | @bracket n m _ _ _ _ ih₁ ih₂ =>
    intro hn
    rw [ih₁ (by omega), zero_lie]

lemma dynkin_toFA_homogLen [DecidableEq α] {n : ℕ} {x : FreeLieAlgebra ℝ α} (hx : IsHomogLen n x) :
    dynkin (toFA x) = (n : ℝ) • x := by
  induction hx with
  | of a => rw [toFA_of, dynkin_ι]; simp
  | zero n => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, smul_add]
  | smul c _ ih => rw [map_smul, map_smul, ih, smul_comm]
  | @bracket n m x y hx hy ihx ihy =>
    by_cases hn : n = 0
    · subst hn; rw [isHomogLen_zero_eq_zero hx]; simp
    by_cases hm : m = 0
    · subst hm; rw [isHomogLen_zero_eq_zero hy]; simp
    have h1x : (faEquiv (toFA x)).coeff 1 = 0 := by
      by_contra hne
      have := toFA_homogLen_support hx 1 (Finsupp.mem_support_iff.mpr hne)
      simp at this; exact hn this.symm
    have h1y : (faEquiv (toFA y)).coeff 1 = 0 := by
      by_contra hne
      have := toFA_homogLen_support hy 1 (Finsupp.mem_support_iff.mpr hne)
      simp at this; exact hm this.symm
    rw [toFA_bracket, map_sub, dynkin_mul_of_coeff_one_eq_zero h1x, dynkin_mul_of_coeff_one_eq_zero h1y,
      ihx, ihy, ractFA_toFA, ractFA_toFA, smul_lie, smul_lie,
      show ⁅y, x⁆ = -⁅x, y⁆ from by rw [← lie_skew],
      smul_neg, sub_neg_eq_add, Nat.cast_add, add_smul]

lemma exists_homogLen_decomp (x : FreeLieAlgebra ℝ α) :
    ∃ f : ℕ →₀ FreeLieAlgebra ℝ α, (∀ n, IsHomogLen n (f n)) ∧ x = f.sum (fun _ v => v) := by
  induction x using freeLie_ind with
  | of a =>
    refine ⟨Finsupp.single 1 (FreeLieAlgebra.of ℝ a), fun n => ?_, by simp⟩
    by_cases h : n = 1
    · subst h; simpa using IsHomogLen.of a
    · simp [Finsupp.single_eq_of_ne h, IsHomogLen.zero]
  | zero => exact ⟨0, fun n => IsHomogLen.zero n, by simp⟩
  | add x y ihx ihy =>
    obtain ⟨fx, hfx, rfl⟩ := ihx
    obtain ⟨fy, hfy, rfl⟩ := ihy
    refine ⟨fx + fy, fun n => IsHomogLen.add (hfx n) (hfy n), ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  | smul c x ih =>
    obtain ⟨fx, hfx, rfl⟩ := ih
    refine ⟨c • fx, fun n => IsHomogLen.smul c (hfx n), ?_⟩
    rw [Finsupp.sum_smul_index' (fun _ => rfl), ← Finsupp.smul_sum]
  | bracket x y ihx ihy =>
    obtain ⟨fx, hfx, rfl⟩ := ihx
    obtain ⟨fy, hfy, rfl⟩ := ihy
    refine ⟨fx.sum fun n vx => fy.sum fun m vy => Finsupp.single (n + m) ⁅vx, vy⁆, ?_, ?_⟩
    · intro k
      simp only [Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_induction _ (fun z => IsHomogLen k z) (fun _ _ => IsHomogLen.add) (IsHomogLen.zero k) ?_
      intro n _
      refine Finset.sum_induction _ (fun z => IsHomogLen k z) (fun _ _ => IsHomogLen.add) (IsHomogLen.zero k) ?_
      intro m _
      by_cases h : n + m = k
      · subst h; simpa using IsHomogLen.bracket (hfx n) (hfy m)
      · simp [Finsupp.single_eq_of_ne (Ne.symm h), IsHomogLen.zero]
    · have hlin : ∀ s : Finset ℕ, ∀ g : ℕ → (ℕ →₀ FreeLieAlgebra ℝ α),
          (∑ i ∈ s, g i).sum (fun _ v => v) = ∑ i ∈ s, (g i).sum (fun _ v => v) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih, Finset.sum_cons]
      have h1 : (fx.sum fun n vx => fy.sum fun m vy => Finsupp.single (n + m) ⁅vx, vy⁆).sum (fun _ v => v) =
          ∑ n ∈ fx.support, ∑ m ∈ fy.support, ⁅fx n, fy m⁆ := by
        change (∑ n ∈ fx.support, ∑ m ∈ fy.support, Finsupp.single (n + m) ⁅fx n, fy m⁆).sum (fun _ v => v) = _
        rw [hlin]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hlin]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp
      rw [h1, Finsupp.sum, Finsupp.sum, sum_lie]
      refine Finset.sum_congr rfl fun n _ => lie_sum _ _ _

/-- **Dynkin-Specht-Wever theorem**: `FreeLieAlgebra ℝ α → FreeAlgebra ℝ α` is injective! -/
theorem toFA_injective : Function.Injective (@toFA α) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, hf, rfl⟩ := exists_homogLen_decomp x
  have he : (faEquiv (toFA (f.sum fun _ v => v))).coeff = 0 := by rw [hx, map_zero, MonoidAlgebra.coeff_zero]
  have hfn : ∀ n, f n = 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; exact isHomogLen_zero_eq_zero (hf 0)
    have htoFA_n : toFA (f n) = 0 := by
      apply faEquiv.injective
      apply MonoidAlgebra.coeff_injective
      rw [map_zero, MonoidAlgebra.coeff_zero]
      ext w
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hlen : (FreeMonoid.toList w).length = n
      · have hsum : (faEquiv (toFA (f.sum fun _ v => v))).coeff w = 0 := by rw [he]; rfl
        simp only [Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hsum
        rw [Finset.sum_eq_single n] at hsum
        · exact hsum
        · intro m _ hm
          by_contra hne
          have := toFA_homogLen_support (hf m) w (Finsupp.mem_support_iff.mpr hne)
          exact hm (this.symm.trans hlen)
        · intro hn_not
          have : f n = 0 := Finsupp.notMem_support_iff.mp hn_not
          rw [this, map_zero, map_zero, MonoidAlgebra.coeff_zero]; rfl
      · by_contra hne
        exact hlen (toFA_homogLen_support (hf n) w (Finsupp.mem_support_iff.mpr hne))
    have hdyn := dynkin_toFA_homogLen (hf n)
    rw [htoFA_n, map_zero] at hdyn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact (smul_eq_zero.mp hdyn.symm).resolve_left hnr
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun n _ => hfn n

end Dynkin


/-- Generators of `L_P(A, B_0, ..., B_{N-1})`: `none = A`, `some i = B_i`. -/
abbrev GenN (N : ℕ) : Type := Option (Fin N)
abbrev FreeLN (N : ℕ) : Type := FreeLieAlgebra ℝ (GenN N)

/-- Generators of the positive-degree free Lie algebra `L(A, [X_N, A])`. -/
abbrev GenPos (N : ℕ) : Type := Option (ComMagma N)
abbrev LPos (N : ℕ) : Type := FreeLieAlgebra ℝ (GenPos N)

/-- The PBW module `U_space N = span (List (GenPos N) × Multiset (ComMagma N))`. -/
abbrev USpace (N : ℕ) : Type := (List (GenPos N) × Multiset (ComMagma N)) →₀ ℝ

/-- Left-multiplication operator `ρ_pos s (w, m) = (s :: w, m)`. -/
noncomputable def rhoPos {N : ℕ} (s : GenPos N) : USpace N →ₗ[ℝ] USpace N :=
  mapDomainL (fun p => (s :: p.1, p.2))

/-- Recursive action `ρ_zero u` on a basis pair `(w, m)`. -/
noncomputable def rhoZeroBasis {N : ℕ} (u : ComMagma N) :
    List (GenPos N) → Multiset (ComMagma N) → USpace N
  | [], m => Finsupp.single ([], u ::ₘ m) 1
  | none :: w', m => rhoPos none (rhoZeroBasis u w' m) + Finsupp.single (some u :: w', m) 1
  | some v :: w', m => rhoPos (some v) (rhoZeroBasis u w' m) + rhoZeroBasis (ComMagma.mul u v) w' m

noncomputable def rhoZero {N : ℕ} (u : ComMagma N) : USpace N →ₗ[ℝ] USpace N :=
  Finsupp.linearCombination ℝ (fun p => rhoZeroBasis u p.1 p.2)

lemma rhoZero_single {N : ℕ} (u : ComMagma N) (w : List (GenPos N)) (m : Multiset (ComMagma N)) :
    rhoZero u (Finsupp.single (w, m) 1) = rhoZeroBasis u w m := by
  simp [rhoZero]

lemma rhoPos_single {N : ℕ} (s : GenPos N) (w : List (GenPos N)) (m : Multiset (ComMagma N)) :
    rhoPos s (Finsupp.single (w, m) 1) = Finsupp.single (s :: w, m) 1 := by
  simp [rhoPos, mapDomainL_single]

/-- Key commutator relations of `rhoZero` and `rhoPos`:
1. `[rhoZero u, rhoPos none] = rhoPos (some u)`
2. `[rhoZero u, rhoPos (some v)] = rhoZero (u * v)`
3. `[rhoZero u, rhoZero v] = 0`! -/
lemma rhoZero_comm_rhoPos_none {N : ℕ} (u : ComMagma N) :
    rhoZero u ∘ₗ rhoPos none - rhoPos none ∘ₗ rhoZero u = rhoPos (some u) := by
  apply Finsupp.lhom_ext'
  intro ⟨w, m⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, rhoPos_single,
    rhoZero_single, rhoZeroBasis]
  abel

lemma rhoZero_comm_rhoPos_some {N : ℕ} (u v : ComMagma N) :
    rhoZero u ∘ₗ rhoPos (some v) - rhoPos (some v) ∘ₗ rhoZero u = rhoZero (ComMagma.mul u v) := by
  apply Finsupp.lhom_ext'
  intro ⟨w, m⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, rhoPos_single,
    rhoZero_single, rhoZeroBasis]
  abel

lemma rhoZero_comm {N : ℕ} (u v : ComMagma N) :
    rhoZero u ∘ₗ rhoZero v = rhoZero v ∘ₗ rhoZero u := by
  suffices ∀ w : List (GenPos N), ∀ u v : ComMagma N, ∀ m : Multiset (ComMagma N),
      rhoZero u (rhoZeroBasis v w m) = rhoZero v (rhoZeroBasis u w m) by
    apply Finsupp.lhom_ext'
    intro ⟨w, m⟩
    apply LinearMap.ext_ring
    simpa [LinearMap.comp_apply, rhoZero_single] using this w u v m
  intro w
  induction w with
  | nil =>
    intro u v m
    simp [rhoZeroBasis, rhoZero_single, Multiset.cons_swap]
  | cons s w' ih =>
    intro u v m
    have hcomp_none : ∀ (x : ComMagma N) (z : USpace N),
        rhoZero x (rhoPos none z) = rhoPos none (rhoZero x z) + rhoPos (some x) z := by
      intro x z
      have h := LinearMap.congr_fun (rhoZero_comm_rhoPos_none x) z
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
      rw [add_comm]; exact eq_add_of_sub_eq h
    have hcomp_some : ∀ (x y : ComMagma N) (z : USpace N),
        rhoZero x (rhoPos (some y) z) = rhoPos (some y) (rhoZero x z) + rhoZero (ComMagma.mul x y) z := by
      intro x y z
      have h := LinearMap.congr_fun (rhoZero_comm_rhoPos_some x y) z
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
      rw [add_comm]; exact eq_add_of_sub_eq h
    cases s with
    | none =>
      simp only [rhoZeroBasis, map_add, hcomp_none, rhoZero_single]
      rw [ih u v m, ComMagma.mul_comm u v]
      abel
    | some z =>
      simp only [rhoZeroBasis, map_add, hcomp_some]
      rw [ih u v m, ih (ComMagma.mul u z) v m, ih u (ComMagma.mul v z) m]
      abel


-- Continuation of part_alg2.lean: toEndN, classPIdealN, Theorem 1, and Degree Reduction Lemmas 4.1 & 4.2!
-- To be appended to part_alg2.lean (after importing Dynkin toFA_injective and freeLie_ind).

/-! Degree grading on `FreeLN N`, `classPIdealN N`, `toEndN`, and Degree Reduction -/

section ClassPN

/-- `ℤ`-degree grading on `FreeLN N`: `A` (`none`) has degree `2`, `B_i` (`some i`) has degree `0`. -/
inductive IsHomogDegN (N : ℕ) : ℤ → FreeLN N → Prop
  | A : IsHomogDegN N 2 (FreeLieAlgebra.of ℝ (none : GenN N))
  | B (i : Fin N) : IsHomogDegN N 0 (FreeLieAlgebra.of ℝ (some i : GenN N))
  | zero (n : ℤ) : IsHomogDegN N n 0
  | add {n : ℤ} {x y : FreeLN N} : IsHomogDegN N n x → IsHomogDegN N n y → IsHomogDegN N n (x + y)
  | smul {n : ℤ} (c : ℝ) {x : FreeLN N} : IsHomogDegN N n x → IsHomogDegN N n (c • x)
  | bracket {n m : ℤ} {x y : FreeLN N} :
      IsHomogDegN N n x → IsHomogDegN N m y → IsHomogDegN N (n + m - 1) ⁅x, y⁆

/-- Defining ideal of `L_P(A, B_0, ..., B_{N-1})`. -/
noncomputable def classPIdealN (N : ℕ) : LieIdeal ℝ (FreeLN N) :=
  LieSubmodule.lieSpan ℝ (FreeLN N)
    {z : FreeLN N | ∃ x y : FreeLN N, IsHomogDegN N 0 x ∧ IsHomogDegN N 0 y ∧ z = ⁅x, y⁆}

/-- Embed `ComMagma N` into `FreeLN N`: `leaf i ↦ B_i`, `u * v ↦ ⁅v, ⁅u, A⁆⁆`. -/
noncomputable def embedXRaw {N : ℕ} : MagmaN N → FreeLN N
  | .leaf i => FreeLieAlgebra.of ℝ (some i)
  | .mul u v => ⁅embedXRaw v, ⁅embedXRaw u, FreeLieAlgebra.of ℝ none⁆⁆

lemma embedXRaw_homog {N : ℕ} (u : MagmaN N) : IsHomogDegN N 0 (embedXRaw u) := by
  induction u with
  | leaf i => exact .B i
  | mul u v ihu ihv =>
    have h1 : IsHomogDegN N 1 ⁅embedXRaw u, FreeLieAlgebra.of ℝ none⁆ := by
      simpa using IsHomogDegN.bracket ihu IsHomogDegN.A
    change IsHomogDegN N 0 ⁅embedXRaw v, ⁅embedXRaw u, FreeLieAlgebra.of ℝ none⁆⁆
    simpa using IsHomogDegN.bracket ihv h1

lemma embedXRaw_comRel {N : ℕ} {a b : MagmaN N} (h : ComRel N a b) :
    embedXRaw a - embedXRaw b ∈ classPIdealN N := by
  induction h with
  | comm u v =>
    -- ⁅v, ⁅u, A⁆⁆ - ⁅u, ⁅v, A⁆⁆ = ⁅⁅v, u⁆, A⁆ ∈ classPIdealN N!
    have hjac : ⁅embedXRaw v, ⁅embedXRaw u, FreeLieAlgebra.of ℝ (none : GenN N)⁆⁆ -
        ⁅embedXRaw u, ⁅embedXRaw v, FreeLieAlgebra.of ℝ none⁆⁆ =
        ⁅⁅embedXRaw v, embedXRaw u⁆, FreeLieAlgebra.of ℝ none⁆ := by
      rw [leibniz_lie]; abel
    rw [embedXRaw, embedXRaw, hjac]
    have h0 : ⁅embedXRaw v, embedXRaw u⁆ ∈ classPIdealN N :=
      LieSubmodule.subset_lieSpan ⟨embedXRaw v, embedXRaw u, embedXRaw_homog v, embedXRaw_homog u, rfl⟩
    rw [← lie_skew]
    exact (classPIdealN N).neg_mem ((classPIdealN N).lie_mem h0)
  | @congL a b v _ ih =>
    have h1 : embedXRaw (.mul a v) - embedXRaw (.mul b v) =
        ⁅embedXRaw v, ⁅embedXRaw a - embedXRaw b, FreeLieAlgebra.of ℝ (none : GenN N)⁆⁆ := by
      simp [embedXRaw, sub_lie, lie_sub]
    rw [h1]
    have h2 : ⁅embedXRaw a - embedXRaw b, FreeLieAlgebra.of ℝ (none : GenN N)⁆ ∈ classPIdealN N := by
      rw [← lie_skew]; exact (classPIdealN N).neg_mem ((classPIdealN N).lie_mem ih)
    exact (classPIdealN N).lie_mem h2
  | @congR u a b _ ih =>
    have h1 : embedXRaw (.mul u a) - embedXRaw (.mul u b) =
        ⁅embedXRaw a - embedXRaw b, ⁅embedXRaw u, FreeLieAlgebra.of ℝ (none : GenN N)⁆⁆ := by
      simp [embedXRaw, sub_lie]
    rw [h1, ← lie_skew]
    exact (classPIdealN N).neg_mem ((classPIdealN N).lie_mem ih)

/-- Choose a representative `ComMagma N → FreeLN N` via `Quot.out`!
Notice `embedX (u * v) - ⁅embedX v, ⁅embedX u, A⁆⁆ ∈ classPIdealN N`! -/
noncomputable def embedX {N : ℕ} (u : ComMagma N) : FreeLN N := embedXRaw u.out

lemma embedX_homog {N : ℕ} (u : ComMagma N) : IsHomogDegN N 0 (embedX u) :=
  embedXRaw_homog u.out

lemma embedX_eq_mod_ideal {N : ℕ} {a b : MagmaN N} (h : Quot.mk (ComRel N) a = Quot.mk (ComRel N) b) :
    embedXRaw a - embedXRaw b ∈ classPIdealN N := by
  have hrel : Relation.EqvGen (ComRel N) a b := Quot.eq.mp h
  clear h
  induction hrel with
  | rel _ _ hr => exact embedXRaw_comRel hr
  | refl _ => simp
  | symm _ _ _ ih => simpa [neg_sub] using (classPIdealN N).neg_mem ih
  | trans x y z _ _ ih1 ih2 =>
    have : embedXRaw x - embedXRaw z = (embedXRaw x - embedXRaw y) + (embedXRaw y - embedXRaw z) := by abel
    rw [this]; exact (classPIdealN N).add_mem ih1 ih2

lemma embedX_leaf_mod {N : ℕ} (i : Fin N) :
    embedX (ComMagma.leaf i) - FreeLieAlgebra.of ℝ (some i) ∈ classPIdealN N :=
  embedX_eq_mod_ideal (Quot.out_eq _)

lemma embedX_mul_mod {N : ℕ} (u v : ComMagma N) :
    embedX (ComMagma.mul u v) - ⁅embedX v, ⁅embedX u, FreeLieAlgebra.of ℝ (none : GenN N)⁆⁆ ∈ classPIdealN N := by
  have hq : Quot.mk (ComRel N) (ComMagma.mul u v).out = Quot.mk (ComRel N) (.mul u.out v.out) := by
    rw [Quot.out_eq]
    have hu : Quot.mk (ComRel N) u.out = u := Quot.out_eq u
    have hv : Quot.mk (ComRel N) v.out = v := Quot.out_eq v
    conv_lhs => rw [← hu, ← hv]
    rfl
  exact embedX_eq_mod_ideal hq

/-- Embed `LPos N = L(A, [X_N, A])` into `FreeLN N`. -/
noncomputable def embedL {N : ℕ} : LPos N →ₗ⁅ℝ⁆ FreeLN N :=
  FreeLieAlgebra.lift ℝ fun
    | none => FreeLieAlgebra.of ℝ none
    | some u => ⁅embedX u, FreeLieAlgebra.of ℝ none⁆

/-- The PBW Lie algebra homomorphism `toEndN : FreeLN N →ₗ⁅ℝ⁆ Module.End ℝ (USpace N)`. -/
noncomputable def toEndN (N : ℕ) : FreeLN N →ₗ⁅ℝ⁆ Module.End ℝ (USpace N) :=
  FreeLieAlgebra.lift ℝ fun
    | none => rhoPos none
    | some i => rhoZero (ComMagma.leaf i)

/-- Left multiplication by a `FreeAlgebra ℝ (GenPos N)` element on `USpace N`. -/
noncomputable def leftMulU {N : ℕ} : FreeAlgebra ℝ (GenPos N) →ₐ[ℝ] Module.End ℝ (USpace N) :=
  FreeAlgebra.lift ℝ (fun s => rhoPos s)

lemma toEndN_embedXRaw {N : ℕ} (u : MagmaN N) :
    toEndN N (embedXRaw u) = rhoZero (Quot.mk (ComRel N) u) := by
  induction u with
  | leaf i => simp [embedXRaw, toEndN, ComMagma.leaf]
  | mul u v ihu ihv =>
    simp only [embedXRaw, LieHom.map_lie, ihu, ihv]
    have hA : toEndN N (FreeLieAlgebra.of ℝ (none : GenN N)) = rhoPos none := by simp [toEndN]
    rw [hA]
    change rhoZero _ ∘ₗ (rhoZero _ ∘ₗ rhoPos none - rhoPos none ∘ₗ rhoZero _) -
        (rhoZero _ ∘ₗ rhoPos none - rhoPos none ∘ₗ rhoZero _) ∘ₗ rhoZero _ = _
    rw [rhoZero_comm_rhoPos_none, rhoZero_comm_rhoPos_some, ComMagma.mul_comm]
    rfl

lemma toEndN_embedX {N : ℕ} (u : ComMagma N) :
    toEndN N (embedX u) = rhoZero u := by
  rw [embedX, toEndN_embedXRaw, Quot.out_eq]

lemma toEndN_embedL {N : ℕ} (L : LPos N) :
    toEndN N (embedL L) = leftMulU (toFA L) := by
  -- Both sides are Lie algebra homs from `LPos N` to `Module.End ℝ (USpace N)`!
  -- Check on generators `none` and `some u`!
  let f₁ : LPos N →ₗ⁅ℝ⁆ Module.End ℝ (USpace N) := (toEndN N).comp embedL
  let f₂ : LPos N →ₗ⁅ℝ⁆ Module.End ℝ (USpace N) :=
    { toLinearMap := leftMulU.toLinearMap.comp toFA.toLinearMap
      map_lie' := fun {x y} => by
        change leftMulU (toFA ⁅x, y⁆) = leftMulU (toFA x) * leftMulU (toFA y) - leftMulU (toFA y) * leftMulU (toFA x)
        rw [toFA_bracket, map_sub, map_mul, map_mul] }
  suffices f₁ = f₂ from congrArg (fun g => g L) this
  apply FreeLieAlgebra.hom_ext
  intro s
  cases s with
  | none =>
    change toEndN N (embedL (FreeLieAlgebra.of ℝ none)) = leftMulU (toFA (FreeLieAlgebra.of ℝ none))
    rw [embedL, FreeLieAlgebra.lift_of_apply, toEndN, FreeLieAlgebra.lift_of_apply, toFA_of, leftMulU, FreeAlgebra.lift_ι_apply]
  | some u =>
    change toEndN N (embedL (FreeLieAlgebra.of ℝ (some u))) = leftMulU (toFA (FreeLieAlgebra.of ℝ (some u)))
    rw [embedL, FreeLieAlgebra.lift_of_apply, LieHom.map_lie, toEndN_embedX, toFA_of, leftMulU, FreeAlgebra.lift_ι_apply]
    have hA : toEndN N (FreeLieAlgebra.of ℝ (none : GenN N)) = rhoPos none := by simp [toEndN]
    rw [hA]
    exact rhoZero_comm_rhoPos_none u

end ClassPN


-- Continuation of part_alg3.lean:
-- 1. Spanning mod classPIdealN (5-line proof!)
-- 2. uDeg shift & classPIdealN N ≤ (toEndN N).ker
-- 3. mem_classPIdealN_iff : x ∈ classPIdealN N ↔ toEndN N x = 0
-- 4. Degree Reduction Lemmas 4.1 (m ≥ 2) & 4.2 (m = 1)!

section DecompAndReduction

open Classical

private lemma finsupp_sum_smul_add {α V : Type*} [AddCommGroup V] [Module ℝ V] (f : α → V) (c₁ c₂ : α →₀ ℝ) :
    (c₁ + c₂).sum (fun v r => r • f v) = c₁.sum (fun v r => r • f v) + c₂.sum (fun v r => r • f v) :=
  Finsupp.sum_add_index' (fun v => zero_smul ℝ (f v)) (fun v r₁ r₂ => add_smul r₁ r₂ (f v))

private lemma finsupp_sum_smul_smul {α V : Type*} [AddCommGroup V] [Module ℝ V] (f : α → V) (a : ℝ) (c : α →₀ ℝ) :
    (a • c).sum (fun v r => r • f v) = a • c.sum (fun v r => r • f v) := by
  rw [Finsupp.sum_smul_index' (h := fun v r => r • f v) (fun v => zero_smul ℝ (f v))]
  simp only [Finsupp.sum, Finset.smul_sum, smul_smul, smul_eq_mul]

private lemma finsupp_sum_smul_sub {α V : Type*} [AddCommGroup V] [Module ℝ V] (f : α → V) (c₁ c₂ : α →₀ ℝ) :
    (c₁ - c₂).sum (fun v r => r • f v) = c₁.sum (fun v r => r • f v) - c₂.sum (fun v r => r • f v) :=
  Finsupp.sum_sub_index (fun v r₁ r₂ => sub_smul r₁ r₂ (f v))

private lemma rhoZero_sum_add {N : ℕ} (c₁ c₂ : ComMagma N →₀ ℝ) :
    (c₁ + c₂).sum (fun v r => r • rhoZero v) =
    c₁.sum (fun v r => r • rhoZero v) + c₂.sum (fun v r => r • rhoZero v) :=
  Finsupp.sum_add_index' (fun v => zero_smul ℝ (rhoZero v)) (fun v r₁ r₂ => add_smul r₁ r₂ (rhoZero v))

private lemma rhoZero_sum_smul {N : ℕ} (a : ℝ) (c : ComMagma N →₀ ℝ) :
    (a • c).sum (fun v r => r • rhoZero v) = a • c.sum (fun v r => r • rhoZero v) := by
  rw [Finsupp.sum_smul_index' (h := fun v r => r • rhoZero v) (fun v => zero_smul ℝ (rhoZero v))]
  simp only [Finsupp.sum, Finset.smul_sum, smul_smul, smul_eq_mul]

private lemma rhoZero_sum_sub {N : ℕ} (c₁ c₂ : ComMagma N →₀ ℝ) :
    (c₁ - c₂).sum (fun v r => r • rhoZero v) =
    c₁.sum (fun v r => r • rhoZero v) - c₂.sum (fun v r => r • rhoZero v) := by
  have h := rhoZero_sum_add (c₁ - c₂) c₂
  rw [sub_add_cancel] at h
  apply LinearMap.ext
  intro z
  ext p
  have hz := congrArg (fun f : USpace N →ₗ[ℝ] USpace N => f z p) h
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Finsupp.add_apply, Finsupp.sub_apply] at hz ⊢
  linarith

private lemma end_lie_def {V : Type*} [AddCommGroup V] [Module ℝ V] (f g : Module.End ℝ V) :
    ⁅f, g⁆ = f * g - g * f := rfl

private lemma end_lie_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V) :
    ⁅f, (0 : Module.End ℝ V)⁆ = 0 := by rw [end_lie_def]; simp

private lemma end_zero_lie {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V) :
    ⁅(0 : Module.End ℝ V), f⁆ = 0 := by rw [end_lie_def]; simp

private lemma end_lie_add {V : Type*} [AddCommGroup V] [Module ℝ V] (f g h : Module.End ℝ V) :
    ⁅f, g + h⁆ = ⁅f, g⁆ + ⁅f, h⁆ := by rw [end_lie_def, end_lie_def, end_lie_def, mul_add, add_mul]; abel

private lemma end_add_lie {V : Type*} [AddCommGroup V] [Module ℝ V] (f g h : Module.End ℝ V) :
    ⁅f + g, h⁆ = ⁅f, h⁆ + ⁅g, h⁆ := by rw [end_lie_def, end_lie_def, end_lie_def, mul_add, add_mul]; abel

private lemma end_lie_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ) (f g : Module.End ℝ V) :
    ⁅f, c • g⁆ = c • ⁅f, g⁆ := by rw [end_lie_def, end_lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma end_smul_lie {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ) (f g : Module.End ℝ V) :
    ⁅c • f, g⁆ = c • ⁅f, g⁆ := by rw [end_lie_def, end_lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma end_sum_lie {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι) (f : ι → Module.End ℝ V) (g : Module.End ℝ V) :
    ⁅∑ i ∈ s, f i, g⁆ = ∑ i ∈ s, ⁅f i, g⁆ := by
  simp [end_lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma end_lie_sum {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι) (f : Module.End ℝ V) (g : ι → Module.End ℝ V) :
    ⁅f, ∑ i ∈ s, g i⁆ = ∑ i ∈ s, ⁅f, g i⁆ := by
  simp [end_lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma end_lie_skew {V : Type*} [AddCommGroup V] [Module ℝ V] (f g : Module.End ℝ V) :
    ⁅f, g⁆ = -⁅g, f⁆ := by rw [end_lie_def, end_lie_def, neg_sub]

private lemma end_leibniz_lie {V : Type*} [AddCommGroup V] [Module ℝ V] (f g h : Module.End ℝ V) :
    ⁅f, ⁅g, h⁆⁆ = ⁅⁅f, g⁆, h⁆ + ⁅g, ⁅f, h⁆⁆ := by
  simp only [end_lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-- Every element of `FreeLN N` decomposes modulo `classPIdealN N` as `∑ c_u • embedX u + embedL L`! -/
lemma exists_decomp_mod_ideal (N : ℕ) (x : FreeLN N) :
    ∃ (c : ComMagma N →₀ ℝ) (L : LPos N),
      x - (c.sum (fun u r => r • embedX u) + embedL L) ∈ classPIdealN N := by
  -- Define the predicate P x := ∃ c L, x - (...) ∈ classPIdealN N!
  -- Show P is closed under of, zero, add, smul, bracket!
  -- Key sub-lemma: for any u : ComMagma N and L : LPos N, P ⁅embedX u, embedL L⁆!
  have hXL : ∀ L : LPos N, ∀ u : ComMagma N,
      ∃ (c : ComMagma N →₀ ℝ) (L' : LPos N),
        ⁅embedX u, embedL L⁆ - (c.sum (fun v r => r • embedX v) + embedL L') ∈ classPIdealN N := by
    intro L
    induction L using freeLie_ind with
    | of s =>
      intro u
      cases s with
      | none =>
        refine ⟨0, FreeLieAlgebra.of ℝ (some u), ?_⟩
        simp [embedL]
      | some v =>
        refine ⟨Finsupp.single (ComMagma.mul v u) 1, 0, ?_⟩
        simp only [Finsupp.sum_single_index, zero_smul, one_smul, map_zero, add_zero, embedL,
          FreeLieAlgebra.lift_of_apply]
        have h := embedX_mul_mod v u
        simpa [neg_sub] using (classPIdealN N).neg_mem h
    | zero => intro u; exact ⟨0, 0, by simp⟩
    | add L₁ L₂ ih₁ ih₂ =>
      intro u
      obtain ⟨c₁, M₁, h₁⟩ := ih₁ u
      obtain ⟨c₂, M₂, h₂⟩ := ih₂ u
      refine ⟨c₁ + c₂, M₁ + M₂, ?_⟩
      have heq : ⁅embedX u, embedL (L₁ + L₂)⁆ -
          ((c₁ + c₂).sum (fun v r => r • embedX v) + embedL (M₁ + M₂)) =
          (⁅embedX u, embedL L₁⁆ - (c₁.sum (fun v r => r • embedX v) + embedL M₁)) +
          (⁅embedX u, embedL L₂⁆ - (c₂.sum (fun v r => r • embedX v) + embedL M₂)) := by
        rw [map_add, map_add, lie_add, finsupp_sum_smul_add]
        abel
      rw [heq]; exact (classPIdealN N).add_mem h₁ h₂
    | smul a L ih =>
      intro u
      obtain ⟨c, M, h⟩ := ih u
      refine ⟨a • c, a • M, ?_⟩
      have heq : ⁅embedX u, embedL (a • L)⁆ -
          ((a • c).sum (fun v r => r • embedX v) + embedL (a • M)) =
          a • (⁅embedX u, embedL L⁆ - (c.sum (fun v r => r • embedX v) + embedL M)) := by
        rw [map_smul, map_smul, lie_smul, finsupp_sum_smul_smul, smul_sub, smul_add]
      rw [heq]; exact (classPIdealN N).smul_mem a h
    | bracket L₁ L₂ ih₁ ih₂ =>
      intro u
      -- Jacobi: ⁅embedX u, ⁅embedL L₁, embedL L₂⁆⁆ = ⁅⁅embedX u, embedL L₁⁆, embedL L₂⁆ + ⁅embedL L₁, ⁅embedX u, embedL L₂⁆⁆!
      have hXsum : ∀ (c : ComMagma N →₀ ℝ) (M : LPos N)
          (ihM : ∀ v : ComMagma N, ∃ (c' : ComMagma N →₀ ℝ) (M' : LPos N),
            ⁅embedX v, embedL M⁆ - (c'.sum (fun w r => r • embedX w) + embedL M') ∈ classPIdealN N),
          ∃ (c' : ComMagma N →₀ ℝ) (M' : LPos N), ⁅c.sum (fun v r => r • embedX v), embedL M⁆ -
            (c'.sum (fun w r => r • embedX w) + embedL M') ∈ classPIdealN N := by
        intro c M ihM
        refine Finsupp.induction_linear c ⟨0, 0, by simp⟩ ?_ ?_
        · intro c₁ c₂ ⟨d₁, N₁, hd₁⟩ ⟨d₂, N₂, hd₂⟩
          refine ⟨d₁ + d₂, N₁ + N₂, ?_⟩
          rw [finsupp_sum_smul_add, finsupp_sum_smul_add, add_lie, map_add]
          have : ⁅c₁.sum (fun v r => r • embedX v), embedL M⁆ + ⁅c₂.sum (fun v r => r • embedX v), embedL M⁆ -
              (d₁.sum (fun w r => r • embedX w) + d₂.sum (fun w r => r • embedX w) + (embedL N₁ + embedL N₂)) =
              (⁅c₁.sum (fun v r => r • embedX v), embedL M⁆ - (d₁.sum (fun w r => r • embedX w) + embedL N₁)) +
              (⁅c₂.sum (fun v r => r • embedX v), embedL M⁆ - (d₂.sum (fun w r => r • embedX w) + embedL N₂)) := by abel
          rw [this]; exact (classPIdealN N).add_mem hd₁ hd₂
        · intro v r
          obtain ⟨d, K, hd⟩ := ihM v
          refine ⟨r • d, r • K, ?_⟩
          simp only [Finsupp.sum_single_index, zero_smul, smul_lie, map_smul]
          have heq : r • ⁅embedX v, embedL M⁆ -
              ((r • d).sum (fun w s => s • embedX w) + r • embedL K) =
              r • (⁅embedX v, embedL M⁆ - (d.sum (fun w s => s • embedX w) + embedL K)) := by
            rw [finsupp_sum_smul_smul, smul_sub, smul_add]
          rw [heq]; exact (classPIdealN N).smul_mem r hd
      obtain ⟨c₁, M₁, h₁⟩ := ih₁ u
      obtain ⟨c₂, M₂, h₂⟩ := ih₂ u
      obtain ⟨d₁, K₁, hd₁⟩ := hXsum c₁ L₂ ih₂
      obtain ⟨d₂, K₂, hd₂⟩ := hXsum c₂ L₁ ih₁
      refine ⟨d₁ - d₂, K₁ + ⁅M₁, L₂⁆ - K₂ + ⁅L₁, M₂⁆, ?_⟩
      -- By Jacobi + ideal closure!
      have ht1 : ⁅⁅embedX u, embedL L₁⁆ - (c₁.sum (fun v r => r • embedX v) + embedL M₁), embedL L₂⁆ ∈ classPIdealN N := by
        rw [← lie_skew]; exact (classPIdealN N).neg_mem ((classPIdealN N).lie_mem h₁)
      have ht2 : ⁅embedL L₁, ⁅embedX u, embedL L₂⁆ - (c₂.sum (fun v r => r • embedX v) + embedL M₂)⁆ ∈ classPIdealN N :=
        (classPIdealN N).lie_mem h₂
      have hcomb := (classPIdealN N).add_mem ((classPIdealN N).add_mem ht1 ht2)
        ((classPIdealN N).sub_mem hd₁ hd₂)
      have heq : ⁅embedX u, embedL ⁅L₁, L₂⁆⁆ -
          ((d₁ - d₂).sum (fun v r => r • embedX v) + embedL (K₁ + ⁅M₁, L₂⁆ - K₂ + ⁅L₁, M₂⁆)) =
          (⁅⁅embedX u, embedL L₁⁆ - (c₁.sum (fun v r => r • embedX v) + embedL M₁), embedL L₂⁆ +
           ⁅embedL L₁, ⁅embedX u, embedL L₂⁆ - (c₂.sum (fun v r => r • embedX v) + embedL M₂)⁆) +
          ((⁅c₁.sum (fun v r => r • embedX v), embedL L₂⁆ - (d₁.sum (fun v r => r • embedX v) + embedL K₁)) -
           (⁅c₂.sum (fun v r => r • embedX v), embedL L₁⁆ - (d₂.sum (fun v r => r • embedX v) + embedL K₂))) := by
        rw [LieHom.map_lie, leibniz_lie]
        simp only [sub_lie, lie_sub, add_lie, lie_add, map_add, map_sub, LieHom.map_lie]
        rw [finsupp_sum_smul_sub]
        rw [← lie_skew (x := embedL L₁) (y := c₂.sum (fun v r => r • embedX v))]
        abel
      rw [heq]; exact hcomb
  -- Now main induction on x : FreeLN N!
  induction x using freeLie_ind with
  | of g =>
    cases g with
    | none => exact ⟨0, FreeLieAlgebra.of ℝ none, by simp [embedL]⟩
    | some i =>
      refine ⟨Finsupp.single (ComMagma.leaf i) 1, 0, ?_⟩
      simp only [Finsupp.sum_single_index, zero_smul, one_smul, map_zero, add_zero]
      simpa [neg_sub] using (classPIdealN N).neg_mem (embedX_leaf_mod i)
  | zero => exact ⟨0, 0, by simp⟩
  | add x y ihx ihy =>
    obtain ⟨cx, Lx, hx⟩ := ihx
    obtain ⟨cy, Ly, hy⟩ := ihy
    refine ⟨cx + cy, Lx + Ly, ?_⟩
    have : x + y - ((cx + cy).sum (fun u r => r • embedX u) + embedL (Lx + Ly)) =
        (x - (cx.sum (fun u r => r • embedX u) + embedL Lx)) +
        (y - (cy.sum (fun u r => r • embedX u) + embedL Ly)) := by
      rw [finsupp_sum_smul_add, map_add]; abel
    rw [this]; exact (classPIdealN N).add_mem hx hy
  | smul a x ih =>
    obtain ⟨cx, Lx, hx⟩ := ih
    refine ⟨a • cx, a • Lx, ?_⟩
    have : a • x - ((a • cx).sum (fun u r => r • embedX u) + embedL (a • Lx)) =
        a • (x - (cx.sum (fun u r => r • embedX u) + embedL Lx)) := by
      rw [finsupp_sum_smul_smul, map_smul, smul_sub, smul_add]
    rw [this]; exact (classPIdealN N).smul_mem a hx
  | bracket x y ihx ihy =>
    obtain ⟨cx, Lx, hx⟩ := ihx
    obtain ⟨cy, Ly, hy⟩ := ihy
    -- [x, y] ≡ [cx + Lx, cy + Ly] = [cx, cy] + [cx, Ly] - [cy, Lx] + [Lx, Ly]
    -- [cx, cy] ∈ classPIdealN N since both have degree 0!
    have hX0 : ∀ c : ComMagma N →₀ ℝ, IsHomogDegN N 0 (c.sum fun u r => r • embedX u) := by
      intro c; simp only [Finsupp.sum]
      exact Finset.sum_induction _ (fun z => IsHomogDegN N 0 z) (fun _ _ => IsHomogDegN.add)
        (IsHomogDegN.zero 0) (fun u _ => IsHomogDegN.smul _ (embedX_homog u))
    have hcc : ⁅cx.sum (fun u r => r • embedX u), cy.sum (fun u r => r • embedX u)⁆ ∈ classPIdealN N :=
      LieSubmodule.subset_lieSpan ⟨_, _, hX0 cx, hX0 cy, rfl⟩
    have hXsum : ∀ (c : ComMagma N →₀ ℝ) (M : LPos N),
        ∃ (c' : ComMagma N →₀ ℝ) (M' : LPos N), ⁅c.sum (fun v r => r • embedX v), embedL M⁆ -
          (c'.sum (fun w r => r • embedX w) + embedL M') ∈ classPIdealN N := by
      intro c M
      refine Finsupp.induction_linear c ⟨0, 0, by simp⟩ ?_ ?_
      · intro c₁ c₂ ⟨d₁, N₁, hd₁⟩ ⟨d₂, N₂, hd₂⟩
        refine ⟨d₁ + d₂, N₁ + N₂, ?_⟩
        rw [finsupp_sum_smul_add, finsupp_sum_smul_add, add_lie, map_add]
        have : ⁅c₁.sum (fun v r => r • embedX v), embedL M⁆ + ⁅c₂.sum (fun v r => r • embedX v), embedL M⁆ -
            (d₁.sum (fun w r => r • embedX w) + d₂.sum (fun w r => r • embedX w) + (embedL N₁ + embedL N₂)) =
            (⁅c₁.sum (fun v r => r • embedX v), embedL M⁆ - (d₁.sum (fun w r => r • embedX w) + embedL N₁)) +
            (⁅c₂.sum (fun v r => r • embedX v), embedL M⁆ - (d₂.sum (fun w r => r • embedX w) + embedL N₂)) := by abel
        rw [this]; exact (classPIdealN N).add_mem hd₁ hd₂
      · intro v r
        obtain ⟨d, K, hd⟩ := hXL M v
        refine ⟨r • d, r • K, ?_⟩
        simp only [Finsupp.sum_single_index, zero_smul, smul_lie, map_smul]
        have heq : r • ⁅embedX v, embedL M⁆ -
            ((r • d).sum (fun w s => s • embedX w) + r • embedL K) =
            r • (⁅embedX v, embedL M⁆ - (d.sum (fun w s => s • embedX w) + embedL K)) := by
          rw [finsupp_sum_smul_smul, smul_sub, smul_add]
        rw [heq]; exact (classPIdealN N).smul_mem r hd
    obtain ⟨d₁, K₁, hd₁⟩ := hXsum cx Ly
    obtain ⟨d₂, K₂, hd₂⟩ := hXsum cy Lx
    refine ⟨d₁ - d₂, K₁ - K₂ + ⁅Lx, Ly⁆, ?_⟩
    set Xx := cx.sum (fun u r => r • embedX u) + embedL Lx
    set Xy := cy.sum (fun u r => r • embedX u) + embedL Ly
    have hxy_mod : ⁅x, y⁆ - ⁅Xx, Xy⁆ ∈ classPIdealN N := by
      have : ⁅x, y⁆ - ⁅Xx, Xy⁆ = ⁅x - Xx, y⁆ + ⁅Xx, y - Xy⁆ := by
        simp only [sub_lie, lie_sub]; abel
      rw [this]
      refine (classPIdealN N).add_mem ?_ ((classPIdealN N).lie_mem hy)
      rw [← lie_skew]; exact (classPIdealN N).neg_mem ((classPIdealN N).lie_mem hx)
    have hcomb := (classPIdealN N).add_mem ((classPIdealN N).add_mem hxy_mod hcc)
      ((classPIdealN N).sub_mem hd₁ hd₂)
    have heq : ⁅x, y⁆ - ((d₁ - d₂).sum (fun u r => r • embedX u) + embedL (K₁ - K₂ + ⁅Lx, Ly⁆)) =
        (⁅x, y⁆ - ⁅Xx, Xy⁆) + ⁅cx.sum (fun u r => r • embedX u), cy.sum (fun u r => r • embedX u)⁆ +
        ((⁅cx.sum (fun u r => r • embedX u), embedL Ly⁆ - (d₁.sum (fun u r => r • embedX u) + embedL K₁)) -
         (⁅cy.sum (fun u r => r • embedX u), embedL Lx⁆ - (d₂.sum (fun u r => r • embedX u) + embedL K₂))) := by
      simp only [Xx, Xy, add_lie, lie_add, map_add, map_sub, LieHom.map_lie]
      rw [finsupp_sum_smul_sub]
      rw [← lie_skew (x := embedL Lx) (y := cy.sum (fun u r => r • embedX u))]
      abel
    rw [heq]; exact hcomb

/-- Degree of a basis pair `(w, m)` in `USpace N`: `count none w - m.card`. -/
noncomputable def uDeg {N : ℕ} (p : List (GenPos N) × Multiset (ComMagma N)) : ℤ :=
  (p.1.count none : ℤ) - (p.2.card : ℤ)

/-- An operator `f : Module.End ℝ (USpace N)` has `uDeg`-shift `k : ℤ`. -/
def HasUShift {N : ℕ} (k : ℤ) (f : Module.End ℝ (USpace N)) : Prop :=
  ∀ p : List (GenPos N) × Multiset (ComMagma N),
    ∀ q ∈ (f (Finsupp.single p 1)).support, uDeg q = uDeg p + k

lemma hasUShift_rhoPos_none (N : ℕ) : HasUShift (1 : ℤ) (rhoPos (N := N) none) := by
  intro ⟨w, m⟩ q hq
  rw [rhoPos_single] at hq
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
  subst this; simp [uDeg]; omega

lemma hasUShift_rhoPos_some {N : ℕ} (u : ComMagma N) : HasUShift (0 : ℤ) (rhoPos (some u)) := by
  intro ⟨w, m⟩ q hq
  rw [rhoPos_single] at hq
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
  subst this; simp [uDeg]

lemma hasUShift_rhoZero {N : ℕ} (u : ComMagma N) : HasUShift (-1 : ℤ) (rhoZero u) := by
  intro ⟨w, m⟩
  induction w generalizing u m with
  | nil =>
    intro q hq
    rw [rhoZero_single] at hq
    simp only [rhoZeroBasis] at hq
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
    subst this; simp [uDeg]; omega
  | cons s w' ih =>
    intro q hq
    rw [rhoZero_single] at hq
    cases s with
    | none =>
      simp only [rhoZeroBasis] at hq
      rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
      · obtain ⟨r, hr, rfl⟩ := mem_support_mapDomain h1
        have := ih u m r (by rwa [rhoZero_single])
        simp only [uDeg, List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] at this ⊢
        omega
      · have := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
        subst this
        simp only [uDeg, List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
          Nat.cast_add, Nat.cast_one, add_zero]
        omega
    | some v =>
      simp only [rhoZeroBasis] at hq
      rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
      · obtain ⟨r, hr, rfl⟩ := mem_support_mapDomain h1
        have := ih u m r (by rwa [rhoZero_single])
        simp only [uDeg, List.count_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte, add_zero] at this ⊢
        omega
      · have := ih (ComMagma.mul u v) m q (by rwa [rhoZero_single])
        simp only [uDeg, List.count_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte, add_zero] at this ⊢
        omega

lemma hasUShift_comp {N : ℕ} {k₁ k₂ : ℤ} {f g : Module.End ℝ (USpace N)}
    (hf : HasUShift k₁ f) (hg : HasUShift k₂ g) : HasUShift (k₁ + k₂) (f ∘ₗ g) := by
  intro p q hq
  rw [LinearMap.comp_apply] at hq
  have hmem : ∃ r ∈ (g (Finsupp.single p 1)).support, q ∈ (f (Finsupp.single r 1)).support := by
    by_contra hnone
    push Not at hnone
    have hzero : (f (g (Finsupp.single p 1))) q = 0 := by
      rw [← Finsupp.sum_single (g (Finsupp.single p 1))]
      simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hs : Finsupp.single r (g (Finsupp.single p 1) r) = (g (Finsupp.single p 1) r) • Finsupp.single r 1 := by
        simp [Finsupp.smul_single]
      rw [hs, map_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hnone r hr), smul_zero]
    exact Finsupp.mem_support_iff.mp hq hzero
  obtain ⟨r, hr, hqr⟩ := hmem
  rw [hf r q hqr, hg p r hr]; ring

lemma hasUShift_toEndN {N : ℕ} {n : ℤ} {x : FreeLN N} (hx : IsHomogDegN N n x) :
    HasUShift (n - 1) (toEndN N x) := by
  induction hx with
  | A => simpa [toEndN] using hasUShift_rhoPos_none N
  | B i => simpa [toEndN] using hasUShift_rhoZero (ComMagma.leaf i)
  | zero n => intro p q hq; simp at hq
  | add _ _ ih₁ ih₂ =>
    intro p q hq
    rw [map_add, LinearMap.add_apply] at hq
    rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
    · exact ih₁ p q h
    · exact ih₂ p q h
  | smul c _ ih =>
    intro p q hq
    rw [map_smul, LinearMap.smul_apply] at hq
    exact ih p q (Finsupp.support_smul hq)
  | @bracket n m x y _ _ ihx ihy =>
    intro p q hq
    rw [LieHom.map_lie] at hq
    change q ∈ ((toEndN N x ∘ₗ toEndN N y - toEndN N y ∘ₗ toEndN N x) (Finsupp.single p 1)).support at hq
    rw [LinearMap.sub_apply] at hq
    rcases Finset.mem_union.mp (Finsupp.support_sub hq) with h | h
    · have := hasUShift_comp ihx ihy p q h; omega
    · have := hasUShift_comp ihy ihx p q h; omega

/-- Action of `leftMulU (toFA L)` on vacuum `single ([], 0) 1` equals `∑ w, coeff w (toFA L) • single (w, 0) 1`! -/
lemma leftMulU_apply_vac {N : ℕ} (u : FreeAlgebra ℝ (GenPos N)) :
    leftMulU u (Finsupp.single ([], (0 : Multiset (ComMagma N))) 1) =
    Finsupp.mapDomain (fun w : FreeMonoid (GenPos N) => (FreeMonoid.toList w, (0 : Multiset (ComMagma N))))
      (faEquiv u).coeff := by
  -- Prove by FreeAlgebra.induction on u!
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, faEquiv_one,
      MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single]
    simp [Finsupp.smul_single]
  | grade1 s =>
    rw [faEquiv_ι, MonoidAlgebra.coeff_single]
    simp [leftMulU, rhoPos_single, Finsupp.mapDomain_single]
  | add u₁ u₂ ih₁ ih₂ =>
    simp [map_add, MonoidAlgebra.coeff_add, ih₁, ih₂, Finsupp.mapDomain_add]
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [map_mul, Module.End.mul_apply, ih₂, map_mul]
    -- Show leftMulU u₁ applied to mapDomain (·, 0) g equals mapDomain (·, 0) (faEquiv u₁ * ofCoeff g).coeff!
    have hmul : ∀ (v : FreeAlgebra ℝ (GenPos N)) (g : FreeMonoid (GenPos N) →₀ ℝ),
        leftMulU v (Finsupp.mapDomain (fun w : FreeMonoid (GenPos N) => (FreeMonoid.toList w, (0 : Multiset (ComMagma N)))) g) =
        Finsupp.mapDomain (fun w : FreeMonoid (GenPos N) => (FreeMonoid.toList w, (0 : Multiset (ComMagma N))))
          (faEquiv v * MonoidAlgebra.ofCoeff g).coeff := by
      intro v
      induction v using FreeAlgebra.induction with
      | grade0 r =>
        intro g
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one, smul_mul_assoc, one_mul,
          LinearMap.smul_apply, Module.End.one_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_ofCoeff,
          Finsupp.mapDomain_smul]
      | grade1 s =>
        intro g
        rw [faEquiv_ι]
        refine Finsupp.induction_linear g ?_ ?_ ?_
        · change leftMulU (FreeAlgebra.ι ℝ s) (Finsupp.mapDomain _ 0) =
            Finsupp.mapDomain _ (_ * (0 : MonoidAlgebra ℝ (FreeMonoid (GenPos N)))).coeff
          simp
        · intro a b ha hb
          have hof : MonoidAlgebra.ofCoeff (a + b) = MonoidAlgebra.ofCoeff a + MonoidAlgebra.ofCoeff b := rfl
          rw [Finsupp.mapDomain_add, map_add, hof, mul_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, ha, hb]
        · intro w c
          have hs : MonoidAlgebra.ofCoeff (Finsupp.single w c) = MonoidAlgebra.single w c := rfl
          rw [hs, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
            Finsupp.mapDomain_single, Finsupp.mapDomain_single,
            show Finsupp.single (FreeMonoid.toList w, (0 : Multiset (ComMagma N))) c =
              c • Finsupp.single (FreeMonoid.toList w, 0) 1 by simp [Finsupp.smul_single],
            map_smul]
          simp [leftMulU, rhoPos_single, Finsupp.smul_single]
      | add v₁ v₂ iv₁ iv₂ =>
        intro g
        rw [map_add, map_add, LinearMap.add_apply, add_mul, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, iv₁, iv₂]
      | mul v₁ v₂ iv₁ iv₂ =>
        intro g
        rw [map_mul, Module.End.mul_apply, map_mul, mul_assoc, iv₂, iv₁, MonoidAlgebra.ofCoeff_coeff]
    simpa [MonoidAlgebra.ofCoeff_coeff] using hmul u₁ (faEquiv u₂).coeff

end DecompAndReduction


-- Continuation of part_alg4.lean:
-- 1. classPIdealN N ≤ (toEndN N).ker (via PBW Lie subalgebra Sub of Module.End ℝ (USpace N)!)
-- 2. mem_classPIdealN_iff : x ∈ classPIdealN N ↔ toEndN N x = 0
-- 3. Lemma 4.1 (m ≥ 2 reduction) and Lemma 4.2 (m = 1 reduction)!

section Theorem1AndReduction

open Classical

/-- Every operator in the image of `toEndN N` decomposes as `∑ c_u • rhoZero u + leftMulU (toFA L)`. -/
lemma toEndN_mem_pbw (N : ℕ) (x : FreeLN N) :
    ∃ (c : ComMagma N →₀ ℝ) (L : LPos N),
      toEndN N x = c.sum (fun u r => r • rhoZero u) + leftMulU (toFA L) := by
  -- Prove by freeLie_ind on x, using our 3 exact commutator formulas!
  -- Key sub-lemma: `[rhoZero u, leftMulU (toFA L)]` is in PBW!
  have hXL : ∀ L : LPos N, ∀ u : ComMagma N,
      ∃ (c : ComMagma N →₀ ℝ) (M : LPos N),
        ⁅rhoZero u, leftMulU (toFA L)⁆ = c.sum (fun v r => r • rhoZero v) + leftMulU (toFA M) := by
    intro L
    induction L using freeLie_ind with
    | of s =>
      intro u
      cases s with
      | none =>
        refine ⟨0, FreeLieAlgebra.of ℝ (some u), ?_⟩
        simp only [Finsupp.sum_zero_index, zero_add, toFA_of, leftMulU, FreeAlgebra.lift_ι_apply]
        exact rhoZero_comm_rhoPos_none u
      | some v =>
        refine ⟨Finsupp.single (ComMagma.mul u v) 1, 0, ?_⟩
        simp only [Finsupp.sum_single_index, zero_smul, one_smul, map_zero, add_zero, toFA_of,
          leftMulU, FreeAlgebra.lift_ι_apply]
        exact rhoZero_comm_rhoPos_some u v
    | zero => intro u; exact ⟨0, 0, by simp [end_lie_zero]⟩
    | add L₁ L₂ ih₁ ih₂ =>
      intro u
      obtain ⟨c₁, M₁, h₁⟩ := ih₁ u
      obtain ⟨c₂, M₂, h₂⟩ := ih₂ u
      refine ⟨c₁ + c₂, M₁ + M₂, ?_⟩
      rw [map_add, map_add, end_lie_add, h₁, h₂, rhoZero_sum_add, map_add, map_add]
      abel
    | smul a L ih =>
      intro u
      obtain ⟨c, M, h⟩ := ih u
      refine ⟨a • c, a • M, ?_⟩
      rw [map_smul, map_smul, end_lie_smul, h, rhoZero_sum_smul, map_smul, map_smul, smul_add]
    | bracket L₁ L₂ ih₁ ih₂ =>
      intro u
      have hbr : ∀ A B : LPos N, leftMulU (toFA ⁅A, B⁆) = ⁅leftMulU (toFA A), leftMulU (toFA B)⁆ := by
        intro A B; rw [toFA_bracket, map_sub, map_mul, map_mul]; rfl
      have hXsum : ∀ (c : ComMagma N →₀ ℝ) (M : LPos N)
          (ihM : ∀ v : ComMagma N, ∃ (d : ComMagma N →₀ ℝ) (K : LPos N),
            ⁅rhoZero v, leftMulU (toFA M)⁆ = d.sum (fun w r => r • rhoZero w) + leftMulU (toFA K)),
          ∃ (d : ComMagma N →₀ ℝ) (K : LPos N), ⁅c.sum (fun v r => r • rhoZero v), leftMulU (toFA M)⁆ =
            d.sum (fun w r => r • rhoZero w) + leftMulU (toFA K) := by
        intro c M ihM
        refine Finsupp.induction_linear c ⟨0, 0, by simp only [Finsupp.sum_zero_index, map_zero, add_zero]; exact end_zero_lie _⟩ ?_ ?_
        · intro c₁ c₂ ⟨d₁, K₁, h1⟩ ⟨d₂, K₂, h2⟩
          refine ⟨d₁ + d₂, K₁ + K₂, ?_⟩
          rw [rhoZero_sum_add, rhoZero_sum_add, end_add_lie, h1, h2, map_add, map_add]; abel
        · intro v r
          obtain ⟨d, K, h⟩ := ihM v
          refine ⟨r • d, r • K, ?_⟩
          simp only [Finsupp.sum_single_index, zero_smul, end_smul_lie, h, map_smul, smul_add]
          rw [rhoZero_sum_smul]
      obtain ⟨c₁, M₁, h₁⟩ := ih₁ u
      obtain ⟨c₂, M₂, h₂⟩ := ih₂ u
      obtain ⟨d₁, K₁, hd₁⟩ := hXsum c₁ L₂ ih₂
      obtain ⟨d₂, K₂, hd₂⟩ := hXsum c₂ L₁ ih₁
      refine ⟨d₁ - d₂, K₁ + ⁅M₁, L₂⁆ - K₂ + ⁅L₁, M₂⁆, ?_⟩
      rw [hbr L₁ L₂, end_leibniz_lie, h₁, h₂, end_add_lie, end_lie_add, hd₁,
        end_lie_skew (leftMulU (toFA L₁)) (c₂.sum (fun v r => r • rhoZero v)), hd₂]
      simp only [map_add, map_sub, hbr]
      rw [rhoZero_sum_sub]
      abel
  have hcc : ∀ c₁ c₂ : ComMagma N →₀ ℝ,
      ⁅c₁.sum (fun u r => r • rhoZero u), c₂.sum (fun v s => s • rhoZero v)⁆ = 0 := by
    intro c₁ c₂
    simp only [Finsupp.sum, end_sum_lie, end_lie_sum, end_smul_lie, end_lie_smul]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_eq_zero fun u _ => ?_, smul_zero]
    have h0 : ⁅rhoZero u, rhoZero v⁆ = 0 := sub_eq_zero.mpr (rhoZero_comm u v)
    rw [h0, smul_zero]
  induction x using freeLie_ind with
  | of g =>
    cases g with
    | none => exact ⟨0, FreeLieAlgebra.of ℝ none, by simp [toEndN, toFA_of, leftMulU]⟩
    | some i => exact ⟨Finsupp.single (ComMagma.leaf i) 1, 0, by simp [toEndN]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y ihx ihy =>
    obtain ⟨cx, Lx, hx⟩ := ihx
    obtain ⟨cy, Ly, hy⟩ := ihy
    refine ⟨cx + cy, Lx + Ly, ?_⟩
    rw [map_add, hx, hy, rhoZero_sum_add, map_add, map_add]; abel
  | smul a x ih =>
    obtain ⟨cx, Lx, hx⟩ := ih
    refine ⟨a • cx, a • Lx, ?_⟩
    rw [map_smul, hx, rhoZero_sum_smul, map_smul, map_smul, smul_add]
  | bracket x y ihx ihy =>
    obtain ⟨cx, Lx, hx⟩ := ihx
    obtain ⟨cy, Ly, hy⟩ := ihy
    have hXsum : ∀ (c : ComMagma N →₀ ℝ) (M : LPos N),
        ∃ (d : ComMagma N →₀ ℝ) (K : LPos N), ⁅c.sum (fun v r => r • rhoZero v), leftMulU (toFA M)⁆ =
          d.sum (fun w r => r • rhoZero w) + leftMulU (toFA K) := by
      intro c M
      refine Finsupp.induction_linear c ⟨0, 0, by simp only [Finsupp.sum_zero_index, map_zero, add_zero]; exact end_zero_lie _⟩ ?_ ?_
      · intro c₁ c₂ ⟨d₁, K₁, h1⟩ ⟨d₂, K₂, h2⟩
        refine ⟨d₁ + d₂, K₁ + K₂, ?_⟩
        rw [rhoZero_sum_add, rhoZero_sum_add, end_add_lie, h1, h2, map_add, map_add]; abel
      · intro v r
        obtain ⟨d, K, h⟩ := hXL M v
        refine ⟨r • d, r • K, ?_⟩
        simp only [Finsupp.sum_single_index, zero_smul, end_smul_lie, h, map_smul, smul_add]
        rw [rhoZero_sum_smul]
    obtain ⟨d₁, K₁, hd₁⟩ := hXsum cx Ly
    obtain ⟨d₂, K₂, hd₂⟩ := hXsum cy Lx
    refine ⟨d₁ - d₂, K₁ - K₂ + ⁅Lx, Ly⁆, ?_⟩
    have hbr : leftMulU (toFA ⁅Lx, Ly⁆) = ⁅leftMulU (toFA Lx), leftMulU (toFA Ly)⁆ := by
      rw [toFA_bracket, map_sub, map_mul, map_mul]; rfl
    rw [LieHom.map_lie, hx, hy, end_add_lie, end_lie_add, end_lie_add, hcc, zero_add, hd₁,
      end_lie_skew (leftMulU (toFA Lx)) (cy.sum (fun u r => r • rhoZero u)), hd₂]
    simp only [map_add, map_sub, hbr]
    rw [rhoZero_sum_sub]
    abel

/-- Vacuum evaluation: `(∑ c_u • rhoZero u + leftMulU (toFA L)) (single ([], 0) 1)` uniquely determines `c` and `L`! -/
lemma pbw_vac_eq {N : ℕ} (c : ComMagma N →₀ ℝ) (L : LPos N) :
    (c.sum (fun u r => r • rhoZero u) + leftMulU (toFA L))
      (Finsupp.single ([], (0 : Multiset (ComMagma N))) 1) =
    c.sum (fun u r => Finsupp.single ([], ({u} : Multiset (ComMagma N))) r) +
    Finsupp.mapDomain (fun w : FreeMonoid (GenPos N) => (FreeMonoid.toList w, (0 : Multiset (ComMagma N))))
      (faEquiv (toFA L)).coeff := by
  rw [LinearMap.add_apply, leftMulU_apply_vac]
  congr 1
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, rhoZero_single,
    rhoZeroBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

lemma pbw_eq_zero_iff {N : ℕ} (c : ComMagma N →₀ ℝ) (L : LPos N) :
    c.sum (fun u r => r • rhoZero u) + leftMulU (toFA L) = 0 ↔ c = 0 ∧ L = 0 := by
  constructor
  · intro h
    have hvac := LinearMap.congr_fun h (Finsupp.single ([], (0 : Multiset (ComMagma N))) 1)
    rw [pbw_vac_eq, LinearMap.zero_apply] at hvac
    have hc : c = 0 := by
      ext u
      have hu := congrArg (fun f : USpace N => f ([], {u})) hvac
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hu
      have hL0 : Finsupp.mapDomain (fun w : FreeMonoid (GenPos N) => (FreeMonoid.toList w, (0 : Multiset (ComMagma N))))
          (faEquiv (toFA L)).coeff ([], {u}) = 0 := by
        by_contra hne
        obtain ⟨w, _, hw⟩ := mem_support_mapDomain (Finsupp.mem_support_iff.mpr hne)
        have := congrArg Prod.snd hw
        simp at this
      rw [hL0, add_zero] at hu
      simp only [Finsupp.sum, Finsupp.finsetSum_apply] at hu
      rw [Finset.sum_eq_single u] at hu
      · simpa using hu
      · intro v _ hv
        refine Finsupp.single_eq_of_ne ?_
        intro heq
        have := congrArg Prod.snd heq
        exact hv (Multiset.singleton_inj.mp this).symm
      · intro hu_not
        rw [Finsupp.notMem_support_iff.mp hu_not]; simp
    subst hc
    simp only [Finsupp.sum_zero_index, zero_add] at hvac
    have hL : L = 0 := by
      apply toFA_injective
      rw [map_zero]
      apply faEquiv.injective
      apply MonoidAlgebra.coeff_injective
      rw [map_zero, MonoidAlgebra.coeff_zero]
      ext w
      have hw := congrArg (fun f : USpace N => f (FreeMonoid.toList w, 0)) hvac
      have hinj : Function.Injective (fun w' : FreeMonoid (GenPos N) => (FreeMonoid.toList w', (0 : Multiset (ComMagma N)))) := by
        intro w₁ w₂ heq; exact FreeMonoid.toList.injective (congrArg Prod.fst heq)
      rw [Finsupp.mapDomain_apply hinj] at hw
      exact hw
    exact ⟨rfl, hL⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- If `x` has degree `0`, its PBW decomposition has `L = 0`, so `toEndN N x` is in `span(rhoZero)`! -/
lemma toEndN_homog_zero {N : ℕ} {x : FreeLN N} (hx : IsHomogDegN N 0 x) :
    ∃ c : ComMagma N →₀ ℝ, toEndN N x = c.sum (fun u r => r • rhoZero u) := by
  obtain ⟨c, L, hcl⟩ := toEndN_mem_pbw N x
  have hsh := hasUShift_toEndN hx
  have hL : L = 0 := by
    apply toFA_injective
    rw [map_zero]
    apply faEquiv.injective
    apply MonoidAlgebra.coeff_injective
    rw [map_zero, MonoidAlgebra.coeff_zero]
    ext w
    by_contra hne
    have hsupp : (FreeMonoid.toList w, (0 : Multiset (ComMagma N))) ∈
        ((toEndN N x) (Finsupp.single ([], (0 : Multiset (ComMagma N))) 1)).support := by
      rw [hcl, pbw_vac_eq, Finsupp.mem_support_iff, Finsupp.add_apply]
      have hc0 : (c.sum (fun u r => Finsupp.single ([], ({u} : Multiset (ComMagma N))) r)) (FreeMonoid.toList w, 0) = 0 := by
        simp only [Finsupp.sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne ?_
        intro heq; have := congrArg Prod.snd heq; simp at this
      rw [hc0, zero_add]
      have hinj : Function.Injective (fun w' : FreeMonoid (GenPos N) => (FreeMonoid.toList w', (0 : Multiset (ComMagma N)))) :=
        fun w₁ w₂ heq => FreeMonoid.toList.injective (congrArg Prod.fst heq)
      rw [Finsupp.mapDomain_apply hinj]
      exact hne
    have hdeg := hsh ([], 0) _ hsupp
    simp [uDeg] at hdeg
  subst hL
  exact ⟨c, by simpa using hcl⟩

/-- `classPIdealN N ≤ (toEndN N).ker`! -/
lemma classPIdealN_le_ker_toEndN (N : ℕ) : classPIdealN N ≤ (toEndN N).ker := by
  rw [classPIdealN, LieSubmodule.lieSpan_le]
  rintro z ⟨x, y, hx, hy, rfl⟩
  rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
  obtain ⟨cx, hcx⟩ := toEndN_homog_zero hx
  obtain ⟨cy, hcy⟩ := toEndN_homog_zero hy
  rw [hcx, hcy]
  simp only [Finsupp.sum, end_sum_lie, end_lie_sum, end_smul_lie, end_lie_smul]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finset.sum_eq_zero fun u _ => ?_, smul_zero]
  have h0 : ⁅rhoZero u, rhoZero v⁆ = 0 := sub_eq_zero.mpr (rhoZero_comm u v)
  rw [h0, smul_zero]

/-- **Theorem 1 characterization**: `x ∈ classPIdealN N ↔ toEndN N x = 0`! -/
theorem mem_classPIdealN_iff (N : ℕ) (x : FreeLN N) :
    x ∈ classPIdealN N ↔ toEndN N x = 0 := by
  constructor
  · intro hx; exact classPIdealN_le_ker_toEndN N hx
  · intro hx
    obtain ⟨c, L, hmod⟩ := exists_decomp_mod_ideal N x
    have hker : toEndN N (x - (c.sum (fun u r => r • embedX u) + embedL L)) = 0 :=
      classPIdealN_le_ker_toEndN N hmod
    rw [map_sub, hx, sub_eq_zero] at hker
    replace hker : toEndN N (c.sum (fun u r => r • embedX u) + embedL L) = 0 := hker.symm
    rw [map_add, toEndN_embedL] at hker
    have hsum : toEndN N (c.sum fun u r => r • embedX u) = c.sum fun u r => r • rhoZero u := by
      simp only [Finsupp.sum, map_sum, map_smul, toEndN_embedX]
    rw [hsum, pbw_eq_zero_iff] at hker
    rcases hker with ⟨rfl, rfl⟩
    simpa using hmod

/-- Inclusion `FreeLN N → FreeLN (N + 1)` via `Fin.castSucc`. -/
noncomputable def inclLN (N : ℕ) : FreeLN N →ₗ⁅ℝ⁆ FreeLN (N + 1) :=
  FreeLieAlgebra.lift ℝ fun
    | none => FreeLieAlgebra.of ℝ none
    | some i => FreeLieAlgebra.of ℝ (some i.castSucc)

/-- Inclusion `LPos N → LPos (N + 1)` via `ComMagma.map Fin.castSucc`. -/
noncomputable def inclLPos (N : ℕ) : LPos N →ₗ⁅ℝ⁆ LPos (N + 1) :=
  FreeLieAlgebra.lift ℝ fun
    | none => FreeLieAlgebra.of ℝ none
    | some u => FreeLieAlgebra.of ℝ (some (ComMagma.map Fin.castSucc u))

/-- Lift of `GenPos N → GenPos (N + 1)` to `FreeAlgebra`. -/
noncomputable def inclGenPos {N : ℕ} : GenPos N → GenPos (N + 1)
  | none => none
  | some u => some (ComMagma.map Fin.castSucc u)

lemma inclGenPos_injective {N : ℕ} : Function.Injective (inclGenPos (N := N)) := by
  intro a b h
  cases a <;> cases b <;> simp [inclGenPos] at h ⊢
  exact ComMagma.map_castSucc_injective h

/-- Degree-`m ≥ 1` element of `FreeLN N` has `c = 0` in PBW and every word in `toFA L` has `count none = m - 1`! -/
lemma toEndN_homog_pos {N : ℕ} {m : ℕ} (hm : 1 ≤ m) {x : FreeLN N} (hx : IsHomogDegN N (m : ℤ) x) :
    ∃ L : LPos N, toEndN N x = leftMulU (toFA L) ∧
      ∀ w ∈ (faEquiv (toFA L)).coeff.support,
        (FreeMonoid.toList w).count none = m - 1 ∧ FreeMonoid.toList w ≠ [] := by
  obtain ⟨c, L, hcl⟩ := toEndN_mem_pbw N x
  have hsh := hasUShift_toEndN hx
  have hc : c = 0 := by
    ext u
    by_contra hne
    have hsupp : ([], ({u} : Multiset (ComMagma N))) ∈
        ((toEndN N x) (Finsupp.single ([], (0 : Multiset (ComMagma N))) 1)).support := by
      rw [hcl, pbw_vac_eq, Finsupp.mem_support_iff, Finsupp.add_apply]
      have hL0 : Finsupp.mapDomain (fun w : FreeMonoid (GenPos N) => (FreeMonoid.toList w, (0 : Multiset (ComMagma N))))
          (faEquiv (toFA L)).coeff ([], {u}) = 0 := by
        by_contra hne'
        obtain ⟨w, _, hw⟩ := mem_support_mapDomain (Finsupp.mem_support_iff.mpr hne')
        have := congrArg Prod.snd hw; simp at this
      rw [hL0, add_zero]
      simp only [Finsupp.sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single u]
      · simpa using hne
      · intro v _ hv; exact Finsupp.single_eq_of_ne (fun heq => hv (Multiset.singleton_inj.mp (congrArg Prod.snd heq)).symm)
      · intro hu_not; exact absurd (Finsupp.notMem_support_iff.mp hu_not) hne
    have hdeg := hsh ([], 0) _ hsupp
    simp [uDeg] at hdeg
    omega
  subst hc
  simp only [Finsupp.sum_zero_index, zero_add] at hcl
  refine ⟨L, hcl, fun w hw => ?_⟩
  constructor
  · have hsupp : (FreeMonoid.toList w, (0 : Multiset (ComMagma N))) ∈
        ((toEndN N x) (Finsupp.single ([], (0 : Multiset (ComMagma N))) 1)).support := by
      rw [hcl, leftMulU_apply_vac, Finsupp.mem_support_iff]
      have hinj : Function.Injective (fun w' : FreeMonoid (GenPos N) => (FreeMonoid.toList w', (0 : Multiset (ComMagma N)))) :=
        fun w₁ w₂ heq => FreeMonoid.toList.injective (congrArg Prod.fst heq)
      rw [Finsupp.mapDomain_apply hinj]
      exact Finsupp.mem_support_iff.mp hw
    have hdeg := hsh ([], 0) _ hsupp
    simp [uDeg] at hdeg
    omega
  · intro hnil
    -- `toFA L` never has empty word `1` in its support!
    have h1 : w = 1 := FreeMonoid.toList.injective hnil
    subst h1
    obtain ⟨f, hf, hLf⟩ := exists_homogLen_decomp L
    -- Every nonzero homogeneous component of L has length ≥ 1!
    have h0 : (faEquiv (toFA L)).coeff 1 = 0 := by
      rw [hLf]
      simp only [Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = 0
      · subst hk; rw [isHomogLen_zero_eq_zero (hf 0), map_zero, map_zero, MonoidAlgebra.coeff_zero]; rfl
      · by_contra hne'
        have := toFA_homogLen_support (hf k) 1 (Finsupp.mem_support_iff.mpr hne')
        simp at this; exact hk this.symm
    exact Finsupp.mem_support_iff.mp hw h0

end Theorem1AndReduction


-- Continuation of part_alg5.lean: Lemma 4.1 (m ≥ 2 reduction) and Lemma 4.2 (m = 1 reduction)!

section DegreeReduction

open Classical

/-- Linear projection on `USpace (N + 1)` for Lemma 4.1 (m ≥ 2 reduction):
keeps pairs `(w, 0)` where every letter of `w` is either `none`, `some (map castSucc u)`, or
`some (leaf (Fin.last N))`, and sends `some (leaf (Fin.last N)) ↦ none` (mapping back to `List (GenPos N)`),
sending all other pairs `(w, m)` to `0`! -/
noncomputable def projLetter {N : ℕ} : GenPos (N + 1) → Option (GenPos N)
  | none => some none
  | some u =>
    if u = ComMagma.leaf (Fin.last N) then some none
    else if h : ∃ v : ComMagma N, ComMagma.map Fin.castSucc v = u then some (some h.choose)
    else none

lemma projLetter_none (N : ℕ) : projLetter (N := N) none = some none := rfl

lemma projLetter_last (N : ℕ) :
    projLetter (N := N) (some (ComMagma.leaf (Fin.last N))) = some none := by
  simp [projLetter]

lemma projLetter_cast {N : ℕ} (v : ComMagma N) :
    projLetter (N := N) (some (ComMagma.map Fin.castSucc v)) = some (some v) := by
  have hne : ComMagma.map Fin.castSucc v ≠ ComMagma.leaf (Fin.last N) := by
    intro h
    have hmem : Fin.last N ∈ ComMagma.leaves (ComMagma.map Fin.castSucc v) := by
      rw [h, ComMagma.leaves_leaf]; simp
    exact ComMagma.last_notMem_leaves_map v hmem
  have hex : ∃ w : ComMagma N, ComMagma.map Fin.castSucc w = ComMagma.map Fin.castSucc v := ⟨v, rfl⟩
  simp only [projLetter, hne, ↓reduceIte, hex, ↓reduceDIte]
  congr 2
  exact ComMagma.map_castSucc_injective hex.choose_spec

lemma projLetter_mul_last {N : ℕ} (u : ComMagma (N + 1)) (v : ComMagma (N + 1))
    (hu : Fin.last N ∈ ComMagma.leaves u) :
    projLetter (N := N) (some (ComMagma.mul u v)) = none := by
  have hne1 : ComMagma.mul u v ≠ ComMagma.leaf (Fin.last N) := ComMagma.mul_ne_leaf u v _
  have hne2 : ¬ ∃ w : ComMagma N, ComMagma.map Fin.castSucc w = ComMagma.mul u v := by
    rintro ⟨w, hw⟩
    have hmem : Fin.last N ∈ ComMagma.leaves (ComMagma.map Fin.castSucc w) := by
      rw [hw, ComMagma.leaves_mul]; simp [hu]
    exact ComMagma.last_notMem_leaves_map w hmem
  simp [projLetter, hne1, hne2]

noncomputable def projWord {N : ℕ} : List (GenPos (N + 1)) → Option (List (GenPos N))
  | [] => some []
  | s :: w =>
    match projLetter s, projWord w with
    | some s', some w' => some (s' :: w')
    | _, _ => none

/-- Projection `USpace (N + 1) →ₗ[ℝ] (List (GenPos N) →₀ ℝ)` for Lemma 4.1. -/
noncomputable def projDegGe2 (N : ℕ) : USpace (N + 1) →ₗ[ℝ] (List (GenPos N) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun p : List (GenPos (N + 1)) × Multiset (ComMagma (N + 1)) =>
    if p.2 = 0 then
      match projWord p.1 with
      | some w => Finsupp.single w 1
      | none => 0
    else 0

lemma projDegGe2_rhoPos_none {N : ℕ} (z : USpace (N + 1)) :
    projDegGe2 N (rhoPos none z) =
      Finsupp.mapDomain (none :: ·) (projDegGe2 N z) := by
  refine Finsupp.induction_linear z (by simp) (fun a b ha hb => by simp [map_add, ha, hb, Finsupp.mapDomain_add]) ?_
  intro ⟨w, m⟩ c
  rw [show Finsupp.single (w, m) c = c • Finsupp.single (w, m) 1 by simp [Finsupp.smul_single]]
  simp only [map_smul, rhoPos_single, projDegGe2, Finsupp.linearCombination_single, one_smul,
    Finsupp.mapDomain_smul]
  congr 1
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, projWord, projLetter_none]
    cases h : projWord w with
    | none => simp
    | some w' => simp [Finsupp.mapDomain_single]
  · simp [hm]

lemma projDegGe2_rhoPos_cast {N : ℕ} (v : ComMagma N) (z : USpace (N + 1)) :
    projDegGe2 N (rhoPos (some (ComMagma.map Fin.castSucc v)) z) =
      Finsupp.mapDomain (some v :: ·) (projDegGe2 N z) := by
  refine Finsupp.induction_linear z (by simp) (fun a b ha hb => by simp [map_add, ha, hb, Finsupp.mapDomain_add]) ?_
  intro ⟨w, m⟩ c
  rw [show Finsupp.single (w, m) c = c • Finsupp.single (w, m) 1 by simp [Finsupp.smul_single]]
  simp only [map_smul, rhoPos_single, projDegGe2, Finsupp.linearCombination_single, one_smul,
    Finsupp.mapDomain_smul]
  congr 1
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, projWord, projLetter_cast]
    cases h : projWord w with
    | none => simp
    | some w' => simp [Finsupp.mapDomain_single]
  · simp [hm]

lemma projWord_map_incl {N : ℕ} (w : List (GenPos N)) :
    projWord (w.map inclGenPos) = some w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | none => simp [inclGenPos, projWord, projLetter_none, ih]
    | some v => simp [inclGenPos, projWord, projLetter_cast, ih]

/-- Any `rhoZero u` with `u` a product containing `last` produces 0 under `projDegGe2 N`! -/
lemma projDegGe2_rhoZeroBasis_bad {N : ℕ} (w : List (GenPos N)) (u : ComMagma (N + 1))
    (hbad : projLetter (N := N) (some u) = none)
    (hlast : Fin.last N ∈ ComMagma.leaves u) :
    projDegGe2 N (rhoZeroBasis u (w.map inclGenPos) 0) = 0 := by
  induction w generalizing u with
  | nil =>
    simp [rhoZeroBasis, projDegGe2]
  | cons s w' ih =>
    cases s with
    | none =>
      simp only [List.map_cons, inclGenPos, rhoZeroBasis, map_add, projDegGe2_rhoPos_none, ih u hbad hlast,
        Finsupp.mapDomain_zero, zero_add]
      simp [projDegGe2, projWord, hbad]
    | some v =>
      simp only [List.map_cons, inclGenPos, rhoZeroBasis, map_add, projDegGe2_rhoPos_cast, ih u hbad hlast,
        Finsupp.mapDomain_zero, zero_add]
      exact ih (ComMagma.mul u (ComMagma.map Fin.castSucc v))
        (projLetter_mul_last u _ hlast)
        (by rw [ComMagma.leaves_mul]; simp [hlast])

/-- Master formula for Lemma 4.1: `projDegGe2 N (rhoZeroBasis (leaf last) (w.map inclGenPos) 0) = (w.count none : ℝ) • single w 1`! -/
lemma projDegGe2_rhoZeroBasis_last {N : ℕ} (w : List (GenPos N)) :
    projDegGe2 N (rhoZeroBasis (ComMagma.leaf (Fin.last N)) (w.map inclGenPos) 0) =
      (w.count none : ℝ) • Finsupp.single w 1 := by
  induction w with
  | nil =>
    simp [rhoZeroBasis, projDegGe2]
  | cons s w' ih =>
    cases s with
    | none =>
      simp only [List.map_cons, inclGenPos, rhoZeroBasis, map_add, projDegGe2_rhoPos_none, ih,
        Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
      have hterm2 : projDegGe2 N (Finsupp.single (some (ComMagma.leaf (Fin.last N)) :: w'.map inclGenPos, 0) 1) =
          Finsupp.single (none :: w') 1 := by
        simp [projDegGe2, projWord, projLetter_last, projWord_map_incl]
      rw [hterm2]
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    | some v =>
      simp only [List.map_cons, inclGenPos, rhoZeroBasis, map_add, projDegGe2_rhoPos_cast, ih,
        Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
      have hbad := projDegGe2_rhoZeroBasis_bad w'
        (ComMagma.mul (ComMagma.leaf (Fin.last N)) (ComMagma.map Fin.castSucc v))
        (projLetter_mul_last _ _ (by simp [ComMagma.leaves_leaf]))
        (by rw [ComMagma.leaves_mul, ComMagma.leaves_leaf]; simp)
      rw [hbad, add_zero]
      simp [List.count_cons]

/-- Empty-word projection for Lemma 4.2 (m = 1 reduction): `USpace (N + 1) →ₗ[ℝ] (ComMagma (N + 1) →₀ ℝ)`! -/
noncomputable def projEmptyWord (N : ℕ) : USpace (N + 1) →ₗ[ℝ] (ComMagma (N + 1) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun p : List (GenPos (N + 1)) × Multiset (ComMagma (N + 1)) =>
    if p.1 = [] then
      if h : ∃ u : ComMagma (N + 1), p.2 = {u} then Finsupp.single h.choose 1 else 0
    else 0

lemma projEmptyWord_rhoPos {N : ℕ} (s : GenPos (N + 1)) (z : USpace (N + 1)) :
    projEmptyWord N (rhoPos s z) = 0 := by
  refine Finsupp.induction_linear z (by simp) (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro ⟨w, m⟩ c
  rw [show Finsupp.single (w, m) c = c • Finsupp.single (w, m) 1 by simp [Finsupp.smul_single],
    map_smul, map_smul, rhoPos_single]
  simp [projEmptyWord]

/-- Master formula for Lemma 4.2: for a word `l` of `some u_i`s (no `none`),
`projEmptyWord N (rhoZeroBasis u ((l.map (some ∘ ComMagma.map Fin.castSucc))) 0)` gives the caterpillar! -/
def caterpillarFrom {N : ℕ} (u : ComMagma (N + 1)) : List (ComMagma N) → ComMagma (N + 1)
  | [] => u
  | v :: vs => caterpillarFrom (ComMagma.mul u (ComMagma.map Fin.castSucc v)) vs

lemma caterpillarFrom_eq_caterpillar_reverse {N : ℕ} (l : List (ComMagma N)) :
    caterpillarFrom (ComMagma.leaf (Fin.last N)) l = ComMagma.caterpillar l.reverse := by
  have hgen : ∀ (l₁ l₂ : List (ComMagma N)),
      caterpillarFrom (ComMagma.caterpillar l₁) l₂ = ComMagma.caterpillar (l₂.reverse ++ l₁) := by
    intro l₁ l₂
    induction l₂ generalizing l₁ with
    | nil => simp [caterpillarFrom]
    | cons v vs ih =>
      simp only [caterpillarFrom, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (v :: l₁)
  simpa [ComMagma.caterpillar] using hgen [] l

lemma projEmptyWord_rhoZeroBasis_deg1 {N : ℕ} (u : ComMagma (N + 1)) (l : List (ComMagma N)) :
    projEmptyWord N (rhoZeroBasis u (l.map fun v => some (ComMagma.map Fin.castSucc v)) 0) =
      Finsupp.single (caterpillarFrom u l) 1 := by
  induction l generalizing u with
  | nil =>
    simp only [List.map_nil, rhoZeroBasis, caterpillarFrom, projEmptyWord, Finsupp.linearCombination_single,
      one_smul, ↓reduceIte, Multiset.cons_zero]
    have hex : ∃ w : ComMagma (N + 1), ({u} : Multiset (ComMagma (N + 1))) = {w} := ⟨u, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact (Multiset.singleton_inj.mp hex.choose_spec).symm
  | cons v vs ih =>
    simp only [List.map_cons, rhoZeroBasis, map_add, projEmptyWord_rhoPos, zero_add, caterpillarFrom]
    exact ih (ComMagma.mul u (ComMagma.map Fin.castSucc v))

/-- Relation between `toEndN (N + 1) (inclLN N x)` and `leftMulU`! -/
lemma toEndN_inclLN_of_leftMulU {N : ℕ} {x : FreeLN N} {L : LPos N}
    (hx : toEndN N x = leftMulU (toFA L)) :
    toEndN (N + 1) (inclLN N x) = leftMulU (toFA (inclLPos N L)) := by
  -- Use `x - embedL L ∈ classPIdealN N` (by `mem_classPIdealN_iff`)!
  have hmem : x - embedL L ∈ classPIdealN N := by
    rw [mem_classPIdealN_iff, map_sub, hx, toEndN_embedL, sub_self]
  -- `inclLN N` maps `classPIdealN N` into `classPIdealN (N + 1)`!
  have hincl_homog : ∀ {n : ℤ} {y : FreeLN N}, IsHomogDegN N n y → IsHomogDegN (N + 1) n (inclLN N y) := by
    intro n y hy
    induction hy with
    | A => simpa [inclLN] using IsHomogDegN.A
    | B i => simpa [inclLN] using IsHomogDegN.B i.castSucc
    | zero n => simpa using IsHomogDegN.zero n
    | add _ _ ih₁ ih₂ => rw [map_add]; exact IsHomogDegN.add ih₁ ih₂
    | smul c _ ih => rw [map_smul]; exact IsHomogDegN.smul c ih
    | bracket _ _ ih₁ ih₂ => rw [LieHom.map_lie]; exact IsHomogDegN.bracket ih₁ ih₂
  have hincl_ideal : inclLN N (x - embedL L) ∈ classPIdealN (N + 1) := by
    have hle : classPIdealN N ≤ (classPIdealN (N + 1)).comap (inclLN N) := by
      rw [classPIdealN, LieSubmodule.lieSpan_le]
      rintro z ⟨a, b, ha, hb, rfl⟩
      rw [SetLike.mem_coe, LieIdeal.mem_comap, LieHom.map_lie]
      exact LieSubmodule.subset_lieSpan ⟨inclLN N a, inclLN N b, hincl_homog ha, hincl_homog hb, rfl⟩
    exact hle hmem
  have h0 : toEndN (N + 1) (inclLN N (x - embedL L)) = 0 :=
    classPIdealN_le_ker_toEndN (N + 1) hincl_ideal
  rw [map_sub, map_sub, sub_eq_zero] at h0
  rw [h0]
  -- Now prove `toEndN (N + 1) (inclLN N (embedL L)) = leftMulU (toFA (inclLPos N L))` by `hom_ext`!
  have hcomp : ∀ y : LPos N, toEndN (N + 1) (inclLN N (embedL y)) = toEndN (N + 1) (embedL (inclLPos N y)) := by
    have heq : ((toEndN (N + 1)).comp (inclLN N)).comp embedL =
        ((toEndN (N + 1)).comp embedL).comp (inclLPos N) := by
      apply FreeLieAlgebra.hom_ext
      intro s
      cases s with
      | none => simp [inclLN, embedL, inclLPos]
      | some u =>
        simp only [LieHom.comp_apply, embedL, inclLPos, FreeLieAlgebra.lift_of_apply, LieHom.map_lie,
          toEndN_embedX]
        have hA : toEndN (N + 1) (inclLN N (FreeLieAlgebra.of ℝ (none : GenN N))) = rhoPos none := by
          simp [inclLN, toEndN]
        have hA' : toEndN (N + 1) (FreeLieAlgebra.of ℝ (none : GenN (N + 1))) = rhoPos none := by
          simp [toEndN]
        rw [hA, hA']
        -- Show toEndN (N + 1) (inclLN N (embedX u)) = rhoZero (ComMagma.map Fin.castSucc u)!
        have hxmap : ∀ m : MagmaN N, toEndN (N + 1) (inclLN N (embedXRaw m)) =
            rhoZero (Quot.mk (ComRel (N + 1)) (ComMagma.mapRaw Fin.castSucc m)) := by
          intro m
          induction m with
          | leaf i => simp [embedXRaw, inclLN, toEndN, ComMagma.mapRaw, ComMagma.leaf]
          | mul a b iha ihb =>
            simp only [embedXRaw, LieHom.map_lie, iha, ihb, hA, ComMagma.mapRaw]
            change rhoZero _ ∘ₗ (rhoZero _ ∘ₗ rhoPos none - rhoPos none ∘ₗ rhoZero _) -
              (rhoZero _ ∘ₗ rhoPos none - rhoPos none ∘ₗ rhoZero _) ∘ₗ rhoZero _ = _
            rw [rhoZero_comm_rhoPos_none, rhoZero_comm_rhoPos_some, ComMagma.mul_comm]; rfl
        have := hxmap u.out
        have hq : Quot.mk (ComRel (N + 1)) (ComMagma.mapRaw Fin.castSucc u.out) =
            ComMagma.map Fin.castSucc u := by
          conv_rhs => rw [← Quot.out_eq u]
          rfl
        rw [embedX, this, hq]
    exact fun y => congrArg (fun f => f y) heq
  rw [hcomp L, toEndN_embedL]

/-- **MASTER DEGREE REDUCTION THEOREM (Lemmas 4.1 & 4.2 unified!)**:
For EVERY `m ≥ 1`, if `x : FreeLN N` is homogeneous of degree `m` and `⁅B_last, inclLN N x⁆ ∈ classPIdealN (N + 1)`,
then `x ∈ classPIdealN N`! -/
theorem degree_reduction {N m : ℕ} (hm : 1 ≤ m) {x : FreeLN N} (hx : IsHomogDegN N (m : ℤ) x)
    (hbr : ⁅FreeLieAlgebra.of ℝ (some (Fin.last N) : GenN (N + 1)), inclLN N x⁆ ∈ classPIdealN (N + 1)) :
    x ∈ classPIdealN N := by
  rw [mem_classPIdealN_iff] at hbr ⊢
  obtain ⟨L, hL, hsupp⟩ := toEndN_homog_pos hm hx
  have hincl := toEndN_inclLN_of_leftMulU hL
  rw [LieHom.map_lie, hincl] at hbr
  have hB : toEndN (N + 1) (FreeLieAlgebra.of ℝ (some (Fin.last N) : GenN (N + 1))) =
      rhoZero (ComMagma.leaf (Fin.last N)) := by simp [toEndN]
  rw [hB] at hbr
  -- Evaluate hbr on vacuum `single ([], 0) 1`!
  have hvac := LinearMap.congr_fun hbr (Finsupp.single ([], (0 : Multiset (ComMagma (N + 1)))) 1)
  change rhoZero (ComMagma.leaf (Fin.last N)) (leftMulU (toFA (inclLPos N L)) (Finsupp.single ([], 0) 1)) -
      leftMulU (toFA (inclLPos N L)) (rhoZero (ComMagma.leaf (Fin.last N)) (Finsupp.single ([], 0) 1)) = 0 at hvac
  -- Also relate `toFA (inclLPos N L)` to `map inclGenPos` on `FreeMonoid`!
  have hmapFA_all : ∀ M : LPos N, (faEquiv (toFA (inclLPos N M))).coeff =
      Finsupp.mapDomain (FreeMonoid.map inclGenPos) (faEquiv (toFA M)).coeff := by
    intro M
    induction M using freeLie_ind with
    | of s =>
      cases s with
      | none =>
        rw [inclLPos, FreeLieAlgebra.lift_of_apply, toFA_of, toFA_of]
        simp only [inclGenPos, faEquiv_ι, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
        rfl
      | some u =>
        rw [inclLPos, FreeLieAlgebra.lift_of_apply, toFA_of, toFA_of]
        simp only [inclGenPos, faEquiv_ι, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
        rfl
    | zero => simp
    | add a b iha ihb => simp [map_add, MonoidAlgebra.coeff_add, iha, ihb, Finsupp.mapDomain_add]
    | smul c a iha => simp [map_smul, MonoidAlgebra.coeff_smul, iha, Finsupp.mapDomain_smul]
    | bracket a b iha ihb =>
      rw [LieHom.map_lie, toFA_bracket, toFA_bracket, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
        MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub, Finsupp.mapDomain_sub]
      have hmul_md : ∀ u v : MonoidAlgebra ℝ (FreeMonoid (GenPos N)),
          Finsupp.mapDomain (FreeMonoid.map inclGenPos) (u * v).coeff =
          (MonoidAlgebra.ofCoeff (Finsupp.mapDomain (FreeMonoid.map inclGenPos) u.coeff) *
           MonoidAlgebra.ofCoeff (Finsupp.mapDomain (FreeMonoid.map inclGenPos) v.coeff)).coeff := by
        intro u v
        have h1 := map_mul (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (FreeMonoid.map inclGenPos)) u v
        have h2 : ∀ x : MonoidAlgebra ℝ (FreeMonoid (GenPos N)),
            (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (FreeMonoid.map inclGenPos) x).coeff =
            Finsupp.mapDomain (FreeMonoid.map inclGenPos) x.coeff := fun _ => rfl
        rw [← h2, h1, ← MonoidAlgebra.ofCoeff_coeff (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (FreeMonoid.map inclGenPos) u),
          ← MonoidAlgebra.ofCoeff_coeff (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (FreeMonoid.map inclGenPos) v), h2, h2]
      rw [hmul_md, hmul_md, ← iha, ← ihb, MonoidAlgebra.ofCoeff_coeff, MonoidAlgebra.ofCoeff_coeff]
  have hmapFA := hmapFA_all L
  -- Left-hand term of hvac: `rhoZero (leaf last) (∑ w, c_w • single (w.map inclGenPos, 0) 1)`
  -- Right-hand term of hvac: `leftMulU (toFA (inclLPos N L)) (single ([], {leaf last}) 1)`
  -- Note: right-hand term ONLY has `m = {leaf last}` AND nonempty word `w ≠ []`!
  have hrhs_m : ∀ p ∈ (leftMulU (toFA (inclLPos N L)) (rhoZero (ComMagma.leaf (Fin.last N)) (Finsupp.single ([], 0) 1))).support,
      p.2 = {ComMagma.leaf (Fin.last N)} ∧ p.1 ≠ [] := by
    rw [rhoZero_single, rhoZeroBasis]
    have hact : ∀ (u : FreeAlgebra ℝ (GenPos (N + 1))) (m0 : Multiset (ComMagma (N + 1))),
        leftMulU u (Finsupp.single ([], m0) 1) =
        Finsupp.mapDomain (fun w : FreeMonoid (GenPos (N + 1)) => (FreeMonoid.toList w, m0)) (faEquiv u).coeff := by
      intro u m0
      induction u using FreeAlgebra.induction with
      | grade0 r =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, faEquiv_one,
          MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
        simp [Finsupp.smul_single]
      | grade1 s =>
        rw [faEquiv_ι, MonoidAlgebra.coeff_single]
        simp [leftMulU, rhoPos_single, Finsupp.mapDomain_single]
      | add a b iha ihb => simp [map_add, MonoidAlgebra.coeff_add, iha, ihb, Finsupp.mapDomain_add]
      | mul a b iha ihb =>
        rw [map_mul, Module.End.mul_apply, ihb, map_mul]
        have hmul : ∀ (v : FreeAlgebra ℝ (GenPos (N + 1))) (g : FreeMonoid (GenPos (N + 1)) →₀ ℝ),
            leftMulU v (Finsupp.mapDomain (fun w => (FreeMonoid.toList w, m0)) g) =
            Finsupp.mapDomain (fun w => (FreeMonoid.toList w, m0)) (faEquiv v * MonoidAlgebra.ofCoeff g).coeff := by
          intro v
          induction v using FreeAlgebra.induction with
          | grade0 r =>
            intro g
            rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one, smul_mul_assoc, one_mul,
              LinearMap.smul_apply, Module.End.one_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_ofCoeff,
              Finsupp.mapDomain_smul]
          | grade1 s =>
            intro g
            rw [faEquiv_ι]
            refine Finsupp.induction_linear g ?_ ?_ ?_
            · change leftMulU (FreeAlgebra.ι ℝ s) (Finsupp.mapDomain _ 0) =
                Finsupp.mapDomain _ (_ * (0 : MonoidAlgebra ℝ (FreeMonoid (GenPos (N + 1))))).coeff
              simp
            · intro x y hx hy
              have hof : MonoidAlgebra.ofCoeff (x + y) = MonoidAlgebra.ofCoeff x + MonoidAlgebra.ofCoeff y := rfl
              rw [Finsupp.mapDomain_add, map_add, hof, mul_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, hx, hy]
            · intro w c
              have hs : MonoidAlgebra.ofCoeff (Finsupp.single w c) = MonoidAlgebra.single w c := rfl
              rw [hs, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
                Finsupp.mapDomain_single, Finsupp.mapDomain_single,
                show Finsupp.single (FreeMonoid.toList w, m0) c = c • Finsupp.single (FreeMonoid.toList w, m0) 1 by
                  simp [Finsupp.smul_single],
                map_smul]
              simp [leftMulU, rhoPos_single, Finsupp.smul_single]
          | add x y ix iy =>
            intro g
            rw [map_add, map_add, LinearMap.add_apply, add_mul, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, ix, iy]
          | mul x y ix iy =>
            intro g
            rw [map_mul, Module.End.mul_apply, map_mul, mul_assoc, iy, ix, MonoidAlgebra.ofCoeff_coeff]
        simpa [MonoidAlgebra.ofCoeff_coeff] using hmul a (faEquiv b).coeff
    rw [hact, hmapFA]
    intro p hp
    obtain ⟨w1, hw1, rfl⟩ := mem_support_mapDomain hp
    obtain ⟨w, hw, rfl⟩ := mem_support_mapDomain hw1
    refine ⟨rfl, ?_⟩
    have hne := (hsupp w hw).2
    simpa [FreeMonoid.toList_map] using hne
  -- Now split by `m ≥ 2` vs `m = 1`!
  suffices hL0 : (faEquiv (toFA L)).coeff = 0 by
    have hL' : L = 0 := toFA_injective (by apply faEquiv.injective; apply MonoidAlgebra.coeff_injective; simpa using hL0)
    rw [hL, hL', map_zero, map_zero]
  by_cases hm2 : 2 ≤ m
  · -- Case m ≥ 2: apply `projDegGe2 N` to `hvac`!
    have hp := congrArg (projDegGe2 N) hvac
    rw [map_sub, map_zero] at hp
    have hrhs0 : projDegGe2 N (leftMulU (toFA (inclLPos N L))
        (rhoZero (ComMagma.leaf (Fin.last N)) (Finsupp.single ([], 0) 1))) = 0 := by
      set z := leftMulU (toFA (inclLPos N L)) (rhoZero (ComMagma.leaf (Fin.last N)) (Finsupp.single ([], 0) 1))
      rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun p hp' => ?_
      have hne : p.2 ≠ 0 := by rw [(hrhs_m p hp').1]; simp
      simp [projDegGe2, hne]
    rw [hrhs0, sub_zero, leftMulU_apply_vac, hmapFA] at hp
    -- Expand `projDegGe2 N (rhoZero (leaf last) (mapDomain ... (faEquiv (toFA L)).coeff))`!
    have hlhs : projDegGe2 N (rhoZero (ComMagma.leaf (Fin.last N))
        (Finsupp.mapDomain (fun w => (FreeMonoid.toList w, (0 : Multiset (ComMagma (N + 1)))))
          (Finsupp.mapDomain (FreeMonoid.map inclGenPos) (faEquiv (toFA L)).coeff))) =
        ((m - 1 : ℕ) : ℝ) • Finsupp.mapDomain FreeMonoid.toList (faEquiv (toFA L)).coeff := by
      rw [← Finsupp.mapDomain_comp]
      rw [← Finsupp.sum_single (faEquiv (toFA L)).coeff]
      simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, map_sum, Finsupp.mapDomain_single, Function.comp_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hcnt := (hsupp w hw).1
      rw [show Finsupp.single (FreeMonoid.toList (FreeMonoid.map inclGenPos w), (0 : Multiset (ComMagma (N + 1))))
          ((faEquiv (toFA L)).coeff w) = ((faEquiv (toFA L)).coeff w) • Finsupp.single ((FreeMonoid.toList w).map inclGenPos, 0) 1 by
        simp [Finsupp.smul_single, FreeMonoid.toList_map]]
      rw [map_smul, map_smul, rhoZero_single, projDegGe2_rhoZeroBasis_last, hcnt, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hlhs] at hp
    have hne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmd0 : Finsupp.mapDomain FreeMonoid.toList (faEquiv (toFA L)).coeff = 0 :=
      (smul_eq_zero.mp hp).resolve_left hne
    ext w
    have := congrArg (fun f : List (GenPos N) →₀ ℝ => f (FreeMonoid.toList w)) hmd0
    rwa [Finsupp.mapDomain_apply FreeMonoid.toList.injective] at this
  · -- Case m = 1: apply `projEmptyWord N` to `hvac`!
    have hm1 : m = 1 := by omega
    subst hm1
    have hp := congrArg (projEmptyWord N) hvac
    rw [map_sub, map_zero] at hp
    have hrhs0 : projEmptyWord N (leftMulU (toFA (inclLPos N L))
        (rhoZero (ComMagma.leaf (Fin.last N)) (Finsupp.single ([], 0) 1))) = 0 := by
      set z := leftMulU (toFA (inclLPos N L)) (rhoZero (ComMagma.leaf (Fin.last N)) (Finsupp.single ([], 0) 1))
      rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun p hp' => ?_
      have hne : p.1 ≠ [] := (hrhs_m p hp').2
      simp [projEmptyWord, hne]
    rw [hrhs0, sub_zero, leftMulU_apply_vac, hmapFA, ← Finsupp.mapDomain_comp] at hp
    -- Every `w` in `support (faEquiv (toFA L)).coeff` has `count none = 0`, so `toList w = l.map some` for a unique `l : List (ComMagma N)`!
    have hlist : ∀ w ∈ (faEquiv (toFA L)).coeff.support,
        ∃ l : List (ComMagma N), FreeMonoid.toList w = l.map some := by
      intro w hw
      have hc0 : (FreeMonoid.toList w).count none = 0 := (hsupp w hw).1
      have hgen : ∀ (xs : List (GenPos N)), xs.count none = 0 → ∃ l : List (ComMagma N), xs = l.map some := by
        intro xs hxs
        induction xs with
        | nil => exact ⟨[], rfl⟩
        | cons s xs ih =>
          cases s with
          | none => simp [List.count_cons] at hxs
          | some v =>
            simp [List.count_cons] at hxs
            obtain ⟨l, rfl⟩ := ih hxs
            exact ⟨v :: l, rfl⟩
      exact hgen _ hc0
    -- Compute `hp` on the caterpillar of any `w₀ ∈ support (faEquiv (toFA L)).coeff`!
    ext w₀
    by_contra hne0
    have hw₀ : w₀ ∈ (faEquiv (toFA L)).coeff.support := Finsupp.mem_support_iff.mpr hne0
    obtain ⟨l₀, hl₀⟩ := hlist w₀ hw₀
    have heval := congrArg (fun f : ComMagma (N + 1) →₀ ℝ => f (ComMagma.caterpillar l₀.reverse)) hp
    rw [← Finsupp.sum_single (faEquiv (toFA L)).coeff] at heval
    simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, map_sum, Finsupp.mapDomain_single, Function.comp_apply,
      Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at heval
    rw [Finset.sum_eq_single w₀] at heval
    · rw [show Finsupp.single (FreeMonoid.toList (FreeMonoid.map inclGenPos w₀), (0 : Multiset (ComMagma (N + 1))))
          ((faEquiv (toFA L)).coeff w₀) = ((faEquiv (toFA L)).coeff w₀) • Finsupp.single ((FreeMonoid.toList w₀).map inclGenPos, 0) 1 by
        simp [Finsupp.smul_single, FreeMonoid.toList_map]] at heval
      rw [map_smul, map_smul, rhoZero_single, hl₀, List.map_map] at heval
      have hfn : (inclGenPos ∘ some : ComMagma N → GenPos (N + 1)) = fun v => some (ComMagma.map Fin.castSucc v) := rfl
      rw [hfn, projEmptyWord_rhoZeroBasis_deg1, caterpillarFrom_eq_caterpillar_reverse] at heval
      simpa using hne0 (by simpa using heval)
    · intro w hw hne
      obtain ⟨l, hl⟩ := hlist w hw
      rw [show Finsupp.single (FreeMonoid.toList (FreeMonoid.map inclGenPos w), (0 : Multiset (ComMagma (N + 1))))
          ((faEquiv (toFA L)).coeff w) = ((faEquiv (toFA L)).coeff w) • Finsupp.single ((FreeMonoid.toList w).map inclGenPos, 0) 1 by
        simp [Finsupp.smul_single, FreeMonoid.toList_map]]
      rw [map_smul, map_smul, rhoZero_single, hl, List.map_map]
      have hfn : (inclGenPos ∘ some : ComMagma N → GenPos (N + 1)) = fun v => some (ComMagma.map Fin.castSucc v) := rfl
      rw [hfn, projEmptyWord_rhoZeroBasis_deg1, caterpillarFrom_eq_caterpillar_reverse,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne]
      · simp
      · intro hcat
        have hrev := ComMagma.caterpillar_injective hcat
        have hleq : l = l₀ := List.reverse_injective hrev.symm
        have hweq : w = w₀ := FreeMonoid.toList.injective (by rw [hl, hl₀, hleq])
        exact hne hweq
    · intro hnot; exact absurd hw₀ hnot

end DegreeReduction



/-! Section 6: Smooth observables, Poisson Lie algebra, exponential potentials, and main theorem -/

section SmoothPoisson

abbrev SmoothPos (d : ℕ) : Type := {V : (Fin d → ℝ) → ℝ // ContDiff ℝ (⊤ : ℕ∞) V}

abbrev SmoothObs (d : ℕ) : Type :=
  {F : Obs d // ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2)}

noncomputable def Dq {d : ℕ} (i : Fin d) (F : Obs d) : Obs d :=
  fun q p => deriv (fun s => F (Function.update q i s) p) (q i)

noncomputable def Dp {d : ℕ} (i : Fin d) (F : Obs d) : Obs d :=
  fun q p => deriv (fun s => F q (Function.update p i s)) (p i)

lemma update_eq_add_smul {d : ℕ} (q : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    Function.update q i s = q + (s - q i) • Pi.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

lemma hasDerivAt_update_q {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (i : Fin d) (q p : Fin d → ℝ) :
    HasDerivAt (fun s => F (Function.update q i s) p)
      (fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p) (Pi.single i 1, 0)) (q i) := by
  have hd : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2)
      (fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p)) (q, p) :=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun s : ℝ => (Function.update q i s, p)) (Pi.single i 1, 0) (q i) := by
    have h1 : (fun s : ℝ => (Function.update q i s, p)) =
        fun s => (q + (s - q i) • Pi.single i (1 : ℝ), p) := by
      funext s; exact Prod.ext (update_eq_add_smul q i s) rfl
    rw [h1]
    have h2 : HasDerivAt (fun s : ℝ => q + (s - q i) • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) (q i) := by
      simpa using ((hasDerivAt_id (q i)).sub_const (q i)).smul_const (Pi.single i (1 : ℝ)) |>.const_add q
    exact h2.prodMk (hasDerivAt_const (q i) p)
  have hd' : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2)
      (fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p)) (Function.update q i (q i), p) := by
    simpa [Function.update_eq_self] using hd
  exact hd'.comp_hasDerivAt (q i) hpath

lemma hasDerivAt_update_p {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (i : Fin d) (q p : Fin d → ℝ) :
    HasDerivAt (fun s => F q (Function.update p i s))
      (fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p) (0, Pi.single i 1)) (p i) := by
  have hd : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2)
      (fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p)) (q, p) :=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun s : ℝ => (q, Function.update p i s)) (0, Pi.single i 1) (p i) := by
    have h1 : (fun s : ℝ => (q, Function.update p i s)) =
        fun s => (q, p + (s - p i) • Pi.single i (1 : ℝ)) := by
      funext s; exact Prod.ext rfl (update_eq_add_smul p i s)
    rw [h1]
    have h2 : HasDerivAt (fun s : ℝ => p + (s - p i) • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) (p i) := by
      simpa using ((hasDerivAt_id (p i)).sub_const (p i)).smul_const (Pi.single i (1 : ℝ)) |>.const_add p
    exact (hasDerivAt_const (p i) q).prodMk h2
  have hd' : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2)
      (fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p)) (q, Function.update p i (p i)) := by
    simpa [Function.update_eq_self] using hd
  exact hd'.comp_hasDerivAt (p i) hpath

lemma Dq_eq_fderiv {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (i : Fin d) (q p : Fin d → ℝ) :
    Dq i F q p = fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p) (Pi.single i 1, 0) :=
  (hasDerivAt_update_q hF i q p).deriv

lemma Dp_eq_fderiv {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (i : Fin d) (q p : Fin d → ℝ) :
    Dp i F q p = fderiv ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2) (q, p) (0, Pi.single i 1) :=
  (hasDerivAt_update_p hF i q p).deriv

lemma contDiff_Dq {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2)) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dq i F x.1 x.2) := by
  have heq : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dq i F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (Pi.single i 1, 0) := by
    ext ⟨q, p⟩; exact Dq_eq_fderiv hF i q p
  rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_Dp {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2)) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dp i F x.1 x.2) := by
  have heq : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dp i F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (0, Pi.single i 1) := by
    ext ⟨q, p⟩; exact Dp_eq_fderiv hF i q p
  rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_poisson {d : ℕ} {F G : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (hG : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => G x.1 x.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => poisson F G x.1 x.2) := by
  refine ContDiff.sum fun i _ => ?_
  exact ((contDiff_Dq hF i).mul (contDiff_Dp hG i)).sub ((contDiff_Dp hF i).mul (contDiff_Dq hG i))

lemma snd_fderiv_symm {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (v w : (Fin d → ℝ) × (Fin d → ℝ)) (q p : Fin d → ℝ) :
    fderiv ℝ (fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x v) (q, p) w =
    fderiv ℝ (fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x w) (q, p) v := by
  set f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun y => F y.1 y.2
  have hf2 : ContDiffAt ℝ 2 f (q, p) := (hF.of_le (by norm_cast)).contDiffAt
  have hsymm := hf2.isSymmSndFDerivAt (by simp)
  have h1 : fderiv ℝ (fun x => fderiv ℝ f x v) (q, p) w = fderiv ℝ (fderiv ℝ f) (q, p) w v := by
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (q, p)) (q, p) :=
      ((hF.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    exact congrArg (fun L => L w) ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (q, p) hd).fderiv
  have h2 : fderiv ℝ (fun x => fderiv ℝ f x w) (q, p) v = fderiv ℝ (fderiv ℝ f) (q, p) v w := by
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (q, p)) (q, p) :=
      ((hF.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    exact congrArg (fun L => L v) ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (q, p) hd).fderiv
  rw [h1, h2]
  exact hsymm.eq w v

lemma Dq_Dq_comm {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (i j : Fin d) (q p : Fin d → ℝ) :
    Dq i (Dq j F) q p = Dq j (Dq i F) q p := by
  rw [Dq_eq_fderiv (contDiff_Dq hF j), Dq_eq_fderiv (contDiff_Dq hF i)]
  have h1 : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dq j F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (Pi.single j 1, 0) := by
    ext ⟨a, b⟩; exact Dq_eq_fderiv hF j a b
  have h2 : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dq i F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (Pi.single i 1, 0) := by
    ext ⟨a, b⟩; exact Dq_eq_fderiv hF i a b
  rw [h1, h2]; exact snd_fderiv_symm hF _ _ q p

lemma Dp_Dp_comm {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (i j : Fin d) (q p : Fin d → ℝ) :
    Dp i (Dp j F) q p = Dp j (Dp i F) q p := by
  rw [Dp_eq_fderiv (contDiff_Dp hF j), Dp_eq_fderiv (contDiff_Dp hF i)]
  have h1 : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dp j F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (0, Pi.single j 1) := by
    ext ⟨a, b⟩; exact Dp_eq_fderiv hF j a b
  have h2 : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dp i F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (0, Pi.single i 1) := by
    ext ⟨a, b⟩; exact Dp_eq_fderiv hF i a b
  rw [h1, h2]; exact snd_fderiv_symm hF _ _ q p

lemma Dq_Dp_comm {d : ℕ} {F : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (i j : Fin d) (q p : Fin d → ℝ) :
    Dq i (Dp j F) q p = Dp j (Dq i F) q p := by
  rw [Dq_eq_fderiv (contDiff_Dp hF j), Dp_eq_fderiv (contDiff_Dq hF i)]
  have h1 : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dp j F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (0, Pi.single j 1) := by
    ext ⟨a, b⟩; exact Dp_eq_fderiv hF j a b
  have h2 : (fun x : (Fin d → ℝ) × (Fin d → ℝ) => Dq i F x.1 x.2) =
      fun x => fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) => F y.1 y.2) x (Pi.single i 1, 0) := by
    ext ⟨a, b⟩; exact Dq_eq_fderiv hF i a b
  rw [h1, h2]; exact snd_fderiv_symm hF _ _ q p

lemma Dq_poisson {d : ℕ} {F G : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (hG : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => G x.1 x.2))
    (i : Fin d) (q p : Fin d → ℝ) :
    Dq i (poisson F G) q p = ∑ j,
      (Dq i (Dq j F) q p * Dp j G q p + Dq j F q p * Dq i (Dp j G) q p -
       (Dq i (Dp j F) q p * Dq j G q p + Dp j F q p * Dq i (Dq j G) q p)) := by
  have hd : HasDerivAt (fun s => poisson F G (Function.update q i s) p)
      (∑ j, (Dq i (Dq j F) q p * Dp j G q p + Dq j F q p * Dq i (Dp j G) q p -
        (Dq i (Dp j F) q p * Dq j G q p + Dp j F q p * Dq i (Dq j G) q p))) (q i) := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := ((hasDerivAt_update_q (contDiff_Dq hF j) i q p).fun_mul
      (hasDerivAt_update_q (contDiff_Dp hG j) i q p)).fun_sub
      ((hasDerivAt_update_q (contDiff_Dp hF j) i q p).fun_mul
      (hasDerivAt_update_q (contDiff_Dq hG j) i q p))
    rw [← Dq_eq_fderiv (contDiff_Dq hF j), ← Dq_eq_fderiv (contDiff_Dp hG j),
      ← Dq_eq_fderiv (contDiff_Dp hF j), ← Dq_eq_fderiv (contDiff_Dq hG j),
      Function.update_eq_self] at h1
    exact h1
  exact hd.deriv

lemma Dp_poisson {d : ℕ} {F G : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (hG : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => G x.1 x.2))
    (i : Fin d) (q p : Fin d → ℝ) :
    Dp i (poisson F G) q p = ∑ j,
      (Dp i (Dq j F) q p * Dp j G q p + Dq j F q p * Dp i (Dp j G) q p -
       (Dp i (Dp j F) q p * Dq j G q p + Dp j F q p * Dp i (Dq j G) q p)) := by
  have hd : HasDerivAt (fun s => poisson F G q (Function.update p i s))
      (∑ j, (Dp i (Dq j F) q p * Dp j G q p + Dq j F q p * Dp i (Dp j G) q p -
        (Dp i (Dp j F) q p * Dq j G q p + Dp j F q p * Dp i (Dq j G) q p))) (p i) := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := ((hasDerivAt_update_p (contDiff_Dq hF j) i q p).fun_mul
      (hasDerivAt_update_p (contDiff_Dp hG j) i q p)).fun_sub
      ((hasDerivAt_update_p (contDiff_Dp hF j) i q p).fun_mul
      (hasDerivAt_update_p (contDiff_Dq hG j) i q p))
    rw [← Dp_eq_fderiv (contDiff_Dq hF j), ← Dp_eq_fderiv (contDiff_Dp hG j),
      ← Dp_eq_fderiv (contDiff_Dp hF j), ← Dp_eq_fderiv (contDiff_Dq hG j),
      Function.update_eq_self] at h1
    exact h1
  exact hd.deriv

lemma poisson_jacobi {d : ℕ} {F G H : Obs d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => F x.1 x.2))
    (hG : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => G x.1 x.2))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => H x.1 x.2))
    (q p : Fin d → ℝ) :
    poisson F (poisson G H) q p + poisson G (poisson H F) q p + poisson H (poisson F G) q p = 0 := by
  have hterm : ∀ {A B C : Obs d}
      (hA : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => A x.1 x.2))
      (hB : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => B x.1 x.2))
      (hC : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => C x.1 x.2)),
      poisson A (poisson B C) q p = ∑ i, ∑ j,
        (Dq i A q p * (Dp i (Dq j B) q p * Dp j C q p + Dq j B q p * Dp i (Dp j C) q p -
           (Dp i (Dp j B) q p * Dq j C q p + Dp j B q p * Dp i (Dq j C) q p)) -
         Dp i A q p * (Dq i (Dq j B) q p * Dp j C q p + Dq j B q p * Dq i (Dp j C) q p -
           (Dq i (Dp j B) q p * Dq j C q p + Dp j B q p * Dq i (Dq j C) q p))) := by
    intro A B C hA hB hC
    change ∑ i, (Dq i A q p * Dp i (poisson B C) q p - Dp i A q p * Dq i (poisson B C) q p) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Dp_poisson hB hC, Dq_poisson hB hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hterm hF hG hH, hterm hG hH hF, hterm hH hF hG]
  have hS : ∀ f : Fin d → Fin d → ℝ, (∑ i, ∑ j, f i j) = (∑ i, ∑ j, f j i) :=
    fun f => Finset.sum_comm
  have hsplit : ∀ {A B C : Obs d}
      (hA : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => A x.1 x.2))
      (hB : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => B x.1 x.2))
      (hC : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => C x.1 x.2)),
      (∑ i, ∑ j,
        (Dq i A q p * (Dp i (Dq j B) q p * Dp j C q p + Dq j B q p * Dp i (Dp j C) q p -
           (Dp i (Dp j B) q p * Dq j C q p + Dp j B q p * Dp i (Dq j C) q p)) -
         Dp i A q p * (Dq i (Dq j B) q p * Dp j C q p + Dq j B q p * Dq i (Dp j C) q p -
           (Dq i (Dp j B) q p * Dq j C q p + Dp j B q p * Dq i (Dq j C) q p)))) =
      (∑ i, ∑ j,
        (Dq i A q p * Dp j C q p * Dp i (Dq j B) q p - Dq i A q p * Dq j C q p * Dp i (Dp j B) q p -
         Dp i A q p * Dp j C q p * Dq i (Dq j B) q p + Dp i A q p * Dq j C q p * Dq i (Dp j B) q p)) +
      (∑ i, ∑ j,
        (Dq j A q p * Dq i B q p * Dp j (Dp i C) q p - Dq j A q p * Dp i B q p * Dp j (Dq i C) q p -
         Dp j A q p * Dq i B q p * Dq j (Dp i C) q p + Dp j A q p * Dp i B q p * Dq j (Dq i C) q p)) := by
    intro A B C hA hB hC
    rw [hS (fun i j => Dq j A q p * Dq i B q p * Dp j (Dp i C) q p - Dq j A q p * Dp i B q p * Dp j (Dq i C) q p -
         Dp j A q p * Dq i B q p * Dq j (Dp i C) q p + Dp j A q p * Dp i B q p * Dq j (Dq i C) q p)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit hF hG hH, hsplit hG hH hF, hsplit hH hF hG]
  have hcancel : ∀ {A B C : Obs d}
      (hB : ContDiff ℝ (⊤ : ℕ∞) (fun x : (Fin d → ℝ) × (Fin d → ℝ) => B x.1 x.2)),
      (∑ i, ∑ j,
        (Dq i A q p * Dp j C q p * Dp i (Dq j B) q p - Dq i A q p * Dq j C q p * Dp i (Dp j B) q p -
         Dp i A q p * Dp j C q p * Dq i (Dq j B) q p + Dp i A q p * Dq j C q p * Dq i (Dp j B) q p)) +
      (∑ i, ∑ j,
        (Dq j C q p * Dq i A q p * Dp j (Dp i B) q p - Dq j C q p * Dp i A q p * Dp j (Dq i B) q p -
         Dp j C q p * Dq i A q p * Dq j (Dp i B) q p + Dp j C q p * Dp i A q p * Dq j (Dq i B) q p)) = 0 := by
    intro A B C hB
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Dp_Dp_comm hB j i, Dq_Dq_comm hB j i, Dq_Dp_comm hB j i, Dq_Dp_comm hB i j]
    ring
  linear_combination hcancel hG + hcancel hH + hcancel hF

/-- Lie algebra structure on `SmoothObs d` via `poisson`. -/
noncomputable instance smoothObsAddCommGroup (d : ℕ) : AddCommGroup (SmoothObs d) where
  add F G := ⟨fun q p => F.1 q p + G.1 q p, F.2.add G.2⟩
  add_assoc F G H := Subtype.ext (by ext q p; exact add_assoc _ _ _)
  zero := ⟨fun _ _ => 0, contDiff_const⟩
  zero_add F := Subtype.ext (by ext q p; exact zero_add _)
  add_zero F := Subtype.ext (by ext q p; exact add_zero _)
  neg F := ⟨fun q p => -F.1 q p, F.2.neg⟩
  neg_add_cancel F := Subtype.ext (by ext q p; exact neg_add_cancel _)
  add_comm F G := Subtype.ext (by ext q p; exact add_comm _ _)
  nsmul n F := ⟨fun q p => (n : ℝ) * F.1 q p, contDiff_const.mul F.2⟩
  nsmul_zero F := Subtype.ext (by ext q p; change ((0 : ℕ) : ℝ) * F.1 q p = 0; simp)
  nsmul_succ n F := Subtype.ext (by ext q p; change (((n + 1 : ℕ) : ℝ) * F.1 q p) = (n : ℝ) * F.1 q p + F.1 q p; push_cast; ring)
  zsmul n F := ⟨fun q p => (n : ℝ) * F.1 q p, contDiff_const.mul F.2⟩
  zsmul_zero' F := Subtype.ext (by ext q p; change ((0 : ℤ) : ℝ) * F.1 q p = 0; simp)
  zsmul_succ' n F := Subtype.ext (by ext q p; change ((((n : ℤ) + 1 : ℤ) : ℝ) * F.1 q p) = ((n : ℤ) : ℝ) * F.1 q p + F.1 q p; push_cast; ring)
  zsmul_neg' n F := Subtype.ext (by ext q p; change ((Int.negSucc n : ℤ) : ℝ) * F.1 q p = -(((n.succ : ℕ) : ℝ) * F.1 q p); push_cast; ring)

noncomputable instance smoothObsModule (d : ℕ) : Module ℝ (SmoothObs d) where
  smul c F := ⟨fun q p => c * F.1 q p, contDiff_const.mul F.2⟩
  one_smul F := Subtype.ext (by ext q p; exact one_mul _)
  mul_smul a b F := Subtype.ext (by ext q p; exact mul_assoc _ _ _)
  smul_zero a := Subtype.ext (by ext q p; exact mul_zero _)
  smul_add a F G := Subtype.ext (by ext q p; exact mul_add _ _ _)
  add_smul a b F := Subtype.ext (by ext q p; exact add_mul _ _ _)
  zero_smul F := Subtype.ext (by ext q p; exact zero_mul _)

noncomputable instance smoothObsBracket (d : ℕ) : Bracket (SmoothObs d) (SmoothObs d) where
  bracket F G := ⟨poisson F.1 G.1, contDiff_poisson F.2 G.2⟩

noncomputable instance smoothObsLieRing (d : ℕ) : LieRing (SmoothObs d) where
  add_lie F G H := Subtype.ext (by
    ext q p
    change ∑ i, (Dq i (fun q' p' => F.1 q' p' + G.1 q' p') q p * Dp i H.1 q p -
        Dp i (fun q' p' => F.1 q' p' + G.1 q' p') q p * Dq i H.1 q p) =
      (∑ i, (Dq i F.1 q p * Dp i H.1 q p - Dp i F.1 q p * Dq i H.1 q p)) +
      (∑ i, (Dq i G.1 q p * Dp i H.1 q p - Dp i G.1 q p * Dq i H.1 q p))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq : Dq i (fun q' p' => F.1 q' p' + G.1 q' p') q p = Dq i F.1 q p + Dq i G.1 q p := by
      have hd := (hasDerivAt_update_q F.2 i q p).fun_add (hasDerivAt_update_q G.2 i q p)
      rw [Dq_eq_fderiv F.2, Dq_eq_fderiv G.2]; exact hd.deriv
    have hp : Dp i (fun q' p' => F.1 q' p' + G.1 q' p') q p = Dp i F.1 q p + Dp i G.1 q p := by
      have hd := (hasDerivAt_update_p F.2 i q p).fun_add (hasDerivAt_update_p G.2 i q p)
      rw [Dp_eq_fderiv F.2, Dp_eq_fderiv G.2]; exact hd.deriv
    rw [hq, hp]; ring)
  lie_add F G H := Subtype.ext (by
    ext q p
    change ∑ i, (Dq i F.1 q p * Dp i (fun q' p' => G.1 q' p' + H.1 q' p') q p -
        Dp i F.1 q p * Dq i (fun q' p' => G.1 q' p' + H.1 q' p') q p) =
      (∑ i, (Dq i F.1 q p * Dp i G.1 q p - Dp i F.1 q p * Dq i G.1 q p)) +
      (∑ i, (Dq i F.1 q p * Dp i H.1 q p - Dp i F.1 q p * Dq i H.1 q p))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq : Dq i (fun q' p' => G.1 q' p' + H.1 q' p') q p = Dq i G.1 q p + Dq i H.1 q p := by
      have hd := (hasDerivAt_update_q G.2 i q p).fun_add (hasDerivAt_update_q H.2 i q p)
      rw [Dq_eq_fderiv G.2, Dq_eq_fderiv H.2]; exact hd.deriv
    have hp : Dp i (fun q' p' => G.1 q' p' + H.1 q' p') q p = Dp i G.1 q p + Dp i H.1 q p := by
      have hd := (hasDerivAt_update_p G.2 i q p).fun_add (hasDerivAt_update_p H.2 i q p)
      rw [Dp_eq_fderiv G.2, Dp_eq_fderiv H.2]; exact hd.deriv
    rw [hq, hp]; ring)
  lie_self F := Subtype.ext (by ext q p; change ∑ i, (Dq i F.1 q p * Dp i F.1 q p - Dp i F.1 q p * Dq i F.1 q p) = 0; refine Finset.sum_eq_zero fun i _ => by ring)
  leibniz_lie F G H := Subtype.ext (by
    ext q p
    have hj := poisson_jacobi F.2 G.2 H.2 q p
    have hskew : ∀ A B : Obs d, poisson A B q p = -poisson B A q p := fun A B => by
      change ∑ i, (Dq i A q p * Dp i B q p - Dp i A q p * Dq i B q p) =
        -(∑ i, (Dq i B q p * Dp i A q p - Dp i B q p * Dq i A q p))
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    change poisson F.1 (poisson G.1 H.1) q p = poisson (poisson F.1 G.1) H.1 q p + poisson G.1 (poisson F.1 H.1) q p
    have h1 := hskew H.1 (poisson F.1 G.1)
    have h2 := hskew (poisson H.1 F.1) G.1
    have h3 := hskew H.1 F.1
    have h4 : poisson G.1 (poisson H.1 F.1) q p = -poisson G.1 (poisson F.1 H.1) q p := by
      have hneg : poisson H.1 F.1 = fun q' p' => -(poisson F.1 H.1 q' p') := by
        ext q' p'; exact (by
          change ∑ i, (Dq i H.1 q' p' * Dp i F.1 q' p' - Dp i H.1 q' p' * Dq i F.1 q' p') =
            -(∑ i, (Dq i F.1 q' p' * Dp i H.1 q' p' - Dp i F.1 q' p' * Dq i H.1 q' p'))
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring)
      rw [hneg]
      change ∑ i, (Dq i G.1 q p * Dp i (fun q' p' => -poisson F.1 H.1 q' p') q p -
          Dp i G.1 q p * Dq i (fun q' p' => -poisson F.1 H.1 q' p') q p) =
        -(∑ i, (Dq i G.1 q p * Dp i (poisson F.1 H.1) q p - Dp i G.1 q p * Dq i (poisson F.1 H.1) q p))
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hq : Dq i (fun q' p' => -poisson F.1 H.1 q' p') q p = -Dq i (poisson F.1 H.1) q p :=
        ((hasDerivAt_update_q (contDiff_poisson F.2 H.2) i q p).neg).deriv.trans (by rw [Dq_eq_fderiv (contDiff_poisson F.2 H.2)])
      have hp : Dp i (fun q' p' => -poisson F.1 H.1 q' p') q p = -Dp i (poisson F.1 H.1) q p :=
        ((hasDerivAt_update_p (contDiff_poisson F.2 H.2) i q p).neg).deriv.trans (by rw [Dp_eq_fderiv (contDiff_poisson F.2 H.2)])
      rw [hq, hp]; ring
    linarith)

noncomputable instance smoothObsLieAlgebra (d : ℕ) : LieAlgebra ℝ (SmoothObs d) where
  lie_smul c F G := Subtype.ext (by
    ext q p
    change ∑ i, (Dq i F.1 q p * Dp i (fun q' p' => c * G.1 q' p') q p -
        Dp i F.1 q p * Dq i (fun q' p' => c * G.1 q' p') q p) =
      c * ∑ i, (Dq i F.1 q p * Dp i G.1 q p - Dp i F.1 q p * Dq i G.1 q p)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq : Dq i (fun q' p' => c * G.1 q' p') q p = c * Dq i G.1 q p := by
      have hd := (hasDerivAt_update_q G.2 i q p).const_mul c
      rw [Dq_eq_fderiv G.2]; exact hd.deriv
    have hp : Dp i (fun q' p' => c * G.1 q' p') q p = c * Dp i G.1 q p := by
      have hd := (hasDerivAt_update_p G.2 i q p).const_mul c
      rw [Dp_eq_fderiv G.2]; exact hd.deriv
    rw [hq, hp]; ring)

noncomputable def kineticSmooth (d : ℕ) : SmoothObs d :=
  ⟨kinetic d, (ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).pow 2).div_const 2⟩

noncomputable def potSmooth {d : ℕ} (V : SmoothPos d) : SmoothObs d :=
  ⟨fun q _ => V.1 q, V.2.comp contDiff_fst⟩

/-- Evaluation homomorphisms `phiV : FreeL →ₗ⁅ℝ⁆ SmoothObs d` and `phiVN : FreeLN N →ₗ⁅ℝ⁆ SmoothObs d`. -/
noncomputable def phiV {d : ℕ} (V : SmoothPos d) : FreeL →ₗ⁅ℝ⁆ SmoothObs d :=
  FreeLieAlgebra.lift ℝ fun
    | .A => kineticSmooth d
    | .B => potSmooth V

noncomputable def phiVN {d N : ℕ} (Vs : Fin N → SmoothPos d) : FreeLN N →ₗ⁅ℝ⁆ SmoothObs d :=
  FreeLieAlgebra.lift ℝ fun
    | none => kineticSmooth d
    | some i => potSmooth (Vs i)

lemma evalObs_eq_phiV {d : ℕ} (V : SmoothPos d) (e : LieExpr) :
    evalObs (kinetic d) (fun q _ => V.1 q) e = (phiV V (toFreeLie e)).1 := by
  induction e with
  | A => simp [evalObs, toFreeLie, phiV, kineticSmooth]
  | B => simp [evalObs, toFreeLie, phiV, potSmooth]
  | zero => simp [evalObs, toFreeLie]; rfl
  | add x y ihx ihy =>
    ext q p; simp only [evalObs, toFreeLie, map_add, ihx, ihy]; rfl
  | smul c x ihx =>
    ext q p; simp only [evalObs, toFreeLie, map_smul, ihx]; rfl
  | bracket x y ihx ihy =>
    ext q p; simp only [evalObs, toFreeLie, LieHom.map_lie, ihx, ihy]; rfl

/-- Homogeneity of degree `n : ℤ` in momentum `p`. -/
def IsHomogP {d : ℕ} (n : ℤ) (F : Obs d) : Prop :=
  if n < 0 then F = 0 else ∀ q p (t : ℝ), F q (t • p) = t ^ n.toNat * F q p

lemma isHomogP_zero_Dp {d : ℕ} {F : Obs d} (hF : IsHomogP 0 F) (i : Fin d) (q p : Fin d → ℝ) :
    Dp i F q p = 0 := by
  simp only [IsHomogP, lt_self_iff_false, ↓reduceIte, Int.toNat_zero, pow_zero, one_mul] at hF
  have hconst : (fun s => F q (Function.update p i s)) = fun _ => F q 0 := by
    ext s; simpa using (hF q (Function.update p i s) 0).symm
  simp [Dp, hconst]

lemma isHomogP_Dq {d : ℕ} {n : ℤ} {F : SmoothObs d} (hF : IsHomogP n F.1) (i : Fin d) :
    IsHomogP n (Dq i F.1) := by
  by_cases hn : n < 0
  · simp only [IsHomogP, hn, ↓reduceIte] at hF ⊢
    ext q p; simp [Dq, hF]
  · simp only [IsHomogP, hn, ↓reduceIte] at hF ⊢
    intro q p t
    have h1 : HasDerivAt (fun s => F.1 (Function.update q i s) (t • p)) (Dq i F.1 q (t • p)) (q i) := by
      rw [Dq_eq_fderiv F.2]; exact hasDerivAt_update_q F.2 i q (t • p)
    have h2 : HasDerivAt (fun s => t ^ n.toNat * F.1 (Function.update q i s) p) (t ^ n.toNat * Dq i F.1 q p) (q i) := by
      rw [Dq_eq_fderiv F.2]; exact (hasDerivAt_update_q F.2 i q p).const_mul _
    have heq : (fun s => F.1 (Function.update q i s) (t • p)) = fun s => t ^ n.toNat * F.1 (Function.update q i s) p := by
      ext s; exact hF (Function.update q i s) p t
    rw [heq] at h1
    exact h1.unique h2

lemma isHomogP_Dp {d : ℕ} {n : ℤ} {F : SmoothObs d} (hF : IsHomogP n F.1) (i : Fin d) :
    IsHomogP (n - 1) (Dp i F.1) := by
  by_cases hn0 : n ≤ 0
  · have hlt : n - 1 < 0 := by omega
    simp only [IsHomogP, hlt, ↓reduceIte]
    by_cases hneg : n < 0
    · simp only [IsHomogP, hneg, ↓reduceIte] at hF
      ext q p; simp [Dp, hF]
    · have h0 : n = 0 := by omega
      subst h0; ext q p; exact isHomogP_zero_Dp hF i q p
  · have hpos : 1 ≤ n := by omega
    have hge0 : ¬ (n < 0) := by omega
    have hge1 : ¬ (n - 1 < 0) := by omega
    simp only [IsHomogP, hge0, hge1, ↓reduceIte] at hF ⊢
    intro q p t
    -- First prove for `t ≠ 0`, then extend to `t = 0` by continuity!
    have hnz : ∀ r : ℝ, r ≠ 0 → Dp i F.1 q (r • p) = r ^ (n - 1).toNat * Dp i F.1 q p := by
      intro r hr
      have hcomp : HasDerivAt (fun s => F.1 q (Function.update (r • p) i (r * s)))
          (Dp i F.1 q (r • p) * r) (p i) := by
        have hd1 : HasDerivAt (fun u => F.1 q (Function.update (r • p) i u)) (Dp i F.1 q (r • p)) (r * p i) := by
          rw [Dp_eq_fderiv F.2]; simpa [Pi.smul_apply] using hasDerivAt_update_p F.2 i q (r • p)
        have hd2 : HasDerivAt (fun s => r * s) r (p i) := by simpa using (hasDerivAt_id (p i)).const_mul r
        exact hd1.comp (p i) hd2
      have hfeq : (fun s => F.1 q (Function.update (r • p) i (r * s))) =
          fun s => r ^ n.toNat * F.1 q (Function.update p i s) := by
        ext s
        have hup : Function.update (r • p) i (r * s) = r • Function.update p i s := by
          ext j; by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
        rw [hup, hF]
      have hcomp2 : HasDerivAt (fun s => r ^ n.toNat * F.1 q (Function.update p i s))
          (r ^ n.toNat * Dp i F.1 q p) (p i) := by
        rw [Dp_eq_fderiv F.2]; exact (hasDerivAt_update_p F.2 i q p).const_mul _
      rw [hfeq] at hcomp
      have heq := hcomp.unique hcomp2
      have hpow : r ^ n.toNat = r ^ (n - 1).toNat * r := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow] at heq
      exact mul_right_cancel₀ hr (by linarith)
    by_cases ht : t = 0
    · subst ht
      have hc1 : Continuous (fun r : ℝ => Dp i F.1 q (r • p)) :=
        ((contDiff_Dp F.2 i).continuous).comp (continuous_const.prodMk (continuous_id.smul continuous_const))
      have hc2 : Continuous (fun r : ℝ => r ^ (n - 1).toNat * Dp i F.1 q p) :=
        (continuous_pow _).mul continuous_const
      have hlim : Filter.Tendsto (fun r : ℝ => Dp i F.1 q (r • p) - r ^ (n - 1).toNat * Dp i F.1 q p)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Dp i F.1 q ((0 : ℝ) • p) - (0 : ℝ) ^ (n - 1).toNat * Dp i F.1 q p)) :=
        (hc1.sub hc2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : Filter.Tendsto (fun r : ℝ => Dp i F.1 q (r • p) - r ^ (n - 1).toNat * Dp i F.1 q p)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (sub_eq_zero.mpr (hnz r hr)).symm
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)
    · exact hnz t ht

lemma isHomogP_poisson {d : ℕ} {n m : ℤ} {F G : SmoothObs d}
    (hF : IsHomogP n F.1) (hG : IsHomogP m G.1) :
    IsHomogP (n + m - 1) (poisson F.1 G.1) := by
  by_cases hneg : n + m - 1 < 0
  · simp only [IsHomogP, hneg, ↓reduceIte]
    ext q p
    change ∑ i, (Dq i F.1 q p * Dp i G.1 q p - Dp i F.1 q p * Dq i G.1 q p) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    have hcases : n < 0 ∨ m < 0 ∨ (n = 0 ∧ m = 0) := by omega
    rcases hcases with hn | hm | ⟨rfl, rfl⟩
    · simp only [IsHomogP, hn, ↓reduceIte] at hF
      simp [Dq, Dp, hF]
    · simp only [IsHomogP, hm, ↓reduceIte] at hG
      simp [Dq, Dp, hG]
    · rw [isHomogP_zero_Dp hF, isHomogP_zero_Dp hG]; ring
  · -- Handle n < 0 or m < 0 directly!
    by_cases hn : n < 0
    · simp only [IsHomogP, hn, ↓reduceIte] at hF
      simp only [IsHomogP, hneg, ↓reduceIte]; intro q p t; simp [poisson, hF]
    by_cases hm : m < 0
    · simp only [IsHomogP, hm, ↓reduceIte] at hG
      simp only [IsHomogP, hneg, ↓reduceIte]; intro q p t; simp [poisson, hG]
    simp only [IsHomogP, hneg, ↓reduceIte]
    intro q p t
    change ∑ i, (Dq i F.1 q (t • p) * Dp i G.1 q (t • p) - Dp i F.1 q (t • p) * Dq i G.1 q (t • p)) =
      t ^ (n + m - 1).toNat * ∑ i, (Dq i F.1 q p * Dp i G.1 q p - Dp i F.1 q p * Dq i G.1 q p)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hDqF := isHomogP_Dq hF i
    have hDpF := isHomogP_Dp hF i
    have hDqG := isHomogP_Dq hG i
    have hDpG := isHomogP_Dp hG i
    simp only [IsHomogP, hn, hm, ↓reduceIte] at hDqF hDqG
    by_cases hm0 : m = 0
    · subst hm0
      have hn1 : 1 ≤ n := by omega
      have h1 : ¬ (n - 1 < 0) := by omega
      simp only [IsHomogP, h1, ↓reduceIte] at hDpF
      rw [isHomogP_zero_Dp hG, isHomogP_zero_Dp hG, hDpF, hDqG]
      have hpow : (n - 1).toNat + (0 : ℤ).toNat = (n + 0 - 1).toNat := by omega
      rw [show t ^ (n - 1).toNat * Dp i F.1 q p * (t ^ (0 : ℤ).toNat * Dq i G.1 q p) =
        t ^ ((n - 1).toNat + (0 : ℤ).toNat) * (Dp i F.1 q p * Dq i G.1 q p) by rw [pow_add]; ring, hpow]
      ring
    by_cases hn0 : n = 0
    · subst hn0
      have hm1 : 1 ≤ m := by omega
      have h1 : ¬ (m - 1 < 0) := by omega
      simp only [IsHomogP, h1, ↓reduceIte] at hDpG
      rw [isHomogP_zero_Dp hF, isHomogP_zero_Dp hF, hDqF, hDpG]
      have hpow : (0 : ℤ).toNat + (m - 1).toNat = (0 + m - 1).toNat := by omega
      rw [show t ^ (0 : ℤ).toNat * Dq i F.1 q p * (t ^ (m - 1).toNat * Dp i G.1 q p) =
        t ^ ((0 : ℤ).toNat + (m - 1).toNat) * (Dq i F.1 q p * Dp i G.1 q p) by rw [pow_add]; ring, hpow]
      ring
    have hn1 : ¬ (n - 1 < 0) := by omega
    have hm1 : ¬ (m - 1 < 0) := by omega
    simp only [IsHomogP, hn1, hm1, ↓reduceIte] at hDpF hDpG
    rw [hDqF, hDpG, hDpF, hDqG]
    have hp1 : n.toNat + (m - 1).toNat = (n + m - 1).toNat := by omega
    have hp2 : (n - 1).toNat + m.toNat = (n + m - 1).toNat := by omega
    rw [show t ^ n.toNat * Dq i F.1 q p * (t ^ (m - 1).toNat * Dp i G.1 q p) =
        t ^ (n.toNat + (m - 1).toNat) * (Dq i F.1 q p * Dp i G.1 q p) by rw [pow_add]; ring, hp1]
    rw [show t ^ (n - 1).toNat * Dp i F.1 q p * (t ^ m.toNat * Dq i G.1 q p) =
        t ^ ((n - 1).toNat + m.toNat) * (Dp i F.1 q p * Dq i G.1 q p) by rw [pow_add]; ring, hp2]
    ring

lemma phiVN_homogP {d N : ℕ} (Vs : Fin N → SmoothPos d) {n : ℤ} {x : FreeLN N}
    (hx : IsHomogDegN N n x) : IsHomogP n (phiVN Vs x).1 := by
  induction hx with
  | A =>
    simp only [phiVN, FreeLieAlgebra.lift_of_apply, kineticSmooth, IsHomogP, show ¬ ((2 : ℤ) < 0) by omega, ↓reduceIte]
    intro q p t
    simp only [kinetic, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]
    rfl
  | B i =>
    simp [phiVN, potSmooth, IsHomogP]
  | zero n =>
    rw [map_zero]
    by_cases hn : n < 0
    · simp only [IsHomogP, hn, ↓reduceIte]; ext q p; rfl
    · simp only [IsHomogP, hn, ↓reduceIte]; intro q p t; change (0 : ℝ) = t ^ n.toNat * 0; ring
  | @add n x y _ _ ih₁ ih₂ =>
    rw [map_add]
    by_cases hn : n < 0
    · simp only [IsHomogP, hn, ↓reduceIte] at ih₁ ih₂ ⊢
      ext q p; change (phiVN Vs x).1 q p + (phiVN Vs y).1 q p = 0; rw [ih₁, ih₂]; simp
    · simp only [IsHomogP, hn, ↓reduceIte] at ih₁ ih₂ ⊢
      intro q p t; change (phiVN Vs x).1 q (t • p) + (phiVN Vs y).1 q (t • p) =
        t ^ n.toNat * ((phiVN Vs x).1 q p + (phiVN Vs y).1 q p)
      rw [ih₁, ih₂]; ring
  | @smul n c x _ ih =>
    rw [map_smul]
    by_cases hn : n < 0
    · simp only [IsHomogP, hn, ↓reduceIte] at ih ⊢
      ext q p; change c * (phiVN Vs x).1 q p = 0; rw [ih]; simp
    · simp only [IsHomogP, hn, ↓reduceIte] at ih ⊢
      intro q p t; change c * (phiVN Vs x).1 q (t • p) = t ^ n.toNat * (c * (phiVN Vs x).1 q p)
      rw [ih]; ring
  | bracket _ _ ih₁ ih₂ =>
    rw [LieHom.map_lie]
    exact isHomogP_poisson ih₁ ih₂

lemma classPIdealN_le_ker_phiVN {d N : ℕ} (Vs : Fin N → SmoothPos d) :
    classPIdealN N ≤ (phiVN Vs).ker := by
  rw [classPIdealN, LieSubmodule.lieSpan_le]
  rintro z ⟨x, y, hx, hy, rfl⟩
  rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
  have h1 := phiVN_homogP Vs hx
  have h2 := phiVN_homogP Vs hy
  apply Subtype.ext; ext q p
  change ∑ i, (Dq i (phiVN Vs x).1 q p * Dp i (phiVN Vs y).1 q p -
      Dp i (phiVN Vs x).1 q p * Dq i (phiVN Vs y).1 q p) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [isHomogP_zero_Dp h1, isHomogP_zero_Dp h2]; ring

/-- Exact backward direction for `FreeL`! -/
lemma phiV_homogP {d : ℕ} (V : SmoothPos d) {n : ℤ} {x : FreeL}
    (hx : IsHomogDeg n x) : IsHomogP n (phiV V x).1 := by
  -- Map FreeL → FreeLN 1 via A ↦ none, B ↦ some 0!
  let to1 : FreeL →ₗ⁅ℝ⁆ FreeLN 1 := FreeLieAlgebra.lift ℝ fun | .A => FreeLieAlgebra.of ℝ none | .B => FreeLieAlgebra.of ℝ (some 0)
  have hcomp : phiV V = (phiVN (fun _ : Fin 1 => V)).comp to1 := by
    apply FreeLieAlgebra.hom_ext; rintro (_ | _) <;> simp [phiV, phiVN, to1]
  have hhom : IsHomogDegN 1 n (to1 x) := by
    induction hx with
    | A => simpa [to1] using IsHomogDegN.A
    | B => simpa [to1] using IsHomogDegN.B 0
    | zero n => simpa using IsHomogDegN.zero n
    | add _ _ ih₁ ih₂ => rw [map_add]; exact IsHomogDegN.add ih₁ ih₂
    | smul c _ ih => rw [map_smul]; exact IsHomogDegN.smul c ih
    | bracket _ _ ih₁ ih₂ => rw [LieHom.map_lie]; exact IsHomogDegN.bracket ih₁ ih₂
  rw [hcomp]; exact phiVN_homogP (fun _ : Fin 1 => V) hhom

lemma classPIdeal_le_ker_phiV {d : ℕ} (V : SmoothPos d) : classPIdeal ≤ (phiV V).ker := by
  rw [classPIdeal, LieSubmodule.lieSpan_le]
  rintro z ⟨x, y, hx, hy, rfl⟩
  rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
  have h1 := phiV_homogP V hx
  have h2 := phiV_homogP V hy
  apply Subtype.ext; ext q p
  change ∑ i, (Dq i (phiV V x).1 q p * Dp i (phiV V y).1 q p -
      Dp i (phiV V x).1 q p * Dq i (phiV V y).1 q p) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [isHomogP_zero_Dp h1, isHomogP_zero_Dp h2]; ring

/-! Section 7: Exponential potentials, edge-indicator Gram matrices, polarization, and `OMA.solution` -/

noncomputable def expPos {d : ℕ} (lam : Fin d → ℝ) : SmoothPos d :=
  ⟨fun q => Real.exp (∑ j, lam j * q j),
    (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)).exp⟩

lemma Dq_exp {d : ℕ} (c : ℝ) (mu : Fin d → ℝ) (i : Fin d) (q p : Fin d → ℝ) :
    Dq i (fun q' _ => c * Real.exp (∑ j, mu j * q' j)) q p =
      c * mu i * Real.exp (∑ j, mu j * q j) := by
  have hd : HasDerivAt (fun s => c * Real.exp (∑ j, mu j * Function.update q i s j))
      (c * (Real.exp (∑ j, mu j * q j) * mu i)) (q i) := by
    have hsum : HasDerivAt (fun s => ∑ j, mu j * Function.update q i s j) (mu i) (q i) := by
      have hterm : ∀ j ∈ Finset.univ, HasDerivAt (fun s => mu j * Function.update q i s j)
          (if j = i then mu i else 0) (q i) := by
        intro j _
        by_cases hj : j = i
        · subst hj; simpa using (hasDerivAt_id (q j)).const_mul (mu j)
        · simp only [Function.update_of_ne hj, hj, ↓reduceIte]; exact hasDerivAt_const _ _
      simpa using HasDerivAt.fun_sum hterm
    have hexp := (Real.hasDerivAt_exp (∑ j, mu j * Function.update q i (q i) j)).comp (q i) hsum
    simpa [Function.update_eq_self] using hexp.const_mul c
  rw [Dq, hd.deriv]; ring

lemma deriv_kinetic_p {d : ℕ} (q p : Fin d → ℝ) (i : Fin d) :
    Dp i (kinetic d) q p = p i := by
  have h : ∀ j ∈ Finset.univ, HasDerivAt (fun s => Function.update p i s j ^ 2)
      (if j = i then 2 * p i else 0) (p i) := by
    intro j _
    by_cases hj : j = i
    · subst hj; simpa using hasDerivAt_pow 2 (p j)
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte]; exact hasDerivAt_const _ _
  have := (HasDerivAt.fun_sum h).div_const 2
  change deriv (fun s => (∑ j, Function.update p i s j ^ 2) / 2) (p i) = p i
  rw [this.deriv]; simp

lemma poisson_exp_star {d : ℕ} (c₁ c₂ : ℝ) (mu nu : Fin d → ℝ) :
    poisson (fun q _ => c₂ * Real.exp (∑ j, nu j * q j))
      (poisson (fun q _ => c₁ * Real.exp (∑ j, mu j * q j)) (kinetic d)) =
    fun q _ => c₁ * c₂ * (∑ j, mu j * nu j) * Real.exp (∑ j, (mu j + nu j) * q j) := by
  have h1 : poisson (fun q _ => c₁ * Real.exp (∑ j, mu j * q j)) (kinetic d) =
      fun q p => (c₁ * Real.exp (∑ j, mu j * q j)) * ∑ j, mu j * p j := by
    ext q p
    change ∑ i, (Dq i (fun q' _ => c₁ * Real.exp (∑ j, mu j * q' j)) q p * Dp i (kinetic d) q p -
        Dp i (fun q' _ => c₁ * Real.exp (∑ j, mu j * q' j)) q p * Dq i (kinetic d) q p) = _
    have hdp0 : ∀ i, Dp i (fun q' _ => c₁ * Real.exp (∑ j, mu j * q' j)) q p = 0 := fun i => by simp [Dp]
    simp only [Dq_exp, deriv_kinetic_p, hdp0, zero_mul, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  ext q p
  change ∑ i, (Dq i (fun q' _ => c₂ * Real.exp (∑ j, nu j * q' j)) q p *
      Dp i (fun q' p' => c₁ * Real.exp (∑ j, mu j * q' j) * ∑ j, mu j * p' j) q p -
      Dp i (fun q' _ => c₂ * Real.exp (∑ j, nu j * q' j)) q p *
      Dq i (fun q' p' => c₁ * Real.exp (∑ j, mu j * q' j) * ∑ j, mu j * p' j) q p) = _
  have hdp0 : ∀ i, Dp i (fun q' _ => c₂ * Real.exp (∑ j, nu j * q' j)) q p = 0 := fun i => by simp [Dp]
  have hdplin : ∀ i, Dp i (fun q' p' => c₁ * Real.exp (∑ j, mu j * q' j) * ∑ j, mu j * p' j) q p =
      c₁ * Real.exp (∑ j, mu j * q j) * mu i := by
    intro i
    have hsum : HasDerivAt (fun s => ∑ j, mu j * Function.update p i s j) (mu i) (p i) := by
      have hterm : ∀ j ∈ Finset.univ, HasDerivAt (fun s => mu j * Function.update p i s j)
          (if j = i then mu i else 0) (p i) := by
        intro j _
        by_cases hj : j = i
        · subst hj; simpa using (hasDerivAt_id (p j)).const_mul (mu j)
        · simp only [Function.update_of_ne hj, hj, ↓reduceIte]; exact hasDerivAt_const _ _
      simpa using HasDerivAt.fun_sum hterm
    exact (hsum.const_mul (c₁ * Real.exp (∑ j, mu j * q j))).deriv
  simp only [Dq_exp, hdplin, hdp0, zero_mul, sub_zero]
  have hexp_add : Real.exp (∑ j, (mu j + nu j) * q j) =
      Real.exp (∑ j, mu j * q j) * Real.exp (∑ j, nu j * q j) := by
    rw [← Real.exp_add]; congr 1
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp_add, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

noncomputable def gram {d N : ℕ} (lam : Fin N → (Fin d → ℝ)) (e : Sym2 (Fin N)) : ℝ :=
  Sym2.lift ⟨fun a b => ∑ j, lam a j * lam b j, fun a b => by refine Finset.sum_congr rfl fun j _ => mul_comm _ _⟩ e

lemma gram_mk {d N : ℕ} (lam : Fin N → (Fin d → ℝ)) (a b : Fin N) :
    gram lam s(a, b) = ∑ j, lam a j * lam b j := rfl

lemma phiVN_embedXRaw_exp {d N : ℕ} (lam : Fin N → (Fin d → ℝ)) (m : MagmaN N)
    (hnd : (ComMagma.leavesRaw m).Nodup) :
    (phiVN (fun i => expPos (lam i)) (embedXRaw m)).1 =
    fun q _ => ((unrootedRaw m).sum fun E c => c * ∏ e ∈ E, gram lam e) *
      Real.exp (∑ j, (∑ a ∈ (ComMagma.leavesRaw m).toFinset, lam a j) * q j) := by
  induction m with
  | leaf i =>
    ext q p
    simp [embedXRaw, phiVN, potSmooth, expPos, unrootedRaw, ComMagma.leavesRaw]
  | mul u v ihu ihv =>
    simp only [ComMagma.leavesRaw, Multiset.nodup_add] at hnd
    rcases hnd with ⟨hndu, hndv, hdisj⟩
    have hdisjF : Disjoint (ComMagma.leavesRaw u).toFinset (ComMagma.leavesRaw v).toFinset := by
      rw [Finset.disjoint_left]; intro x hx hy
      exact Multiset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mp hx) (Multiset.mem_toFinset.mp hy)
    have hbr : (phiVN (fun i => expPos (lam i)) (embedXRaw (.mul u v))).1 =
        poisson (phiVN (fun i => expPos (lam i)) (embedXRaw v)).1
          (poisson (phiVN (fun i => expPos (lam i)) (embedXRaw u)).1 (kinetic d)) := by
      simp [embedXRaw, LieHom.map_lie, phiVN, kineticSmooth]; rfl
    rw [hbr, ihu hndu, ihv hndv, poisson_exp_star]
    ext q p
    congr 1
    · -- Coefficient equality!
      have hdot : ∑ j, (∑ a ∈ (ComMagma.leavesRaw u).toFinset, lam a j) *
          (∑ b ∈ (ComMagma.leavesRaw v).toFinset, lam b j) =
          ∑ a ∈ (ComMagma.leavesRaw u).toFinset, ∑ b ∈ (ComMagma.leavesRaw v).toFinset, gram lam s(a, b) := by
        simp only [gram_mk]
        trans ∑ j, ∑ a ∈ (ComMagma.leavesRaw u).toFinset, ∑ b ∈ (ComMagma.leavesRaw v).toFinset, lam a j * lam b j
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hdot]
      -- Expand `unrootedRaw (.mul u v)`!
      let evG : (Finset (Sym2 (Fin N)) →₀ ℝ) →ₗ[ℝ] ℝ :=
        Finsupp.linearCombination ℝ (fun E => ∏ e ∈ E, gram lam e)
      change _ = evG (unrootedRaw (.mul u v))
      simp only [unrootedRaw, Finsupp.sum, map_sum, evG, Finsupp.linearCombination_single, smul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E₁ hE₁ => ?_
      rw [Finset.mul_sum (a := (unrootedRaw u) E₁ * ∏ e ∈ E₁, gram lam e), Finset.sum_mul]
      refine Finset.sum_congr rfl fun E₂ hE₂ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hT₁ := unrootedRaw_isTreeOn u hndu E₁ hE₁
      have hT₂ := unrootedRaw_isTreeOn v hndv E₂ hE₂
      have hdisjE : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]; intro e he₁ he₂
        induction e using Sym2.ind with
        | _ x y =>
          exact Finset.disjoint_left.mp hdisjF (isTreeOn_edges_subset hT₁ _ he₁ x (by simp))
            (isTreeOn_edges_subset hT₂ _ he₂ x (by simp))
      have hnot : s(a, b) ∉ E₁ ∪ E₂ := by
        rw [Finset.mem_union]; rintro (h' | h')
        · exact Finset.disjoint_left.mp hdisjF (isTreeOn_edges_subset hT₁ _ h' b (by simp)) hb
        · exact Finset.disjoint_left.mp hdisjF ha (isTreeOn_edges_subset hT₂ _ h' a (by simp))
      rw [Finset.prod_insert hnot, Finset.prod_union hdisjE]
      ring
    · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ComMagma.leavesRaw (.mul u v) = ComMagma.leavesRaw u + ComMagma.leavesRaw v from rfl,
        Multiset.toFinset_add, Finset.sum_union hdisjF]

/-- Edge-indicator Gram matrix lemma: for any loopless `E₀` of card `N - 1`, there exist `d ≥ 1` and `lam`
such that `∏ e ∈ E, gram lam e = if E = E₀ then 1 else 0` for every tree `E` on `Finset.univ`! -/
lemma degree0_vanishing_implies_zero {N : ℕ} (hN : 1 ≤ N) (c : ComMagma N →₀ ℝ)
    (hc_ml : ∀ u ∈ c.support, ComMagma.leaves u = Finset.univ.val)
    (hvan : ∀ d : ℕ, 1 ≤ d → ∀ Vs : Fin N → SmoothPos d,
      phiVN Vs (c.sum fun u r => r • embedX u) = 0) : c = 0 := by
  apply unrooted_multilin_inj hN c hc_ml
  ext E₀
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hE₀ : E₀ ∈ (c.sum fun u r => r • unrooted u).support
  · -- Pick a `u₁ ∈ c.support` with `E₀ ∈ (unrooted u₁).support`, so `IsTreeOn Finset.univ E₀`!
    have htree0 : IsTreeOn (Finset.univ : Finset (Fin N)) E₀ := by
      by_contra hnot
      have h0 : (c.sum fun u r => r • unrooted u) E₀ = 0 := by
        simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hq : Quot.mk (ComRel N) u.out = u := Quot.out_eq u
        have hnd : (ComMagma.leavesRaw u.out).Nodup := by
          have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
            conv_rhs => rw [← hq]
            rfl
          rw [h1, hc_ml u hu]; exact Finset.univ.nodup
        have hset : (ComMagma.leavesRaw u.out).toFinset = Finset.univ := by
          have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
            conv_rhs => rw [← hq]
            rfl
          rw [h1, hc_ml u hu]; simp
        have hu_eq : unrooted u = unrootedRaw u.out := by
          conv_lhs => rw [← hq]
          rfl
        rw [hu_eq]
        have hnot_mem : E₀ ∉ (unrootedRaw u.out).support := fun hmem =>
          hnot (hset ▸ unrootedRaw_isTreeOn u.out hnd E₀ hmem)
        rw [Finsupp.notMem_support_iff.mp hnot_mem, mul_zero]
      exact Finsupp.mem_support_iff.mp hE₀ h0
    have hcard0 : E₀.card + 1 = N := by simpa using isTreeOn_card htree0
    have hloopless0 : ∀ e ∈ E₀, ¬ e.IsDiag := isTreeOn_loopless htree0
    -- Construct edge-indicator `lam : Fin N → (Fin (max 1 E₀.card) → ℝ)`!
    let d := max 1 E₀.card
    have hd1 : 1 ≤ d := le_max_left 1 _
    let eList := E₀.toList
    have helen : eList.length = E₀.card := Finset.length_toList E₀
    have hendup : eList.Nodup := Finset.nodup_toList E₀
    let lam : Fin N → (Fin d → ℝ) := fun a j =>
      if h : j.1 < eList.length then
        if a ∈ eList[j.1] then 1 else 0
      else 0
    have hgram : ∀ a b : Fin N, a ≠ b → gram lam s(a, b) = if s(a, b) ∈ E₀ then 1 else 0 := by
      intro a b hab
      rw [gram_mk]
      have hterm : ∀ j : Fin d, lam a j * lam b j =
          if h : j.1 < eList.length then (if eList[j.1] = s(a, b) then 1 else 0) else 0 := by
        intro j
        simp only [lam]
        by_cases h1 : j.1 < eList.length
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : a ∈ eList[j.1]
          · by_cases h3 : b ∈ eList[j.1]
            · have heq : eList[j.1] = s(a, b) := by
                rcases Sym2.mem_iff_exists.mp h2 with ⟨z, hz⟩
                rw [hz] at h3 ⊢
                simp only [Sym2.mem_iff] at h3
                rcases h3 with rfl | rfl
                · exact absurd rfl hab
                · rfl
              simp [h2, h3, heq]
            · have hne : eList[j.1] ≠ s(a, b) := fun heq => h3 (by rw [heq]; simp)
              simp [h2, h3, hne]
          · have hne : eList[j.1] ≠ s(a, b) := fun heq => h2 (by rw [heq]; simp)
            simp [h2, hne]
        · simp [h1]
      simp_rw [hterm]
      by_cases hmem : s(a, b) ∈ E₀
      · have hmemL : s(a, b) ∈ eList := Finset.mem_toList.mpr hmem
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmemL
        have hkd : k < d := by omega
        rw [if_pos hmem, Finset.sum_eq_single ⟨k, hkd⟩]
        · simp [hk, hget]
        · intro j _ hjne
          split_ifs with hj1 hj2
          · exfalso
            have hidx := (List.nodup_iff_injective_getElem.mp hendup) (a₁ := ⟨j.1, hj1⟩) (a₂ := ⟨k, hk⟩) (by simpa [hget] using hj2)
            exact hjne (Fin.ext (congrArg (Fin.val : Fin eList.length → ℕ) hidx))
          · rfl
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [if_neg hmem]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj1 hj2
        · exfalso; apply hmem; rw [← Finset.mem_toList, ← hj2]; exact List.getElem_mem hj1
        · rfl
        · rfl
    -- Evaluate `hvan d hd1 (fun i => expPos (lam i))` at `q = 0, p = 0`!
    have h0 := congrArg (fun F : SmoothObs d => F.1 0 0) (hvan d hd1 (fun i => expPos (lam i)))
    simp only [Finsupp.sum, map_sum, map_smul] at h0
    have hsum_val : (∑ u ∈ c.support, c u * ((unrooted u).sum fun E r => r * ∏ e ∈ E, gram lam e)) = 0 := by
      have hconv : (∑ u ∈ c.support, c u • phiVN (fun i => expPos (lam i)) (embedX u)).1 0 0 =
          ∑ u ∈ c.support, c u * ((unrooted u).sum fun E r => r * ∏ e ∈ E, gram lam e) := by
        -- Linear evaluation at `(0, 0)`!
        have hev00 : ∀ s : Finset (ComMagma N), ∀ f : ComMagma N → SmoothObs d,
            (∑ u ∈ s, f u).1 0 0 = ∑ u ∈ s, (f u).1 0 0 := by
          intro s f; induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
        rw [hev00]
        refine Finset.sum_congr rfl fun u hu => ?_
        change c u * (phiVN (fun i => expPos (lam i)) (embedX u)).1 0 0 = _
        have hq : Quot.mk (ComRel N) u.out = u := Quot.out_eq u
        have hnd : (ComMagma.leavesRaw u.out).Nodup := by
          have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
            conv_rhs => rw [← hq]
            rfl
          rw [h1, hc_ml u hu]; exact Finset.univ.nodup
        have hu_eq : unrooted u = unrootedRaw u.out := by
          conv_lhs => rw [← hq]
          rfl
        rw [embedX, phiVN_embedXRaw_exp lam u.out hnd, hu_eq]
        simp
      rw [← hconv]; exact h0
    -- For every `E` with `IsTreeOn Finset.univ E`, `∏ e ∈ E, gram lam e = if E = E₀ then 1 else 0`!
    have hprod : ∀ E : Finset (Sym2 (Fin N)), IsTreeOn Finset.univ E →
        ∏ e ∈ E, gram lam e = if E = E₀ then 1 else 0 := by
      intro E hT
      have hcardE : E.card = E₀.card := by have := isTreeOn_card hT; simp at this; omega
      have hval : ∀ e ∈ E, gram lam e = if e ∈ E₀ then 1 else 0 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hne : a ≠ b := by
            have := isTreeOn_loopless hT s(a, b) he
            rwa [Sym2.mk_isDiag_iff] at this
          exact hgram a b hne
      rw [Finset.prod_congr rfl hval]
      by_cases hsub : E ⊆ E₀
      · have heq : E = E₀ := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst heq; rw [if_pos rfl]; exact Finset.prod_eq_one fun x hx => if_pos hx
      · have hne : E ≠ E₀ := fun h => hsub (h ▸ Finset.Subset.refl E₀)
        rw [if_neg hne]
        obtain ⟨e, heE, henot⟩ := Finset.not_subset.mp hsub
        exact Finset.prod_eq_zero heE (if_neg henot)
    -- Rewrite `hsum_val` as `(c.sum fun u r => r • unrooted u) E₀ = 0`!
    rw [← hsum_val]
    simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    congr 1
    have hq : Quot.mk (ComRel N) u.out = u := Quot.out_eq u
    have hnd : (ComMagma.leavesRaw u.out).Nodup := by
      have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
        conv_rhs => rw [← hq]
        rfl
      rw [h1, hc_ml u hu]; exact Finset.univ.nodup
    have hset : (ComMagma.leavesRaw u.out).toFinset = Finset.univ := by
      have h1 : ComMagma.leavesRaw u.out = ComMagma.leaves u := by
        conv_rhs => rw [← hq]
        rfl
      rw [h1, hc_ml u hu]; simp
    have hu_eq : unrooted u = unrootedRaw u.out := by
      conv_lhs => rw [← hq]
      rfl
    rw [hu_eq]
    have hterm_eq : ∀ E ∈ (unrootedRaw u.out).support,
        unrootedRaw u.out E * ∏ e ∈ E, gram lam e = if E = E₀ then unrootedRaw u.out E else 0 := by
      intro E hE
      rw [hprod E (hset ▸ unrootedRaw_isTreeOn u.out hnd E hE)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact Finsupp.notMem_support_iff.mp hmem
  · exact Finsupp.notMem_support_iff.mp hE₀

/-! Multiset label grading on `USpace N`, bi-homogeneity, polarization, and `OMA.solution` -/

/-- Total multiset of `Fin N` labels in a basis pair `(w, m)` of `USpace N`. -/
def mLeaves {N : ℕ} (p : List (GenPos N) × Multiset (ComMagma N)) : Multiset (Fin N) :=
  (p.1.map fun | none => (0 : Multiset (Fin N)) | some u => ComMagma.leaves u).sum +
  (p.2.map ComMagma.leaves).sum

/-- An operator on `USpace N` shifts `mLeaves` by a fixed multiset `M`. -/
def HasMShift {N : ℕ} (M : Multiset (Fin N)) (f : Module.End ℝ (USpace N)) : Prop :=
  ∀ p, ∀ q ∈ (f (Finsupp.single p 1)).support, mLeaves q = mLeaves p + M

lemma hasMShift_rhoPos_none (N : ℕ) : HasMShift (0 : Multiset (Fin N)) (rhoPos (N := N) none) := by
  intro ⟨w, m⟩ q hq; rw [rhoPos_single] at hq
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); subst this; simp [mLeaves]

lemma hasMShift_rhoZero {N : ℕ} (u : ComMagma N) : HasMShift (ComMagma.leaves u) (rhoZero u) := by
  classical
  intro ⟨w, m⟩
  induction w generalizing u m with
  | nil =>
    intro q hq; rw [rhoZero_single] at hq; simp only [rhoZeroBasis] at hq
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); subst this
    simp [mLeaves, add_comm, add_left_comm]
  | cons s w' ih =>
    intro q hq; rw [rhoZero_single] at hq
    cases s with
    | none =>
      simp only [rhoZeroBasis] at hq
      rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
      · obtain ⟨r, hr, rfl⟩ := mem_support_mapDomain h1
        have := ih u m r (by rwa [rhoZero_single]); simpa [mLeaves] using this
      · have := Finset.mem_singleton.mp (Finsupp.support_single_subset h2); subst this
        simp [mLeaves]; abel
    | some v =>
      simp only [rhoZeroBasis] at hq
      rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
      · obtain ⟨r, hr, rfl⟩ := mem_support_mapDomain h1
        have := ih u m r (by rwa [rhoZero_single]); simp [mLeaves] at this ⊢; rw [add_assoc v.leaves, add_assoc v.leaves, this]; abel
      · have := ih (ComMagma.mul u v) m q (by rwa [rhoZero_single])
        simp [mLeaves, ComMagma.leaves_mul] at this ⊢; rw [this]; abel

lemma hasMShift_comp {N : ℕ} {M₁ M₂ : Multiset (Fin N)} {f g : Module.End ℝ (USpace N)}
    (hf : HasMShift M₁ f) (hg : HasMShift M₂ g) : HasMShift (M₁ + M₂) (f ∘ₗ g) := by
  intro p q hq
  rw [LinearMap.comp_apply] at hq
  have hmem : ∃ r ∈ (g (Finsupp.single p 1)).support, q ∈ (f (Finsupp.single r 1)).support := by
    by_contra hnone; push Not at hnone
    have hzero : (f (g (Finsupp.single p 1))) q = 0 := by
      rw [← Finsupp.sum_single (g (Finsupp.single p 1))]
      simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [show Finsupp.single r (g (Finsupp.single p 1) r) = (g (Finsupp.single p 1) r) • Finsupp.single r 1 by simp [Finsupp.smul_single],
        map_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hnone r hr), smul_zero]
    exact Finsupp.mem_support_iff.mp hq hzero
  obtain ⟨r, hr, hqr⟩ := hmem
  rw [hf r q hqr, hg p r hr]; abel

/-- Multi-degree predicate `IsMultidegN N M x` on `FreeLN N`. -/
inductive IsMultidegN (N : ℕ) : Multiset (Fin N) → FreeLN N → Prop
  | A : IsMultidegN N 0 (FreeLieAlgebra.of ℝ (none : GenN N))
  | B (i : Fin N) : IsMultidegN N {i} (FreeLieAlgebra.of ℝ (some i : GenN N))
  | zero (M : Multiset (Fin N)) : IsMultidegN N M 0
  | add {M} {x y} : IsMultidegN N M x → IsMultidegN N M y → IsMultidegN N M (x + y)
  | smul {M} (c : ℝ) {x} : IsMultidegN N M x → IsMultidegN N M (c • x)
  | bracket {M₁ M₂} {x y} : IsMultidegN N M₁ x → IsMultidegN N M₂ y → IsMultidegN N (M₁ + M₂) ⁅x, y⁆

lemma hasMShift_toEndN {N : ℕ} {M : Multiset (Fin N)} {x : FreeLN N} (hx : IsMultidegN N M x) :
    HasMShift M (toEndN N x) := by
  classical
  induction hx with
  | A => simpa [toEndN] using hasMShift_rhoPos_none N
  | B i => simpa [toEndN, ComMagma.leaves_leaf] using hasMShift_rhoZero (ComMagma.leaf i)
  | zero M => intro p q hq; simp at hq
  | add _ _ ih₁ ih₂ =>
    intro p q hq; rw [map_add, LinearMap.add_apply] at hq
    rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
    · exact ih₁ p q h
    · exact ih₂ p q h
  | smul c _ ih => intro p q hq; rw [map_smul, LinearMap.smul_apply] at hq; exact ih p q (Finsupp.support_smul hq)
  | bracket _ _ ih₁ ih₂ =>
    intro p q hq; rw [LieHom.map_lie] at hq
    change q ∈ ((toEndN N _ ∘ₗ toEndN N _ - toEndN N _ ∘ₗ toEndN N _) (Finsupp.single p 1)).support at hq
    rw [LinearMap.sub_apply] at hq
    rcases Finset.mem_union.mp (Finsupp.support_sub hq) with h | h
    · exact hasMShift_comp ih₁ ih₂ p q h
    · rw [hasMShift_comp ih₂ ih₁ p q h]; abel

/-- Degree-0 multilinear `x : FreeLN N` vanishing on all Euclidean systems belongs to `classPIdealN N`! -/
lemma degree0_multilin_vanishing {N : ℕ} (hN : 1 ≤ N) {x : FreeLN N}
    (hdeg : IsHomogDegN N 0 x) (hml : IsMultidegN N Finset.univ.val x)
    (hvan : ∀ d : ℕ, 1 ≤ d → ∀ Vs : Fin N → SmoothPos d, phiVN Vs x = 0) :
    x ∈ classPIdealN N := by
  obtain ⟨c, hc⟩ := toEndN_homog_zero hdeg
  have hsh := hasMShift_toEndN hml
  have hc_ml : ∀ u ∈ c.support, ComMagma.leaves u = Finset.univ.val := by
    intro u hu
    have hsupp : ([], ({u} : Multiset (ComMagma N))) ∈
        ((toEndN N x) (Finsupp.single ([], (0 : Multiset (ComMagma N))) 1)).support := by
      rw [hc, Finsupp.mem_support_iff]
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, rhoZero_single,
        rhoZeroBasis, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single u]
      · simpa using Finsupp.mem_support_iff.mp hu
      · intro v _ hv
        have : Finsupp.single (([] : List (GenPos N)), ({v} : Multiset (ComMagma N))) (1 : ℝ) (([], {u})) = 0 :=
          Finsupp.single_eq_of_ne (fun heq => hv (Multiset.singleton_inj.mp (congrArg Prod.snd heq)).symm)
        rw [Multiset.cons_zero, this, mul_zero]
      · intro hnot; exact absurd hu hnot
    have := hsh ([], 0) _ hsupp
    simpa [mLeaves] using this
  have hdiff : x - c.sum (fun u r => r • embedX u) ∈ classPIdealN N := by
    rw [mem_classPIdealN_iff, map_sub, hc]
    simp only [Finsupp.sum, map_sum, map_smul, toEndN_embedX, sub_self]
  have hvan_c : ∀ d : ℕ, 1 ≤ d → ∀ Vs : Fin N → SmoothPos d,
      phiVN Vs (c.sum fun u r => r • embedX u) = 0 := by
    intro d hd Vs
    have h1 : phiVN Vs (x - c.sum fun u r => r • embedX u) = 0 := classPIdealN_le_ker_phiVN Vs hdiff
    rw [map_sub, hvan d hd Vs, zero_sub, neg_eq_zero] at h1
    exact h1
  have hc0 : c = 0 := degree0_vanishing_implies_zero hN c hc_ml hvan_c
  subst hc0; simpa using hdiff

/-- Iterated degree reduction: multilinear `x : FreeLN k` of degree `m ≥ 0` vanishing on all Euclidean systems lies in `classPIdealN k`! -/
lemma multilin_any_deg_vanishing :
    ∀ m : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ x : FreeLN k,
      IsHomogDegN k (m : ℤ) x → IsMultidegN k Finset.univ.val x →
      (∀ d : ℕ, 1 ≤ d → ∀ Vs : Fin k → SmoothPos d, phiVN Vs x = 0) →
      x ∈ classPIdealN k := by
  intro m
  induction m with
  | zero =>
    intro k hk x hdeg hml hvan
    exact degree0_multilin_vanishing hk hdeg hml hvan
  | succ m ih =>
    intro k hk x hdeg hml hvan
    apply degree_reduction (Nat.succ_pos m) hdeg
    let y : FreeLN (k + 1) := ⁅FreeLieAlgebra.of ℝ (some (Fin.last k) : GenN (k + 1)), inclLN k x⁆
    have hy_deg : IsHomogDegN (k + 1) (m : ℤ) y := by
      have hincl : ∀ {n : ℤ} {z : FreeLN k}, IsHomogDegN k n z → IsHomogDegN (k + 1) n (inclLN k z) := by
        intro n z hz; induction hz with
        | A => simpa [inclLN] using IsHomogDegN.A
        | B i => simpa [inclLN] using IsHomogDegN.B i.castSucc
        | zero n => simpa using IsHomogDegN.zero n
        | add _ _ ih₁ ih₂ => rw [map_add]; exact IsHomogDegN.add ih₁ ih₂
        | smul c _ ih => rw [map_smul]; exact IsHomogDegN.smul c ih
        | bracket _ _ ih₁ ih₂ => rw [LieHom.map_lie]; exact IsHomogDegN.bracket ih₁ ih₂
      have hbr := IsHomogDegN.bracket (IsHomogDegN.B (Fin.last k)) (hincl hdeg)
      simpa [y] using hbr
    have hy_ml : IsMultidegN (k + 1) Finset.univ.val y := by
      have hincl : ∀ {M : Multiset (Fin k)} {z : FreeLN k}, IsMultidegN k M z →
          IsMultidegN (k + 1) (M.map Fin.castSucc) (inclLN k z) := by
        intro M z hz; induction hz with
        | A => simpa [inclLN] using IsMultidegN.A
        | B i => simpa [inclLN] using IsMultidegN.B i.castSucc
        | zero M => simpa using IsMultidegN.zero _
        | add _ _ ih₁ ih₂ => rw [map_add]; exact IsMultidegN.add ih₁ ih₂
        | smul c _ ih => rw [map_smul]; exact IsMultidegN.smul c ih
        | bracket _ _ ih₁ ih₂ => rw [LieHom.map_lie, Multiset.map_add]; exact IsMultidegN.bracket ih₁ ih₂
      have hbr := IsMultidegN.bracket (IsMultidegN.B (Fin.last k)) (hincl hml)
      have huniv : ({Fin.last k} : Multiset (Fin (k + 1))) + Finset.univ.val.map Fin.castSucc = Finset.univ.val := by
        ext i
        rw [Multiset.count_add, Multiset.count_singleton]
        refine Fin.lastCases ?_ ?_ i
        · rw [if_pos rfl, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ (Fin.last k))]
          have h0 : Multiset.count (Fin.last k) (Finset.univ.val.map Fin.castSucc) = 0 := by
            rw [Multiset.count_eq_zero, Multiset.mem_map]
            rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
          rw [h0]
        · intro j
          rw [if_neg (Fin.castSucc_ne_last j), zero_add,
            Multiset.count_map_eq_count' Fin.castSucc _ (Fin.castSucc_injective k),
            Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ j),
            Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ j.castSucc)]
      rwa [huniv] at hbr
    have hy_van : ∀ d : ℕ, 1 ≤ d → ∀ Vs : Fin (k + 1) → SmoothPos d, phiVN Vs y = 0 := by
      intro d hd Vs
      simp only [y, LieHom.map_lie]
      have hcomp : (phiVN Vs).comp (inclLN k) = phiVN (fun i : Fin k => Vs i.castSucc) := by
        apply FreeLieAlgebra.hom_ext; rintro (_ | i) <;> simp [phiVN, inclLN]
      have hx0 : phiVN Vs (inclLN k x) = 0 := by
        change ((phiVN Vs).comp (inclLN k)) x = 0
        rw [hcomp]; exact hvan d hd (fun i => Vs i.castSucc)
      rw [hx0, lie_zero]
    exact ih (k + 1) (by omega) y hy_deg hy_ml hy_van

/-- Bi-homogeneous predicate `IsBiHomog a b x` on `FreeL` (`a` copies of `A`, `b` copies of `B`). -/
inductive IsBiHomog : ℕ → ℕ → FreeL → Prop
  | A : IsBiHomog 1 0 (FreeLieAlgebra.of ℝ Gen.A)
  | B : IsBiHomog 0 1 (FreeLieAlgebra.of ℝ Gen.B)
  | zero (a b : ℕ) : IsBiHomog a b 0
  | add {a b : ℕ} {x y : FreeL} : IsBiHomog a b x → IsBiHomog a b y → IsBiHomog a b (x + y)
  | smul {a b : ℕ} (c : ℝ) {x : FreeL} : IsBiHomog a b x → IsBiHomog a b (c • x)
  | bracket {a₁ b₁ a₂ b₂ : ℕ} {x y : FreeL} :
      IsBiHomog a₁ b₁ x → IsBiHomog a₂ b₂ y → IsBiHomog (a₁ + a₂) (b₁ + b₂) ⁅x, y⁆

lemma isBiHomog_isHomogDeg {a b : ℕ} {x : FreeL} (hx : IsBiHomog a b x) :
    IsHomogDeg ((a : ℤ) - (b : ℤ) + 1) x := by
  induction hx with
  | A => simpa using IsHomogDeg.A
  | B => simpa using IsHomogDeg.B
  | zero a b => exact IsHomogDeg.zero _
  | add _ _ ih₁ ih₂ => exact IsHomogDeg.add ih₁ ih₂
  | smul c _ ih => exact IsHomogDeg.smul c ih
  | @bracket a₁ b₁ a₂ b₂ x y _ _ ih₁ ih₂ =>
    have h := IsHomogDeg.bracket ih₁ ih₂
    have heq : ((a₁ : ℤ) - (b₁ : ℤ) + 1) + ((a₂ : ℤ) - (b₂ : ℤ) + 1) - 1 =
        ((a₁ + a₂ : ℕ) : ℤ) - ((b₁ + b₂ : ℕ) : ℤ) + 1 := by push_cast; ring
    rwa [heq] at h

lemma neg_deg_mem_classPIdeal {n : ℤ} {x : FreeL} (hx : IsHomogDeg n x) (hn : n < 0) :
    x ∈ classPIdeal := by
  induction hx with
  | A => omega
  | B => omega
  | zero _ => exact classPIdeal.zero_mem
  | add _ _ ih₁ ih₂ => exact classPIdeal.add_mem (ih₁ hn) (ih₂ hn)
  | smul c _ ih => exact classPIdeal.smul_mem c (ih hn)
  | @bracket n₁ n₂ x y hx hy ih₁ ih₂ =>
    by_cases h1 : n₁ < 0
    · rw [← lie_skew]; exact classPIdeal.neg_mem (classPIdeal.lie_mem (ih₁ h1))
    by_cases h2 : n₂ < 0
    · exact classPIdeal.lie_mem (ih₂ h2)
    have h01 : n₁ = 0 := by omega
    have h02 : n₂ = 0 := by omega
    subst h01 h02
    exact LieSubmodule.subset_lieSpan ⟨x, y, hx, hy, rfl⟩

lemma exists_biHomog_decomp (x : FreeL) :
    ∃ f : (ℕ × ℕ) →₀ FreeL, (∀ p, IsBiHomog p.1 p.2 (f p)) ∧ x = f.sum (fun _ v => v) := by
  induction x using freeLie_ind with
  | of g =>
    cases g with
    | A =>
      refine ⟨Finsupp.single (1, 0) (FreeLieAlgebra.of ℝ Gen.A), fun p => ?_, by simp⟩
      by_cases h : p = (1, 0)
      · subst h; simpa using IsBiHomog.A
      · simp [Finsupp.single_eq_of_ne h, IsBiHomog.zero]
    | B =>
      refine ⟨Finsupp.single (0, 1) (FreeLieAlgebra.of ℝ Gen.B), fun p => ?_, by simp⟩
      by_cases h : p = (0, 1)
      · subst h; simpa using IsBiHomog.B
      · simp [Finsupp.single_eq_of_ne h, IsBiHomog.zero]
  | zero => exact ⟨0, fun p => IsBiHomog.zero p.1 p.2, by simp⟩
  | add x y ihx ihy =>
    obtain ⟨fx, hfx, rfl⟩ := ihx; obtain ⟨fy, hfy, rfl⟩ := ihy
    exact ⟨fx + fy, fun p => IsBiHomog.add (hfx p) (hfy p), by rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]⟩
  | smul c x ih =>
    obtain ⟨fx, hfx, rfl⟩ := ih
    exact ⟨c • fx, fun p => IsBiHomog.smul c (hfx p), by rw [Finsupp.sum_smul_index' (fun _ => rfl), ← Finsupp.smul_sum]⟩
  | bracket x y ihx ihy =>
    obtain ⟨fx, hfx, rfl⟩ := ihx; obtain ⟨fy, hfy, rfl⟩ := ihy
    refine ⟨fx.sum fun p vx => fy.sum fun q vy => Finsupp.single (p.1 + q.1, p.2 + q.2) ⁅vx, vy⁆, ?_, ?_⟩
    · intro k
      simp only [Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_induction _ (fun z => IsBiHomog k.1 k.2 z) (fun _ _ => IsBiHomog.add) (IsBiHomog.zero _ _) ?_
      intro p _
      refine Finset.sum_induction _ (fun z => IsBiHomog k.1 k.2 z) (fun _ _ => IsBiHomog.add) (IsBiHomog.zero _ _) ?_
      intro q _
      by_cases h : (p.1 + q.1, p.2 + q.2) = k
      · subst h; simpa using IsBiHomog.bracket (hfx p) (hfy q)
      · simp [Finsupp.single_eq_of_ne (Ne.symm h), IsBiHomog.zero]
    · have hlin : ∀ s : Finset (ℕ × ℕ), ∀ g : (ℕ × ℕ) → ((ℕ × ℕ) →₀ FreeL),
          (∑ i ∈ s, g i).sum (fun _ v => v) = ∑ i ∈ s, (g i).sum (fun _ v => v) := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih, Finset.sum_cons]
      have h1 : (fx.sum fun p vx => fy.sum fun q vy => Finsupp.single (p.1 + q.1, p.2 + q.2) ⁅vx, vy⁆).sum (fun _ v => v) =
          ∑ p ∈ fx.support, ∑ q ∈ fy.support, ⁅fx p, fy q⁆ := by
        change (∑ p ∈ fx.support, ∑ q ∈ fy.support, Finsupp.single (p.1 + q.1, p.2 + q.2) ⁅fx p, fy q⁆).sum (fun _ v => v) = _
        rw [hlin]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [hlin]; refine Finset.sum_congr rfl fun q _ => by simp
      rw [h1, Finsupp.sum, Finsupp.sum, sum_lie]
      refine Finset.sum_congr rfl fun p _ => lie_sum _ _ _

lemma phiV_scale_V {d : ℕ} (V : SmoothPos d) (t : ℝ) {a b : ℕ} {x : FreeL} (hx : IsBiHomog a b x) :
    phiV ⟨fun q => t * V.1 q, contDiff_const.mul V.2⟩ x = t ^ b • phiV V x := by
  induction hx with
  | A => simp [phiV]
  | B => apply Subtype.ext; ext q p; simp [phiV, potSmooth]; rfl
  | zero a b => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, smul_add]
  | smul c _ ih => rw [map_smul, map_smul, ih, smul_comm]
  | bracket _ _ ih₁ ih₂ =>
    rw [LieHom.map_lie, LieHom.map_lie, ih₁, ih₂, smul_lie, lie_smul, smul_smul, pow_add]

lemma isBiHomog_zero_B {a : ℕ} {x : FreeL} (hx : IsBiHomog a 0 x) :
    ∃ c : ℝ, x = c • FreeLieAlgebra.of ℝ Gen.A := by
  suffices ∀ a b y, IsBiHomog a b y → b = 0 → ∃ c : ℝ, y = c • FreeLieAlgebra.of ℝ Gen.A from this a 0 x hx rfl
  intro a b y h
  induction h with
  | A => intro _; exact ⟨1, by simp⟩
  | B => intro hb; omega
  | zero _ _ => intro _; exact ⟨0, by simp⟩
  | add _ _ ih₁ ih₂ =>
    intro hb; obtain ⟨c₁, rfl⟩ := ih₁ hb; obtain ⟨c₂, rfl⟩ := ih₂ hb; exact ⟨c₁ + c₂, (add_smul _ _ _).symm⟩
  | smul r _ ih =>
    intro hb; obtain ⟨c, rfl⟩ := ih hb; exact ⟨r * c, (mul_smul _ _ _).symm⟩
  | @bracket a₁ b₁ a₂ b₂ _ _ _ _ ih₁ ih₂ =>
    intro hb
    obtain ⟨c₁, rfl⟩ := ih₁ (by omega)
    obtain ⟨c₂, rfl⟩ := ih₂ (by omega)
    exact ⟨0, by simp [smul_lie, lie_smul]⟩

/-- Finite-difference identity: `∑ S : Finset (Fin b), (-1)^(b - S.card) * (S.card : ℝ)^b = (b.factorial : ℝ)`! -/
lemma sum_subset_pow_eq_factorial :
    ∀ b : ℕ, ∑ S : Finset (Fin b), ((-1 : ℝ) ^ (b - S.card)) * (S.card : ℝ) ^ b = (b.factorial : ℝ) := by
  -- Generalize to `∑ S : Finset (Fin n), (-1)^(n - S.card) * (x + S.card)^k`:
  -- equals 0 for k < n, and n! for k = n!
  have hgen : ∀ n : ℕ, ∀ k : ℕ, k ≤ n → ∀ x : ℝ,
      ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n - S.card)) * (x + (S.card : ℝ)) ^ k =
      if k = n then (n.factorial : ℝ) else 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk x
      have hk0 : k = 0 := by omega
      subst hk0; simp
    | succ n ih =>
      intro k hk x
      -- Split `S : Finset (Fin (n + 1))` into those NOT containing `Fin.last n` and those containing `Fin.last n`!
      let f : Finset (Fin (n + 1)) → ℝ := fun S => ((-1 : ℝ) ^ (n + 1 - S.card)) * (x + (S.card : ℝ)) ^ k
      have hsplit : ∑ S : Finset (Fin (n + 1)), f S =
          ∑ T : Finset (Fin n), (f (insert (Fin.last n) (T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)) +
            f (T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)) := by
        rw [Finset.sum_add_distrib]
        -- Partition Finset.univ by `Fin.last n ∈ S`!
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) => Fin.last n ∈ S)]
        congr 1
        · refine Finset.sum_nbij'
            (fun S => Finset.univ.filter (fun j : Fin n => j.castSucc ∈ S))
            (fun T => insert (Fin.last n) (T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)) ?_ ?_ ?_ ?_ ?_
          · intro S _; exact Finset.mem_univ _
          · intro T _; simp
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            ext i; refine Fin.lastCases (by simp [hS]) (fun j => by simp [Fin.castSucc_ne_last]) i
          · intro T _
            ext j; simp [Fin.castSucc_ne_last]
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            congr 1; ext i; refine Fin.lastCases (by simp [hS]) (fun j => by simp [Fin.castSucc_ne_last]) i
        · refine Finset.sum_nbij'
            (fun S => Finset.univ.filter (fun j : Fin n => j.castSucc ∈ S))
            (fun T => T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ?_ ?_ ?_ ?_ ?_
          · intro S _; exact Finset.mem_univ _
          · intro T _; simp [Fin.castSucc_ne_last]
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            ext i; refine Fin.lastCases (by simp [hS, Fin.castSucc_ne_last]) (fun j => by simp) i
          · intro T _; ext j; simp
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            congr 1; ext i; refine Fin.lastCases (by simp [hS, Fin.castSucc_ne_last]) (fun j => by simp) i
      rw [hsplit]
      have hterm : ∀ T : Finset (Fin n),
          f (insert (Fin.last n) (T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)) +
          f (T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) =
          ((-1 : ℝ) ^ (n - T.card)) * (((x + 1) + (T.card : ℝ)) ^ k - (x + (T.card : ℝ)) ^ k) := by
        intro T
        have hnot : Fin.last n ∉ T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
          simp [Fin.castSucc_ne_last]
        have hcard1 : (insert (Fin.last n) (T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)).card = T.card + 1 := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
        have hcard2 : (T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩).card = T.card := Finset.card_map _
        have hle : T.card ≤ n := (Finset.card_le_univ T).trans (by simp)
        have hexp1 : n + 1 - (T.card + 1) = n - T.card := by omega
        have hexp2 : n + 1 - T.card = (n - T.card) + 1 := by omega
        simp only [f, hcard1, hcard2, hexp1, hexp2, pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hterm]
      -- Expand `((x + T.card) + 1)^k - (x + T.card)^k = ∑ j < k, (k.choose j) * (x + T.card)^j`!
      have hbinom : ∀ y : ℝ, (y + 1) ^ k - y ^ k = ∑ j ∈ Finset.range k, (k.choose j : ℝ) * y ^ j := by
        intro y
        have hb := add_pow y 1 k
        rw [Finset.sum_range_succ] at hb
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hb
        have hcomm : ∑ x ∈ Finset.range k, y ^ x * (k.choose x : ℝ) = ∑ j ∈ Finset.range k, (k.choose j : ℝ) * y ^ j :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        linarith
      have hre : ∀ T : Finset (Fin n), ((x + 1) + (T.card : ℝ)) ^ k - (x + (T.card : ℝ)) ^ k =
          ∑ j ∈ Finset.range k, (k.choose j : ℝ) * (x + (T.card : ℝ)) ^ j := fun T => by
        rw [show (x + 1) + (T.card : ℝ) = (x + (T.card : ℝ)) + 1 by ring]; exact hbinom _
      simp_rw [hre, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range k,
          ∑ T : Finset (Fin n), ((-1 : ℝ) ^ (n - T.card)) * ((k.choose j : ℝ) * (x + (T.card : ℝ)) ^ j) =
          (k.choose j : ℝ) * (if j = n then (n.factorial : ℝ) else 0) := by
        intro j hj
        have hjlt : j < k := Finset.mem_range.mp hj
        rw [← ih j (by omega) x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring
      rw [Finset.sum_congr rfl hinner]
      by_cases hkn : k = n + 1
      · subst hkn
        rw [if_pos rfl, Finset.sum_eq_single n]
        · simp [Nat.choose_succ_self_right, Nat.factorial_succ]
        · intro j _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      · rw [if_neg hkn]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < k := Finset.mem_range.mp hj
        have hne : j ≠ n := by omega
        simp [hne]
  intro b
  simpa using hgen b b le_rfl 0

/-- Inclusion-exclusion polarization `polML`: maps `IsBiHomog a b x` to a multilinear `FreeLN b`! -/
noncomputable def substSet {b : ℕ} (S : Finset (Fin b)) : FreeL →ₗ⁅ℝ⁆ FreeLN b :=
  FreeLieAlgebra.lift ℝ fun
    | .A => FreeLieAlgebra.of ℝ (none : GenN b)
    | .B => ∑ i ∈ S, FreeLieAlgebra.of ℝ (some i : GenN b)

noncomputable def polML (b : ℕ) (x : FreeL) : FreeLN b :=
  ∑ S : Finset (Fin b), ((-1 : ℝ) ^ (b - S.card)) • substSet S x

noncomputable def diagLN (b : ℕ) : FreeLN b →ₗ⁅ℝ⁆ FreeL :=
  FreeLieAlgebra.lift ℝ fun
    | none => FreeLieAlgebra.of ℝ Gen.A
    | some _ => FreeLieAlgebra.of ℝ Gen.B

lemma diagLN_substSet {b a : ℕ} (S : Finset (Fin b)) {x : FreeL} (hx : IsBiHomog a b x) :
    diagLN b (substSet S x) = (S.card : ℝ) ^ b • x := by
  -- Prove for general `k` copies of `B`!
  suffices ∀ a k : ℕ, ∀ y : FreeL, IsBiHomog a k y → diagLN b (substSet S y) = (S.card : ℝ) ^ k • y from
    this a b x hx
  intro a k y hy
  induction hy with
  | A => simp [substSet, diagLN]
  | B => simp [substSet, diagLN, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  | zero _ _ => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, smul_add]
  | smul c _ ih => rw [map_smul, map_smul, ih, smul_comm]
  | bracket _ _ ih₁ ih₂ =>
    rw [LieHom.map_lie, LieHom.map_lie, ih₁, ih₂, smul_lie, lie_smul, smul_smul, pow_add]

lemma diagLN_polML {a b : ℕ} {x : FreeL} (hx : IsBiHomog a b x) :
    diagLN b (polML b x) = (b.factorial : ℝ) • x := by
  simp only [polML, map_sum, map_smul, diagLN_substSet _ hx, smul_smul, ← Finset.sum_smul,
    sum_subset_pow_eq_factorial]

lemma polML_isHomogDegN {a b : ℕ} {x : FreeL} (hx : IsBiHomog a b x) :
    IsHomogDegN b ((a : ℤ) - (b : ℤ) + 1) (polML b x) := by
  have hsub : ∀ (S : Finset (Fin b)) {n : ℤ} {y : FreeL}, IsHomogDeg n y → IsHomogDegN b n (substSet S y) := by
    intro S n y hy
    induction hy with
    | A => simpa [substSet] using IsHomogDegN.A
    | B =>
      simp only [substSet, FreeLieAlgebra.lift_of_apply]
      exact Finset.sum_induction _ (fun z => IsHomogDegN b 0 z) (fun _ _ => IsHomogDegN.add)
        (IsHomogDegN.zero 0) (fun i _ => IsHomogDegN.B i)
    | zero n => simpa using IsHomogDegN.zero n
    | add _ _ ih₁ ih₂ => rw [map_add]; exact IsHomogDegN.add ih₁ ih₂
    | smul c _ ih => rw [map_smul]; exact IsHomogDegN.smul c ih
    | bracket _ _ ih₁ ih₂ => rw [LieHom.map_lie]; exact IsHomogDegN.bracket ih₁ ih₂
  exact Finset.sum_induction _ (fun z => IsHomogDegN b _ z) (fun _ _ => IsHomogDegN.add)
    (IsHomogDegN.zero _) (fun S _ => IsHomogDegN.smul _ (hsub S (isBiHomog_isHomogDeg hx)))

/-- Inclusion-exclusion extracts the exact multilinear component `IsMultidegN b Finset.univ.val`! -/
lemma polML_isMultidegN {a b : ℕ} {x : FreeL} (hx : IsBiHomog a b x) :
    IsMultidegN b Finset.univ.val (polML b x) := by
  -- For any `y : FreeL` with `IsBiHomog a k y`, decompose `substSet S y` into multi-degrees `M` of card `k`
  -- with indicator `∏ i ∈ M, 1_{i ∈ S}`!
  have hdecomp : ∀ a k : ℕ, ∀ y : FreeL, IsBiHomog a k y →
      ∃ f : Multiset (Fin b) →₀ FreeLN b,
        (∀ M ∈ f.support, M.card = k ∧ IsMultidegN b M (f M)) ∧
        ∀ S : Finset (Fin b), substSet S y = f.sum fun M v => if M.toFinset ⊆ S then v else 0 := by
    intro a k y hy
    induction hy with
    | A =>
      refine ⟨Finsupp.single 0 (FreeLieAlgebra.of ℝ (none : GenN b)), ?_, fun S => by simp [substSet]⟩
      intro M hM
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hM)
      subst this; exact ⟨rfl, by simpa using IsMultidegN.A⟩
    | B =>
      refine ⟨∑ i : Fin b, Finsupp.single {i} (FreeLieAlgebra.of ℝ (some i : GenN b)), ?_, ?_⟩
      · intro M hM
        by_contra hnot
        have h0 : (∑ i : Fin b, Finsupp.single ({i} : Multiset (Fin b)) (FreeLieAlgebra.of ℝ (some i : GenN b))) M = 0 := by
          simp only [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun heq => hnot ?_
          subst heq
          refine ⟨by simp, ?_⟩
          simp only [Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single i]
          · simpa using IsMultidegN.B i
          · intro j _ hji; exact Finsupp.single_eq_of_ne (fun h => hji (Multiset.singleton_inj.mp h).symm)
          · intro hnot'; exact absurd (Finset.mem_univ i) hnot'
        exact Finsupp.mem_support_iff.mp hM h0
      · intro S
        simp only [substSet, FreeLieAlgebra.lift_of_apply]
        have hlin : ∀ s : Finset (Fin b), ∀ g : Fin b → (Multiset (Fin b) →₀ FreeLN b),
            (∑ i ∈ s, g i).sum (fun M v => if M.toFinset ⊆ S then v else 0) =
            ∑ i ∈ s, (g i).sum (fun M v => if M.toFinset ⊆ S then v else 0) := by
          intro s g; induction s using Finset.cons_induction with
          | empty => simp
          | cons i t hi ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ih]
            exact Finsupp.sum_add_index' (fun _ => by split_ifs <;> rfl) (fun _ _ _ => by split_ifs <;> simp)
        rw [hlin Finset.univ]
        simp only [Finsupp.sum_single_index, ite_self, Multiset.toFinset_singleton, Finset.singleton_subset_iff]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    | zero a k => exact ⟨0, by simp, fun S => by simp⟩
    | @add _ k' _ _ _ _ ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hs₁⟩ := ih₁; obtain ⟨f₂, hf₂, hs₂⟩ := ih₂
      refine ⟨f₁ + f₂, ?_, fun S => ?_⟩
      · intro M hM
        have hM1 : M ∈ f₁.support ∨ M ∈ f₂.support := Finset.mem_union.mp (Finsupp.support_add hM)
        have hmd : ∀ (f : Multiset (Fin b) →₀ FreeLN b), (∀ N ∈ f.support, N.card = k' ∧ IsMultidegN b N (f N)) →
            IsMultidegN b M (f M) := fun f hf =>
          if hm : M ∈ f.support then (hf M hm).2 else by rw [Finsupp.notMem_support_iff.mp hm]; exact IsMultidegN.zero M
        exact ⟨hM1.elim (fun h => (hf₁ M h).1) (fun h => (hf₂ M h).1),
               IsMultidegN.add (hmd f₁ hf₁) (hmd f₂ hf₂)⟩
      · rw [map_add, hs₁, hs₂, Finsupp.sum_add_index' (fun _ => by split_ifs <;> rfl) (fun _ _ _ => by split_ifs <;> simp)]
    | smul c _ ih =>
      obtain ⟨f, hf, hs⟩ := ih
      refine ⟨c • f, ?_, fun S => ?_⟩
      · intro M hM
        have hMf := Finsupp.support_smul hM
        exact ⟨(hf M hMf).1, IsMultidegN.smul c (hf M hMf).2⟩
      · rw [map_smul, hs, Finsupp.sum_smul_index' (h := fun (M : Multiset (Fin b)) (v : FreeLN b) => if M.toFinset ⊆ S then v else 0) (fun _ => by split_ifs <;> rfl),
          Finsupp.sum, Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun M _ => by split_ifs <;> simp
    | @bracket _ b₁ _ b₂ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hs₁⟩ := ih₁; obtain ⟨f₂, hf₂, hs₂⟩ := ih₂
      refine ⟨f₁.sum fun M₁ v₁ => f₂.sum fun M₂ v₂ => Finsupp.single (M₁ + M₂) ⁅v₁, v₂⁆, ?_, fun S => ?_⟩
      · intro M hM
        have hcard : M.card = b₁ + b₂ := by
          by_contra hne
          have h0 : (f₁.sum fun M₁ v₁ => f₂.sum fun M₂ v₂ => Finsupp.single (M₁ + M₂) ⁅v₁, v₂⁆) M = 0 := by
            simp only [Finsupp.sum, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun M₁ h₁ => Finset.sum_eq_zero fun M₂ h₂ => Finsupp.single_eq_of_ne fun heq => hne ?_
            rw [heq, Multiset.card_add, (hf₁ M₁ h₁).1, (hf₂ M₂ h₂).1]
          exact Finsupp.mem_support_iff.mp hM h0
        refine ⟨hcard, ?_⟩
        simp only [Finsupp.sum, Finsupp.finsetSum_apply]
        refine Finset.sum_induction _ (fun z => IsMultidegN b M z) (fun _ _ => IsMultidegN.add) (IsMultidegN.zero M) ?_
        intro M₁ h₁
        refine Finset.sum_induction _ (fun z => IsMultidegN b M z) (fun _ _ => IsMultidegN.add) (IsMultidegN.zero M) ?_
        intro M₂ h₂
        by_cases h : M₁ + M₂ = M
        · subst h; simpa using IsMultidegN.bracket (hf₁ M₁ h₁).2 (hf₂ M₂ h₂).2
        · simp [Finsupp.single_eq_of_ne (Ne.symm h), IsMultidegN.zero]
      · rw [LieHom.map_lie, hs₁, hs₂]
        have hlin : ∀ (s : Finset (Multiset (Fin b))) (g : Multiset (Fin b) → (Multiset (Fin b) →₀ FreeLN b)),
            (∑ i ∈ s, g i).sum (fun M v => if M.toFinset ⊆ S then v else 0) =
            ∑ i ∈ s, (g i).sum (fun M v => if M.toFinset ⊆ S then v else 0) := by
          intro s g; induction s using Finset.cons_induction with
          | empty => simp
          | cons i t hi ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ih]
            exact Finsupp.sum_add_index' (fun _ => by split_ifs <;> rfl) (fun _ _ _ => by split_ifs <;> simp)
        have h1 : (f₁.sum fun M₁ v₁ => f₂.sum fun M₂ v₂ => Finsupp.single (M₁ + M₂) ⁅v₁, v₂⁆).sum
            (fun M v => if M.toFinset ⊆ S then v else 0) =
            ∑ M₁ ∈ f₁.support, ∑ M₂ ∈ f₂.support,
              if (M₁ + M₂).toFinset ⊆ S then ⁅f₁ M₁, f₂ M₂⁆ else 0 := by
          change (∑ M₁ ∈ f₁.support, ∑ M₂ ∈ f₂.support, Finsupp.single (M₁ + M₂) ⁅f₁ M₁, f₂ M₂⁆).sum
              (fun M v => if M.toFinset ⊆ S then v else 0) = _
          rw [hlin]
          refine Finset.sum_congr rfl fun M₁ _ => ?_
          rw [hlin]
          refine Finset.sum_congr rfl fun M₂ _ => ?_
          simp only [Finsupp.sum_single_index, ite_self]
        rw [h1, Finsupp.sum, Finsupp.sum, sum_lie]
        refine Finset.sum_congr rfl fun M₁ _ => ?_
        rw [lie_sum]
        refine Finset.sum_congr rfl fun M₂ _ => ?_
        simp only [Multiset.toFinset_add, Finset.union_subset_iff]
        by_cases h1 : M₁.toFinset ⊆ S <;> by_cases h2 : M₂.toFinset ⊆ S <;> simp [h1, h2]
  obtain ⟨f, hf, hs⟩ := hdecomp a b x hx
  simp only [polML, hs, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ M ∈ f.support,
      ∑ S : Finset (Fin b), ((-1 : ℝ) ^ (b - S.card)) • (if M.toFinset ⊆ S then f M else 0) =
      if M = Finset.univ.val then f M else 0 := by
    intro M hM
    have hpull : ∑ S : Finset (Fin b), ((-1 : ℝ) ^ (b - S.card)) • (if M.toFinset ⊆ S then f M else 0) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin b) => M.toFinset ⊆ S), (-1 : ℝ) ^ (b - S.card)) • f M := by
      rw [Finset.sum_smul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hpull]
    by_cases hfull : M.toFinset = Finset.univ
    · have hMeq : M = Finset.univ.val := by
        have hle : Finset.univ.val ≤ M := by
          rw [Multiset.le_iff_count]
          intro i
          rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)]
          exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (by rw [hfull]; exact Finset.mem_univ i))
        have hcard0 : (M - Finset.univ.val).card = 0 := by rw [Multiset.card_sub hle, (hf M hM).1]; simp
        rw [Multiset.card_eq_zero] at hcard0
        rw [← tsub_add_cancel_of_le hle, hcard0, zero_add]
      rw [if_pos hMeq, hfull]
      have hfilt : Finset.univ.filter (fun S : Finset (Fin b) => Finset.univ ⊆ S) = {Finset.univ} := by
        ext S; simp [Finset.univ_subset_iff]
      rw [hfilt]; simp
    · have hne : M ≠ Finset.univ.val := fun h => hfull (by rw [h]; simp)
      rw [if_neg hne]
      -- Pick an element `i₀ ∉ M.toFinset`! Toggle `i₀` pairs up every `S ⊇ M.toFinset` with opposite signs!
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin b, i₀ ∉ M.toFinset := by
        by_contra hall; push Not at hall
        exact hfull (Finset.eq_univ_iff_forall.mpr hall)
      have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin b) => M.toFinset ⊆ S), (-1 : ℝ) ^ (b - S.card) = 0 := by
        let F := Finset.univ.filter (fun S : Finset (Fin b) => M.toFinset ⊆ S)
        rw [← Finset.sum_filter_add_sum_filter_not F (fun S => i₀ ∈ S)]
        have hbij : ∑ S ∈ F.filter (fun S => i₀ ∈ S), (-1 : ℝ) ^ (b - S.card) =
            -(∑ S ∈ F.filter (fun S => i₀ ∉ S), (-1 : ℝ) ^ (b - S.card)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_nbij' (fun S => S.erase i₀) (fun S => insert i₀ S) ?_ ?_ ?_ ?_ ?_
          · intro S hS; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hi₀ (h ▸ hx), hS.1 hx⟩, Finset.notMem_erase i₀ S⟩
          · intro S hS; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact ⟨hS.1.trans (Finset.subset_insert i₀ S), Finset.mem_insert_self i₀ S⟩
          · intro S hS; simp only [Finset.mem_filter] at hS; exact Finset.insert_erase hS.2
          · intro S hS; simp only [Finset.mem_filter] at hS; exact Finset.erase_insert hS.2
          · intro S hS
            simp only [Finset.mem_filter] at hS
            have hle : S.card ≤ b := (Finset.card_le_univ S).trans (by simp)
            have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i₀, hS.2⟩
            rw [Finset.card_erase_of_mem hS.2, show b - (S.card - 1) = (b - S.card) + 1 by omega, pow_succ]
            ring
        linarith
      rw [hzero, zero_smul]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_induction _ (fun z => IsMultidegN b Finset.univ.val z) (fun _ _ => IsMultidegN.add)
    (IsMultidegN.zero _) fun M hM => ?_
  split_ifs with h
  · subst h; exact (hf _ hM).2
  · exact IsMultidegN.zero _

lemma diagLN_mem_classPIdeal {b : ℕ} {x : FreeLN b} (hx : x ∈ classPIdealN b) :
    diagLN b x ∈ classPIdeal := by
  have hhom : ∀ {n : ℤ} {z : FreeLN b}, IsHomogDegN b n z → IsHomogDeg n (diagLN b z) := by
    intro n z hz; induction hz with
    | A => simpa [diagLN] using IsHomogDeg.A
    | B i => simpa [diagLN] using IsHomogDeg.B
    | zero n => simpa using IsHomogDeg.zero n
    | add _ _ ih₁ ih₂ => rw [map_add]; exact IsHomogDeg.add ih₁ ih₂
    | smul c _ ih => rw [map_smul]; exact IsHomogDeg.smul c ih
    | bracket _ _ ih₁ ih₂ => rw [LieHom.map_lie]; exact IsHomogDeg.bracket ih₁ ih₂
  have hle : classPIdealN b ≤ classPIdeal.comap (diagLN b) := by
    rw [classPIdealN, LieSubmodule.lieSpan_le]
    rintro z ⟨u, v, hu, hv, rfl⟩
    rw [SetLike.mem_coe, LieIdeal.mem_comap, LieHom.map_lie]
    exact LieSubmodule.subset_lieSpan ⟨diagLN b u, diagLN b v, hhom hu, hhom hv, rfl⟩
  exact hle hx

/-- Univariate polynomial vanishing on all of `ℝ` has zero coefficients. -/
lemma real_poly_coeff_zero (f : ℕ →₀ ℝ) (h : ∀ t : ℝ, f.sum (fun k c => c * t ^ k) = 0) : f = 0 := by
  let P : Polynomial ℝ := Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff f)
  have hP : ∀ t : ℝ, P.eval t = 0 := fun t => by
    rw [Polynomial.eval_eq_sum]
    exact h t
  have hP0 : P = 0 := Polynomial.funext fun t => by simp [hP t]
  have h1 : P.toFinsupp.coeff = 0 := by rw [hP0]; rfl
  exact h1

/-- Bi-homogeneous component vanishing on all Euclidean systems belongs to `classPIdeal`! -/
lemma biHomog_vanishing_mem_classPIdeal {a b : ℕ} {x : FreeL} (hx : IsBiHomog a b x)
    (hvan : ∀ d : ℕ, 1 ≤ d → ∀ V : SmoothPos d, phiV V x = 0) :
    x ∈ classPIdeal := by
  by_cases hneg : (a : ℤ) - (b : ℤ) + 1 < 0
  · exact neg_deg_mem_classPIdeal (isBiHomog_isHomogDeg hx) hneg
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨c, rfl⟩ := isBiHomog_zero_B hx
    have h0 := congrArg (fun F : SmoothObs 1 => F.1 0 (fun _ => 1))
      (hvan 1 le_rfl ⟨fun _ => 0, contDiff_const⟩)
    simp only [map_smul, phiV, FreeLieAlgebra.lift_of_apply] at h0
    change c * ((∑ _i : Fin 1, (1 : ℝ) ^ 2) / 2) = 0 at h0
    norm_num at h0
    subst h0; simp
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  let m : ℕ := ((a : ℤ) - (b : ℤ) + 1).toNat
  have hm : (m : ℤ) = (a : ℤ) - (b : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
  have hpol_deg : IsHomogDegN b (m : ℤ) (polML b x) := hm ▸ polML_isHomogDegN hx
  have hpol_ml : IsMultidegN b Finset.univ.val (polML b x) := polML_isMultidegN hx
  have hpol_van : ∀ d : ℕ, 1 ≤ d → ∀ Vs : Fin b → SmoothPos d, phiVN Vs (polML b x) = 0 := by
    intro d hd Vs
    simp only [polML, map_sum, map_smul]
    refine Finset.sum_eq_zero fun S _ => ?_
    let VS : SmoothPos d := ⟨fun q => ∑ i ∈ S, (Vs i).1 q, ContDiff.sum fun i _ => (Vs i).2⟩
    have hcomp : (phiVN Vs).comp (substSet S) = phiV VS := by
      apply FreeLieAlgebra.hom_ext
      rintro (_ | _)
      · simp [phiVN, substSet, phiV]
      · simp only [LieHom.comp_apply, substSet, FreeLieAlgebra.lift_of_apply, map_sum, phiVN, phiV]
        apply Subtype.ext; ext q p
        have hev : ∀ s : Finset (Fin b), (∑ i ∈ s, potSmooth (Vs i)).1 q p = ∑ i ∈ s, (Vs i).1 q := by
          intro s; induction s using Finset.cons_induction with
          | empty => rfl
          | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
        exact hev S
    have h0 : phiVN Vs (substSet S x) = 0 := by
      change ((phiVN Vs).comp (substSet S)) x = 0
      rw [hcomp]; exact hvan d hd VS
    rw [h0, smul_zero]
  have hmem_pol : polML b x ∈ classPIdealN b :=
    multilin_any_deg_vanishing m b hb1 (polML b x) hpol_deg hpol_ml hpol_van
  have hfac : (b.factorial : ℝ) • x ∈ classPIdeal := by
    rw [← diagLN_polML hx]; exact diagLN_mem_classPIdeal hmem_pol
  have hfac_ne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have h1 := classPIdeal.smul_mem (b.factorial : ℝ)⁻¹ hfac
  simpa [smul_smul, inv_mul_cancel₀ hfac_ne] using h1

end SmoothPoisson

end OMA.P_arxiv_1905_07554_c3

open OMA.S_arxiv_1905_07554_c3 OMA.P_arxiv_1905_07554_c3 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554_c3.main := by
  intro e
  constructor
  · -- Forward direction: vanishing on all Euclidean systems → `toFreeLie e ∈ classPIdeal`!
    intro hvan
    have hphi : ∀ d : ℕ, 1 ≤ d → ∀ V : SmoothPos d, phiV V (toFreeLie e) = 0 := by
      intro d hd V
      apply Subtype.ext; ext q p
      rw [← evalObs_eq_phiV V e]
      exact hvan d hd V.1 V.2 q p
    obtain ⟨f, hf, hfe⟩ := exists_biHomog_decomp (toFreeLie e)
    rw [hfe]
    refine Finset.sum_induction _ (fun z => z ∈ classPIdeal) (fun _ _ => classPIdeal.add_mem)
      classPIdeal.zero_mem ?_
    intro ab hab
    apply biHomog_vanishing_mem_classPIdeal (hf ab)
    intro d hd V
    -- Extract the `(ab.1, ab.2)` bi-homogeneous component by scaling `V ↦ t_B • V` and `p ↦ t_p • p`!
    apply Subtype.ext; ext q p
    have hscale : ∀ tB tP : ℝ,
        f.sum (fun k v => (tB ^ k.2 * (if (k.1 : ℤ) - (k.2 : ℤ) + 1 < 0 then 0 else tP ^ ((k.1 : ℤ) - (k.2 : ℤ) + 1).toNat)) *
          (phiV V v).1 q p) = 0 := by
      intro tB tP
      let VtB : SmoothPos d := ⟨fun q' => tB * V.1 q', contDiff_const.mul V.2⟩
      have h0 := congrArg (fun F : SmoothObs d => F.1 q (tP • p)) (hphi d hd VtB)
      rw [hfe, Finsupp.sum, map_sum] at h0
      have hev : ∀ s : Finset (ℕ × ℕ), ∀ g : (ℕ × ℕ) → SmoothObs d,
          (∑ k ∈ s, g k).1 q (tP • p) = ∑ k ∈ s, (g k).1 q (tP • p) := by
        intro s g; induction s using Finset.cons_induction with
        | empty => rfl
        | cons k t hk ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
      rw [hev] at h0
      change ∑ k ∈ f.support, (phiV VtB (f k)).1 q (tP • p) = 0 at h0
      rw [← h0]
      simp only [Finsupp.sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [phiV_scale_V V tB (hf k)]
      change _ = tB ^ k.2 * (phiV V (f k)).1 q (tP • p)
      have hhp := phiV_homogP V (isBiHomog_isHomogDeg (hf k))
      by_cases hneg : (k.1 : ℤ) - (k.2 : ℤ) + 1 < 0
      · simp only [IsHomogP, hneg, ↓reduceIte] at hhp ⊢
        rw [hhp]; simp
      · simp only [IsHomogP, hneg, ↓reduceIte] at hhp ⊢
        rw [hhp]; ring
    -- First peel off `tB ^ ab.2`!
    have hB_fixed : ∀ tP : ℝ,
        ∑ k ∈ f.support.filter (fun k => k.2 = ab.2),
          (if (k.1 : ℤ) - (k.2 : ℤ) + 1 < 0 then 0 else tP ^ ((k.1 : ℤ) - (k.2 : ℤ) + 1).toNat) *
          (phiV V (f k)).1 q p = 0 := by
      intro tP
      let gB : ℕ →₀ ℝ := f.sum fun k v => Finsupp.single k.2
        ((if (k.1 : ℤ) - (k.2 : ℤ) + 1 < 0 then 0 else tP ^ ((k.1 : ℤ) - (k.2 : ℤ) + 1).toNat) * (phiV V v).1 q p)
      have hgB : ∀ tB : ℝ, gB.sum (fun b c => c * tB ^ b) = 0 := by
        intro tB
        have hlin : ∀ s : Finset (ℕ × ℕ), ∀ h : (ℕ × ℕ) → (ℕ →₀ ℝ),
            (∑ k ∈ s, h k).sum (fun b c => c * tB ^ b) = ∑ k ∈ s, (h k).sum (fun b c => c * tB ^ b) := by
          intro s h; induction s using Finset.cons_induction with
          | empty => simp
          | cons k t hk ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih,
              Finsupp.sum_add_index' (fun b => zero_mul (tB ^ b)) (fun b c₁ c₂ => add_mul c₁ c₂ (tB ^ b))]
        change (∑ k ∈ f.support, Finsupp.single k.2
          ((if (k.1 : ℤ) - (k.2 : ℤ) + 1 < 0 then 0 else tP ^ ((k.1 : ℤ) - (k.2 : ℤ) + 1).toNat) *
            (phiV V (f k)).1 q p)).sum (fun b c => c * tB ^ b) = 0
        rw [hlin]
        have hsc := hscale tB tP
        simp only [Finsupp.sum] at hsc
        trans ∑ k ∈ f.support,
            (tB ^ k.2 * (if (k.1 : ℤ) - (k.2 : ℤ) + 1 < 0 then 0 else tP ^ ((k.1 : ℤ) - (k.2 : ℤ) + 1).toNat)) *
            (phiV V (f k)).1 q p
        · refine Finset.sum_congr rfl fun k _ => by simp only [Finsupp.sum_single_index, zero_mul]; ring
        · exact hsc
      have hgB0 := real_poly_coeff_zero gB hgB
      have hval := congrArg (fun u : ℕ →₀ ℝ => u ab.2) hgB0
      simp only [gB, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at hval
      rw [Finset.sum_filter]
      trans ∑ i ∈ f.support,
          (Finsupp.single i.2
            ((if (i.1 : ℤ) - (i.2 : ℤ) + 1 < 0 then 0 else tP ^ ((i.1 : ℤ) - (i.2 : ℤ) + 1).toNat) *
              (phiV V (f i)).1 q p)) ab.2
      · refine Finset.sum_congr rfl fun k _ => by
          by_cases hk : k.2 = ab.2
          · simp only [hk, ↓reduceIte, Finsupp.single_eq_same]
          · simp only [hk, ↓reduceIte, Finsupp.single_eq_of_ne (Ne.symm hk)]
      · exact hval
    -- Now peel off `tP ^ ((ab.1 : ℤ) - (ab.2 : ℤ) + 1).toNat`!
    by_cases hneg : (ab.1 : ℤ) - (ab.2 : ℤ) + 1 < 0
    · have hhp := phiV_homogP V (isBiHomog_isHomogDeg (hf ab))
      simp only [IsHomogP, hneg, ↓reduceIte] at hhp
      rw [hhp]; rfl
    · let d₀ : ℕ := ((ab.1 : ℤ) - (ab.2 : ℤ) + 1).toNat
      let gP : ℕ →₀ ℝ := (f.support.filter (fun k => k.2 = ab.2)).sum fun k =>
        if (k.1 : ℤ) - (k.2 : ℤ) + 1 < 0 then 0 else
          Finsupp.single ((k.1 : ℤ) - (k.2 : ℤ) + 1).toNat ((phiV V (f k)).1 q p)
      have hgP : ∀ tP : ℝ, gP.sum (fun m c => c * tP ^ m) = 0 := by
        intro tP
        have hlin : ∀ s : Finset (ℕ × ℕ), ∀ h : (ℕ × ℕ) → (ℕ →₀ ℝ),
            (∑ k ∈ s, h k).sum (fun m c => c * tP ^ m) = ∑ k ∈ s, (h k).sum (fun m c => c * tP ^ m) := by
          intro s h; induction s using Finset.cons_induction with
          | empty => simp
          | cons k t hk ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih,
              Finsupp.sum_add_index' (fun m => zero_mul (tP ^ m)) (fun m c₁ c₂ => add_mul c₁ c₂ (tP ^ m))]
        simp only [gP]
        rw [hlin, ← hB_fixed tP]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [mul_comm]
      have hgP0 := real_poly_coeff_zero gP hgP
      have hval := congrArg (fun u : ℕ →₀ ℝ => u d₀) hgP0
      simp only [gP, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at hval
      rw [Finset.sum_eq_single ab] at hval
      · change (phiV V (f ab)).1 q p = 0
        simpa [hneg, d₀] using hval
      · intro k hk hne
        simp only [Finset.mem_filter] at hk
        split_ifs with hkneg
        · rfl
        · refine Finsupp.single_eq_of_ne fun heq => hne ?_
          have h1 : (k.1 : ℤ) - (k.2 : ℤ) + 1 = (ab.1 : ℤ) - (ab.2 : ℤ) + 1 := by
            have := congrArg (fun n : ℕ => (n : ℤ)) heq
            rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
            exact this.symm
          exact Prod.ext (by omega) hk.2
      · intro hnot
        exact absurd ((Finset.mem_filter (p := fun k => k.2 = ab.2)).mpr ⟨hab, rfl⟩) hnot
  · -- Backward direction: `toFreeLie e ∈ classPIdeal` → vanishing on all Euclidean systems!
    intro hmem d _ V hV q p
    rw [evalObs_eq_phiV ⟨V, hV⟩ e]
    have h0 : phiV ⟨V, hV⟩ (toFreeLie e) = 0 := classPIdeal_le_ker_phiV ⟨V, hV⟩ hmem
    rw [h0]; rfl
