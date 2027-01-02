import OMAStatements.S_arxiv_2112_05316_c3
import Mathlib

/-!
Disproof of Conjecture 6 of arXiv:2112.05316

Source: https://arxiv.org/abs/2112.05316
The cover and DP-coloring definitions in `OMAStatements.S_arxiv_2112_05316_c3` reuse
the framework from `arxiv-2112.05316-c2`.

We disprove Conjecture 6 by constructing a finite connected simple graph `G` and a triangle
`K` in `G` such that `P'_DP(G, K, m) > P_DP(G, m)` for arbitrarily large `m` (in fact, for
all sufficiently large `m = 6 * k + 2`).

Idea of the proof:
1. For a finite simple graph `G` on `n` vertices and a full `m`-fold cover `H` given by edge
   permutations `π`, inclusion-exclusion gives
   `numColorings H = ∑ S ⊆ E(G), (-1)^|S| * violCount π S`.
   Relative to a second cover, forests cancel, triangles contribute `(D(π_1) - D(π_2)) * m^(n-3)`
   where `D(π)` is the sum of permutation defects `m - fix(σ_T)` over all triangles `T`,
   4-cycles contribute `-d_C * m^(n-4)`, and all other terms with `n - c(S) = 3` are bounded
   by `O(D * m^(n-4))`, while terms with `n - c(S) ≥ 4` are `O(m^(n-4))`.
2. In any finite group (in particular `Equiv.Perm (Fin m)`), the Baumslag-Solitar relations
   `a * b * a⁻¹ = x` and `x^2 = b^3` force `[x, b] = 1`.
3. Conversely, for `m = 6 * k + 2` (`k ≥ 1`), there exist explicit permutations `A, B, X` in
   `Equiv.Perm (Fin m)` satisfying `A * B * A⁻¹ = X`, `defect (X^2 * B⁻¹^3) = 2`, and
   `defect (X * B * X⁻¹ * B⁻¹) = m` (a complete derangement).
4. We construct `G` from a 15-vertex base graph containing three 4-cycles representing `[x, b]`,
   attach four 2-ring triangulated disks imposing the Baumslag-Solitar relations (with a single
   designated triangle `K` carrying `x^2 * b^(-3)`), and reinforce every triangle other than `K`
   with a simplicial vertex of degree 3. Then our cover achieves `D = 2` and `3` derangement
   4-cycles (net `-m^(n-3)`), whereas every cover conducive to `K` either has all core triangles
   canonical (forcing `[x, b] = 1`, net `≥ 0`) or has some reinforced core triangle with defect
   `≥ 2` (forcing `D ≥ 4`, net `≥ +2 * m^(n-3)`).
-/

namespace OMA.P_arxiv_2112_05316_c3

open OMA.S_arxiv_2112_05316_c3 Finset

/-! Section 1: Finite-group Baumslag-Solitar lemma -/

lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  Equiv.symm_apply_apply σ x

lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  Equiv.apply_symm_apply σ x

lemma mod_lt_two_mul {x M : ℕ} (hM : 0 < M) (hx : x < 2 * M) :
    x % M = if x < M then x else x - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma bs23_comm {G : Type*} [Group G] [Finite G] {a b x : G}
    (h1 : a * b * a⁻¹ = x) (h2 : x ^ 2 = b ^ 3) :
    x * b * x⁻¹ * b⁻¹ = 1 := by
  have hconj : a * b ^ 2 * a⁻¹ = b ^ 3 := by
    have hsq : (a * b * a⁻¹) ^ 2 = a * b ^ 2 * a⁻¹ := by
      rw [sq, sq]; group
    rw [← hsq, h1, h2]
  have hord : orderOf (b ^ 2) = orderOf (b ^ 3) := by
    rw [← hconj, orderOf_eq_orderOf_iff]
    intro n
    rw [conj_pow]
    constructor
    · intro h; rw [h]; group
    · intro h
      have h' := congrArg (fun g => a⁻¹ * g * a) h
      simpa [mul_assoc] using h'
  rw [orderOf_pow, orderOf_pow] at hord
  set d := orderOf b
  have hd_pos : 0 < d := orderOf_pos b
  have hg2 : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
  have hg3 : Nat.gcd d 3 ∣ 3 := Nat.gcd_dvd_right d 3
  have hg_pos2 : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_right d (by omega)
  have hg_pos3 : 0 < Nat.gcd d 3 := Nat.gcd_pos_of_pos_right d (by omega)
  have hdiv2 : Nat.gcd d 2 ∣ d := Nat.gcd_dvd_left d 2
  have hdiv3 : Nat.gcd d 3 ∣ d := Nat.gcd_dvd_left d 3
  have hgcd_eq : Nat.gcd d 2 = Nat.gcd d 3 := by
    have e2 := Nat.div_mul_cancel hdiv2
    have e3 := Nat.div_mul_cancel hdiv3
    have hq_pos : 0 < d / Nat.gcd d 2 := Nat.div_pos (Nat.le_of_dvd hd_pos hdiv2) hg_pos2
    have hmul : (d / Nat.gcd d 2) * Nat.gcd d 2 = (d / Nat.gcd d 2) * Nat.gcd d 3 := by
      rw [e2, hord, e3]
    exact Nat.eq_of_mul_eq_mul_left hq_pos hmul
  have hg1 : Nat.gcd d 2 = 1 := by
    have h2le : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd (by omega) hg2
    have h3le : Nat.gcd d 3 ≤ 3 := Nat.le_of_dvd (by omega) hg3
    have h1 : Nat.gcd d 2 = 1 ∨ Nat.gcd d 2 = 2 := by omega
    rcases h1 with h | h
    · exact h
    · rw [h] at hgcd_eq
      rw [← hgcd_eq] at hg3
      omega
  have hd_odd : d % 2 = 1 := by
    by_contra hne
    have h2dvd : 2 ∣ d := by omega
    have h2gcd : 2 ∣ Nat.gcd d 2 := Nat.dvd_gcd h2dvd (dvd_refl 2)
    rw [hg1] at h2gcd
    omega
  have hb_eq : (b ^ 2) ^ (d / 2 + 1) = b := by
    rw [← pow_mul]
    have hexp : 2 * (d / 2 + 1) = d + 1 := by omega
    rw [hexp, pow_succ, pow_orderOf_eq_one, one_mul]
  have hx_pow : x = b ^ (3 * (d / 2 + 1)) := by
    calc x = a * b * a⁻¹ := h1.symm
      _ = a * (b ^ 2) ^ (d / 2 + 1) * a⁻¹ := by rw [hb_eq]
      _ = (a * b ^ 2 * a⁻¹) ^ (d / 2 + 1) := by rw [conj_pow]
      _ = (b ^ 3) ^ (d / 2 + 1) := by rw [hconj]
      _ = b ^ (3 * (d / 2 + 1)) := by rw [← pow_mul]
  rw [hx_pow]
  have hcomm : b ^ (3 * (d / 2 + 1)) * b = b * b ^ (3 * (d / 2 + 1)) := by
    rw [← pow_succ, ← pow_succ']
  calc b ^ (3 * (d / 2 + 1)) * b * (b ^ (3 * (d / 2 + 1)))⁻¹ * b⁻¹
      = (b * b ^ (3 * (d / 2 + 1))) * (b ^ (3 * (d / 2 + 1)))⁻¹ * b⁻¹ := by rw [hcomm]
    _ = 1 := by group

/-! Section 2: Permutation defects -/

def defect {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  (univ.filter (fun i : Fin m => σ i ≠ i)).card

def fixCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  (univ.filter (fun i : Fin m => σ i = i)).card

lemma fixCount_add_defect {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    fixCount σ + defect σ = m := by
  unfold fixCount defect
  have hdisj : Disjoint (univ.filter (fun i : Fin m => σ i = i))
      (univ.filter (fun i : Fin m => σ i ≠ i)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have hunion : univ.filter (fun i : Fin m => σ i = i) ∪
      univ.filter (fun i : Fin m => σ i ≠ i) = univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (σ i = i)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma defect_le {m : ℕ} (σ : Equiv.Perm (Fin m)) : defect σ ≤ m := by
  have := fixCount_add_defect σ; omega

lemma defect_one {m : ℕ} : defect (1 : Equiv.Perm (Fin m)) = 0 := by
  simp [defect]

lemma defect_eq_zero_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) : defect σ = 0 ↔ σ = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro i
    by_contra hne
    have hmem : i ∈ univ.filter (fun j : Fin m => σ j ≠ j) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
    have hpos : 0 < defect σ := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  · rintro rfl; exact defect_one

lemma defect_ne_one {m : ℕ} {σ : Equiv.Perm (Fin m)} (h : σ ≠ 1) : 2 ≤ defect σ := by
  have hex : ∃ i : Fin m, σ i ≠ i := by
    by_contra hall
    push_neg at hall
    exact h (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  have hj : σ (σ i) ≠ σ i := fun heq => hi (σ.injective heq)
  have hsub : ({i, σ i} : Finset (Fin m)) ⊆ univ.filter (fun x => σ x ≠ x) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  have hcard : ({i, σ i} : Finset (Fin m)).card = 2 := Finset.card_pair hi.symm
  calc 2 = ({i, σ i} : Finset (Fin m)).card := hcard.symm
    _ ≤ defect σ := Finset.card_le_card hsub

lemma defect_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) : defect σ⁻¹ = defect σ := by
  unfold defect
  apply Finset.card_nbij' (fun i => σ⁻¹ i) (fun i => σ i)
  · intro i hi
    have hne : σ⁻¹ i ≠ i := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    intro heq
    apply hne
    have := congrArg (fun x => σ⁻¹ x) heq
    simpa using this.symm
  · intro i hi
    have hne : σ i ≠ i := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    intro heq
    apply hne
    have := congrArg (fun x => σ x) heq
    simpa using this.symm
  · intro i _; simp
  · intro i _; simp

lemma defect_conj {m : ℕ} (ρ σ : Equiv.Perm (Fin m)) : defect (ρ * σ * ρ⁻¹) = defect σ := by
  unfold defect
  apply Finset.card_nbij' (fun i => ρ⁻¹ i) (fun i => ρ i)
  · intro i hi
    have hne : (ρ * σ * ρ⁻¹) i ≠ i := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    intro heq
    apply hne
    simp only [Equiv.Perm.mul_apply, heq, perm_apply_inv]
  · intro i hi
    have hne : σ i ≠ i := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    intro heq
    apply hne
    simp only [Equiv.Perm.mul_apply, perm_inv_apply] at heq
    exact ρ.injective heq
  · intro i _; exact perm_apply_inv ρ i
  · intro i _; exact perm_inv_apply ρ i

lemma defect_mul_le {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    defect (σ * τ) ≤ defect σ + defect τ := by
  unfold defect
  have hsub : univ.filter (fun i : Fin m => (σ * τ) i ≠ i) ⊆
      univ.filter (fun i : Fin m => σ i ≠ i) ∪ univ.filter (fun i : Fin m => τ i ≠ i) := by
    intro i hi
    have hne : σ (τ i) ≠ i := (Finset.mem_filter.1 hi).2
    rw [Finset.mem_union]
    by_cases hτ : τ i = i
    · left; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hτ] at hne⟩
    · right; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-! Section 3: Explicit permutations on `Fin (6 * k + 2)` -/

section explicit_perms

variable (k : ℕ)

def hVal (k : ℕ) : ℕ := 3 * k + 1
def mVal (k : ℕ) : ℕ := 6 * k + 2

lemma mVal_eq (k : ℕ) : mVal k = 2 * hVal k := by
  unfold mVal hVal; omega

def permB (k : ℕ) : Equiv.Perm (Fin (mVal k)) where
  toFun t := ⟨(t.val + 2 * k + 1) % mVal k, Nat.mod_lt _ (by unfold mVal; omega)⟩
  invFun t := ⟨(t.val + 4 * k + 1) % mVal k, Nat.mod_lt _ (by unfold mVal; omega)⟩
  left_inv t := by
    ext
    simp only [mVal]
    have ht : t.val < 6 * k + 2 := t.isLt
    rw [Nat.add_assoc, Nat.mod_add_mod]
    have h1 : t.val + 2 * k + 1 + (4 * k + 1) = t.val + (6 * k + 2) := by ring
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  right_inv t := by
    ext
    simp only [mVal]
    have ht : t.val < 6 * k + 2 := t.isLt
    rw [Nat.add_assoc, Nat.mod_add_mod]
    have h1 : t.val + 4 * k + 1 + (2 * k + 1) = t.val + (6 * k + 2) := by ring
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

def permX (k : ℕ) : Equiv.Perm (Fin (mVal k)) where
  toFun t :=
    if t.val < hVal k then
      ⟨hVal k + (t.val + k + 1) % hVal k, by
        have := Nat.mod_lt (t.val + k + 1) (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
    else
      ⟨(t.val - hVal k + 2 * k + 1) % hVal k, by
        have := Nat.mod_lt (t.val - hVal k + 2 * k + 1) (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
  invFun t :=
    if t.val < hVal k then
      ⟨hVal k + (t.val + k) % hVal k, by
        have := Nat.mod_lt (t.val + k) (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
    else
      ⟨(t.val - hVal k + 2 * k) % hVal k, by
        have := Nat.mod_lt (t.val - hVal k + 2 * k) (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
  left_inv t := by
    ext
    have ht : t.val < 6 * k + 2 := t.isLt
    dsimp only [mVal, hVal]
    by_cases hlt : t.val < 3 * k + 1
    · simp only [hlt, ↓reduceIte]
      have hge : ¬ (3 * k + 1 + (t.val + k + 1) % (3 * k + 1) < 3 * k + 1) := by omega
      simp only [hge, ↓reduceIte, add_tsub_cancel_left]
      rw [Nat.mod_add_mod]
      have h1 : t.val + k + 1 + 2 * k = t.val + (3 * k + 1) := by ring
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hlt2 : (t.val - (3 * k + 1) + 2 * k + 1) % (3 * k + 1) < 3 * k + 1 :=
        Nat.mod_lt _ (by omega)
      simp only [hlt2, ↓reduceIte]
      rw [Nat.mod_add_mod]
      have h1 : t.val - (3 * k + 1) + 2 * k + 1 + k = (t.val - (3 * k + 1)) + (3 * k + 1) := by ring
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv t := by
    ext
    have ht : t.val < 6 * k + 2 := t.isLt
    dsimp only [mVal, hVal]
    by_cases hlt : t.val < 3 * k + 1
    · simp only [hlt, ↓reduceIte]
      have hge : ¬ (3 * k + 1 + (t.val + k) % (3 * k + 1) < 3 * k + 1) := by omega
      simp only [hge, ↓reduceIte, add_tsub_cancel_left]
      rw [Nat.add_assoc, Nat.mod_add_mod]
      have h1 : t.val + k + (2 * k + 1) = t.val + (3 * k + 1) := by ring
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hlt2 : (t.val - (3 * k + 1) + 2 * k) % (3 * k + 1) < 3 * k + 1 :=
        Nat.mod_lt _ (by omega)
      simp only [hlt2, ↓reduceIte]
      have h1 : ((t.val - (3 * k + 1) + 2 * k) % (3 * k + 1) + k + 1) % (3 * k + 1) =
          t.val - (3 * k + 1) := by
        rw [Nat.add_assoc _ k 1, Nat.mod_add_mod]
        have h2 : t.val - (3 * k + 1) + 2 * k + (k + 1) = (t.val - (3 * k + 1)) + (3 * k + 1) := by ring
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]; omega

def permA (k : ℕ) : Equiv.Perm (Fin (mVal k)) where
  toFun t :=
    if t.val % 2 = 0 then
      ⟨(3 * (t.val / 2)) % hVal k, by
        have := Nat.mod_lt (3 * (t.val / 2)) (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
    else
      ⟨hVal k + (3 * (t.val / 2) + k + 2) % hVal k, by
        have := Nat.mod_lt (3 * (t.val / 2) + k + 2) (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
  invFun u :=
    if u.val < hVal k then
      ⟨2 * (((2 * k + 1) * u.val) % hVal k), by
        have := Nat.mod_lt ((2 * k + 1) * u.val) (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
    else
      ⟨2 * (((2 * k + 1) * (u.val - hVal k + 2 * k - 1)) % hVal k) + 1, by
        have := Nat.mod_lt ((2 * k + 1) * (u.val - hVal k + 2 * k - 1))
          (show 0 < hVal k by unfold hVal; omega)
        unfold mVal hVal at *; omega⟩
  left_inv t := by
    ext
    have ht : t.val < 6 * k + 2 := t.isLt
    dsimp only [mVal, hVal]
    by_cases hev : t.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hlt : (3 * (t.val / 2)) % (3 * k + 1) < 3 * k + 1 := Nat.mod_lt _ (by omega)
      simp only [hlt, ↓reduceIte]
      have hmod : ((2 * k + 1) * ((3 * (t.val / 2)) % (3 * k + 1))) % (3 * k + 1) = t.val / 2 := by
        rw [Nat.mul_mod_mod]
        have heq : (2 * k + 1) * (3 * (t.val / 2)) =
            (2 * (t.val / 2)) * (3 * k + 1) + t.val / 2 := by ring
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · simp only [hev, ↓reduceIte]
      have hge : ¬ (3 * k + 1 + (3 * (t.val / 2) + k + 2) % (3 * k + 1) < 3 * k + 1) := by omega
      simp only [hge, ↓reduceIte, add_tsub_cancel_left]
      have hmod : ((2 * k + 1) * ((3 * (t.val / 2) + k + 2) % (3 * k + 1) + 2 * k - 1)) %
          (3 * k + 1) = t.val / 2 := by
        by_cases hk0 : k = 0
        · subst hk0; simp; omega
        · have hsub : (3 * (t.val / 2) + k + 2) % (3 * k + 1) + 2 * k - 1 =
              (3 * (t.val / 2) + k + 2) % (3 * k + 1) + (2 * k - 1) := by omega
          rw [hsub]
          have hadd : ((3 * (t.val / 2) + k + 2) % (3 * k + 1) + (2 * k - 1)) % (3 * k + 1) =
              (3 * (t.val / 2) + k + 2 + (2 * k - 1)) % (3 * k + 1) := by
            rw [Nat.mod_add_mod]
          rw [Nat.mul_mod, hadd, ← Nat.mul_mod]
          have hlin : 3 * (t.val / 2) + k + 2 + (2 * k - 1) =
              3 * (t.val / 2) + (3 * k + 1) := by omega
          rw [hlin, Nat.mul_add, Nat.add_mul_mod_self_right]
          have heq : (2 * k + 1) * (3 * (t.val / 2)) =
              (2 * (t.val / 2)) * (3 * k + 1) + t.val / 2 := by ring
          rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  right_inv u := by
    ext
    have hu : u.val < 6 * k + 2 := u.isLt
    dsimp only [mVal, hVal]
    by_cases hlt : u.val < 3 * k + 1
    · simp only [hlt, ↓reduceIte]
      have hev : (2 * (((2 * k + 1) * u.val) % (3 * k + 1))) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
      rw [Nat.mul_mod_mod]
      have heq : 3 * ((2 * k + 1) * u.val) = (2 * u.val) * (3 * k + 1) + u.val := by ring
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hodd : ¬ ((2 * (((2 * k + 1) * (u.val - (3 * k + 1) + 2 * k - 1)) % (3 * k + 1)) + 1) % 2 = 0) := by
        omega
      simp only [hodd, ↓reduceIte]
      have hdiv : (2 * (((2 * k + 1) * (u.val - (3 * k + 1) + 2 * k - 1)) % (3 * k + 1)) + 1) / 2 =
          ((2 * k + 1) * (u.val - (3 * k + 1) + 2 * k - 1)) % (3 * k + 1) := by omega
      rw [hdiv]
      by_cases hk0 : k = 0
      · subst hk0; simp; omega
      · have hmod : (3 * (((2 * k + 1) * (u.val - (3 * k + 1) + 2 * k - 1)) % (3 * k + 1)) +
            k + 2) % (3 * k + 1) = u.val - (3 * k + 1) := by
          rw [Nat.add_assoc _ k 2, Nat.add_mod (3 * _), Nat.mul_mod_mod]
          have heq : 3 * ((2 * k + 1) * (u.val - (3 * k + 1) + 2 * k - 1)) =
              (2 * (u.val - (3 * k + 1) + 2 * k - 1)) * (3 * k + 1) +
              (u.val - (3 * k + 1) + 2 * k - 1) := by ring
          rw [heq, Nat.mul_add_mod_self_right, ← Nat.add_mod]
          have hlin : (u.val - (3 * k + 1) + 2 * k - 1) + (k + 2) =
              (3 * k + 1) + (u.val - (3 * k + 1)) := by omega
          rw [hlin, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega

lemma permA_mul_B_eq_X_mul_A (k : ℕ) :
    permA k * permB k = permX k * permA k := by
  ext t
  simp only [Equiv.Perm.mul_apply, permA, permB, permX, Equiv.coe_fn_mk]
  have ht : t.val < 6 * k + 2 := t.isLt
  dsimp only [mVal, hVal]
  have hmod_step : (t.val + 2 * k + 1) % (6 * k + 2) =
      if t.val + 2 * k + 1 < 6 * k + 2 then t.val + 2 * k + 1
      else t.val + 2 * k + 1 - (6 * k + 2) :=
    mod_lt_two_mul (by omega) (by omega)
  by_cases hev : t.val % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hodd : ¬ ((t.val + 2 * k + 1) % (6 * k + 2) % 2 = 0) := by
      rw [hmod_step]; split_ifs <;> omega
    have hlt : (3 * (t.val / 2)) % (3 * k + 1) < 3 * k + 1 := Nat.mod_lt _ (by omega)
    simp only [hodd, hlt, ↓reduceIte]
    congr 1
    have hd : (t.val + 2 * k + 1) % (6 * k + 2) / 2 = (t.val / 2 + k) % (3 * k + 1) := by
      rw [hmod_step, mod_lt_two_mul (by omega : 0 < 3 * k + 1) (by omega)]
      split_ifs <;> omega
    rw [hd, Nat.add_assoc _ k 2, Nat.add_mod (3 * _), Nat.mul_mod_mod, ← Nat.add_mod]
    have h1 : 3 * (t.val / 2 + k) + (k + 2) = (3 * k + 1) + (3 * (t.val / 2) + (k + 1)) := by ring
    rw [h1, Nat.add_mod_left, Nat.add_assoc _ k 1, Nat.mod_add_mod]
  · simp only [hev, ↓reduceIte]
    have hev2 : (t.val + 2 * k + 1) % (6 * k + 2) % 2 = 0 := by
      rw [hmod_step]; split_ifs <;> omega
    have hge : ¬ (3 * k + 1 + (3 * (t.val / 2) + k + 2) % (3 * k + 1) < 3 * k + 1) := by omega
    simp only [hev2, hge, ↓reduceIte, add_tsub_cancel_left]
    have hd : (t.val + 2 * k + 1) % (6 * k + 2) / 2 = (t.val / 2 + k + 1) % (3 * k + 1) := by
      rw [hmod_step, mod_lt_two_mul (by omega : 0 < 3 * k + 1) (by omega)]
      split_ifs <;> omega
    rw [hd, Nat.mul_mod_mod, Nat.add_assoc _ (2 * k) 1, Nat.mod_add_mod]
    have h1 : 3 * (t.val / 2 + k + 1) = (3 * (t.val / 2) + k + 2) + (2 * k + 1) := by ring
    rw [h1]

lemma permA_conj_B (k : ℕ) : permA k * permB k * (permA k)⁻¹ = permX k := by
  rw [permA_mul_B_eq_X_mul_A]; group

lemma permB_pow3 (k : ℕ) (t : Fin (mVal k)) :
    ((permB k) ^ 3) t = ⟨(t.val + 1) % mVal k, Nat.mod_lt _ (by unfold mVal; omega)⟩ := by
  have h3 : (permB k) ^ 3 = permB k * (permB k * permB k) := by rw [pow_succ, pow_succ, pow_one]; group
  rw [h3]
  ext
  simp only [Equiv.Perm.mul_apply, permB, Equiv.coe_fn_mk]
  set v : ℕ := t.val
  dsimp only [mVal]
  have h1 : ((v + 2 * k + 1) % (6 * k + 2) + 2 * k + 1) % (6 * k + 2) + 2 * k + 1 ≡
      v + 2 * k + 1 + 2 * k + 1 + 2 * k + 1 [MOD 6 * k + 2] := by
    have ha : (v + 2 * k + 1) % (6 * k + 2) ≡ v + 2 * k + 1 [MOD 6 * k + 2] := Nat.mod_modEq _ _
    have hb : ((v + 2 * k + 1) % (6 * k + 2) + 2 * k + 1) % (6 * k + 2) ≡
        v + 2 * k + 1 + 2 * k + 1 [MOD 6 * k + 2] :=
      (Nat.mod_modEq _ _).trans ((ha.add_right (2 * k)).add_right 1)
    exact (hb.add_right (2 * k)).add_right 1
  have h2 : v + 2 * k + 1 + 2 * k + 1 + 2 * k + 1 = (v + 1) + (6 * k + 2) := by ring
  have h3' : (((v + 2 * k + 1) % (6 * k + 2) + 2 * k + 1) % (6 * k + 2) + 2 * k + 1) % (6 * k + 2) =
      (v + 2 * k + 1 + 2 * k + 1 + 2 * k + 1) % (6 * k + 2) := h1
  rw [h3', h2, Nat.add_mod_right]

lemma permX_pow2 (k : ℕ) (t : Fin (mVal k)) :
    ((permX k) ^ 2) t =
      if t.val < hVal k then
        ⟨(t.val + 1) % hVal k, by
          have := Nat.mod_lt (t.val + 1) (show 0 < hVal k by unfold hVal; omega)
          unfold mVal hVal at *; omega⟩
      else
        ⟨hVal k + (t.val - hVal k + 1) % hVal k, by
          have := Nat.mod_lt (t.val - hVal k + 1) (show 0 < hVal k by unfold hVal; omega)
          unfold mVal hVal at *; omega⟩ := by
  rw [sq]
  ext
  simp only [Equiv.Perm.mul_apply, permX, Equiv.coe_fn_mk]
  have ht : t.val < 6 * k + 2 := t.isLt
  dsimp only [mVal, hVal]
  by_cases hlt : t.val < 3 * k + 1
  · simp only [hlt, ↓reduceIte]
    have hge : ¬ (3 * k + 1 + (t.val + k + 1) % (3 * k + 1) < 3 * k + 1) := by omega
    simp only [hge, ↓reduceIte, add_tsub_cancel_left]
    rw [Nat.add_assoc, Nat.mod_add_mod]
    have h1 : t.val + k + 1 + (2 * k + 1) = (t.val + 1) + (3 * k + 1) := by ring
    rw [h1, Nat.add_mod_right]
  · simp only [hlt, ↓reduceIte]
    have hlt2 : (t.val - (3 * k + 1) + 2 * k + 1) % (3 * k + 1) < 3 * k + 1 :=
      Nat.mod_lt _ (by omega)
    simp only [hlt2, ↓reduceIte]
    congr 1
    rw [Nat.add_assoc, Nat.mod_add_mod]
    have h1 : t.val - (3 * k + 1) + 2 * k + 1 + (k + 1) = (t.val - (3 * k + 1) + 1) + (3 * k + 1) := by ring
    rw [h1, Nat.add_mod_right]

lemma defect_permX2_B3 (k : ℕ) :
    defect ((permX k) ^ 2 * ((permB k) ^ 3)⁻¹) = 2 := by
  have hconj : defect ((permX k) ^ 2 * ((permB k) ^ 3)⁻¹) =
      defect (((permB k) ^ 3)⁻¹ * (permX k) ^ 2) := by
    have := defect_conj ((permB k) ^ 3) (((permB k) ^ 3)⁻¹ * (permX k) ^ 2)
    simpa [mul_assoc] using this
  rw [hconj]
  unfold defect
  let t1 : Fin (mVal k) := ⟨hVal k - 1, by unfold mVal hVal; omega⟩
  let t2 : Fin (mVal k) := ⟨mVal k - 1, by unfold mVal; omega⟩
  have hne : t1 ≠ t2 := by
    intro h
    have hv : t1.val = t2.val := congrArg Fin.val h
    dsimp only [t1, t2, mVal, hVal] at hv; omega
  have hset : univ.filter (fun t : Fin (mVal k) => (((permB k) ^ 3)⁻¹ * (permX k) ^ 2) t ≠ t) =
      {t1, t2} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    have hiff : ((permB k) ^ 3)⁻¹ (((permX k) ^ 2) t) ≠ t ↔
        ((permX k) ^ 2) t ≠ ((permB k) ^ 3) t := by
      constructor <;> intro h heq <;> apply h
      · rw [heq, perm_inv_apply]
      · have := congrArg (fun x => ((permB k) ^ 3) x) heq
        simpa [perm_apply_inv] using this
    rw [hiff, permX_pow2, permB_pow3]
    have ht : t.val < 6 * k + 2 := t.isLt
    dsimp only [t1, t2, mVal, hVal]
    constructor
    · intro hne2
      by_cases hlt : t.val < 3 * k + 1
      · simp only [hlt, ↓reduceIte] at hne2
        left; ext; simp only
        by_contra hne3
        apply hne2; ext; simp only
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp only [hlt, ↓reduceIte] at hne2
        right; ext; simp only
        by_contra hne3
        apply hne2; ext; simp only
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (rfl | rfl)
      · have hlt : 3 * k + 1 - 1 < 3 * k + 1 := by omega
        simp only [hlt, ↓reduceIte]
        intro h; have hv := congrArg Fin.val h; simp only at hv
        rw [show 3 * k + 1 - 1 + 1 = 3 * k + 1 by omega, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : 3 * k + 1 < 6 * k + 2)] at hv
        omega
      · have hge : ¬ (6 * k + 2 - 1 < 3 * k + 1) := by omega
        simp only [hge, ↓reduceIte]
        intro h; have hv := congrArg Fin.val h; simp only at hv
        rw [show 6 * k + 2 - 1 - (3 * k + 1) + 1 = 3 * k + 1 by omega, Nat.mod_self,
          show 6 * k + 2 - 1 + 1 = 6 * k + 2 by omega, Nat.mod_self] at hv
        omega
  rw [hset, Finset.card_pair hne]

lemma permX_B_ne_B_X {k : ℕ} (hk : 1 ≤ k) (t : Fin (mVal k)) :
    permX k (permB k t) ≠ permB k (permX k t) := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [permX, permB, Equiv.coe_fn_mk] at hv
  have ht : t.val < 6 * k + 2 := t.isLt
  dsimp only [mVal, hVal] at hv
  have hmB : (t.val + 2 * k + 1) % (6 * k + 2) =
      if t.val + 2 * k + 1 < 6 * k + 2 then t.val + 2 * k + 1
      else t.val + 2 * k + 1 - (6 * k + 2) :=
    mod_lt_two_mul (by omega) (by omega)
  by_cases h1 : t.val < 3 * k + 1
  · simp only [h1, ↓reduceIte] at hv
    have hm1 : (t.val + k + 1) % (3 * k + 1) =
        if t.val + k + 1 < 3 * k + 1 then t.val + k + 1
        else t.val + k + 1 - (3 * k + 1) :=
      mod_lt_two_mul (by omega) (by omega)
    have hm2 : (3 * k + 1 + (t.val + k + 1) % (3 * k + 1) + 2 * k + 1) % (6 * k + 2) =
        if 3 * k + 1 + (t.val + k + 1) % (3 * k + 1) + 2 * k + 1 < 6 * k + 2 then
          3 * k + 1 + (t.val + k + 1) % (3 * k + 1) + 2 * k + 1
        else 3 * k + 1 + (t.val + k + 1) % (3 * k + 1) + 2 * k + 1 - (6 * k + 2) :=
      mod_lt_two_mul (by omega) (by have := Nat.mod_lt (t.val + k + 1) (by omega : 0 < 3 * k + 1); omega)
    by_cases h2 : (t.val + 2 * k + 1) % (6 * k + 2) < 3 * k + 1
    · simp only [h2, ↓reduceIte] at hv
      have hm3 : ((t.val + 2 * k + 1) % (6 * k + 2) + k + 1) % (3 * k + 1) =
          if (t.val + 2 * k + 1) % (6 * k + 2) + k + 1 < 3 * k + 1 then
            (t.val + 2 * k + 1) % (6 * k + 2) + k + 1
          else (t.val + 2 * k + 1) % (6 * k + 2) + k + 1 - (3 * k + 1) :=
        mod_lt_two_mul (by omega) (by omega)
      rw [hm3, hm2, hm1, hmB] at hv
      rw [hmB] at h2
      split_ifs at hv h2 <;> omega
    · simp only [h2, ↓reduceIte] at hv
      have hm3 : ((t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1) % (3 * k + 1) =
          if (t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1 < 3 * k + 1 then
            (t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1
          else (t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1 - (3 * k + 1) :=
        mod_lt_two_mul (by omega) (by have := Nat.mod_lt (t.val + 2 * k + 1) (by omega : 0 < 6 * k + 2); omega)
      rw [hm3, hm2, hm1, hmB] at hv
      rw [hmB] at h2
      split_ifs at hv h2 <;> omega
  · simp only [h1, ↓reduceIte] at hv
    have hm1 : (t.val - (3 * k + 1) + 2 * k + 1) % (3 * k + 1) =
        if t.val - (3 * k + 1) + 2 * k + 1 < 3 * k + 1 then t.val - (3 * k + 1) + 2 * k + 1
        else t.val - (3 * k + 1) + 2 * k + 1 - (3 * k + 1) :=
      mod_lt_two_mul (by omega) (by omega)
    have hm2 : ((t.val - (3 * k + 1) + 2 * k + 1) % (3 * k + 1) + 2 * k + 1) % (6 * k + 2) =
        (t.val - (3 * k + 1) + 2 * k + 1) % (3 * k + 1) + 2 * k + 1 :=
      Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val - (3 * k + 1) + 2 * k + 1) (by omega : 0 < 3 * k + 1); omega)
    by_cases h2 : (t.val + 2 * k + 1) % (6 * k + 2) < 3 * k + 1
    · simp only [h2, ↓reduceIte] at hv
      have hm3 : ((t.val + 2 * k + 1) % (6 * k + 2) + k + 1) % (3 * k + 1) =
          if (t.val + 2 * k + 1) % (6 * k + 2) + k + 1 < 3 * k + 1 then
            (t.val + 2 * k + 1) % (6 * k + 2) + k + 1
          else (t.val + 2 * k + 1) % (6 * k + 2) + k + 1 - (3 * k + 1) :=
        mod_lt_two_mul (by omega) (by omega)
      rw [hm3, hm2, hm1, hmB] at hv
      rw [hmB] at h2
      split_ifs at hv h2 <;> omega
    · simp only [h2, ↓reduceIte] at hv
      have hm3 : ((t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1) % (3 * k + 1) =
          if (t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1 < 3 * k + 1 then
            (t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1
          else (t.val + 2 * k + 1) % (6 * k + 2) - (3 * k + 1) + 2 * k + 1 - (3 * k + 1) :=
        mod_lt_two_mul (by omega) (by have := Nat.mod_lt (t.val + 2 * k + 1) (by omega : 0 < 6 * k + 2); omega)
      rw [hm3, hm2, hm1, hmB] at hv
      rw [hmB] at h2
      split_ifs at hv h2 <;> omega

lemma defect_comm_XB {k : ℕ} (hk : 1 ≤ k) :
    defect (permX k * permB k * (permX k)⁻¹ * (permB k)⁻¹) = mVal k := by
  unfold defect
  have hall : univ.filter
      (fun t : Fin (mVal k) => (permX k * permB k * (permX k)⁻¹ * (permB k)⁻¹) t ≠ t) = univ := by
    ext t
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true, Equiv.Perm.mul_apply]
    intro heq
    have h1 := permX_B_ne_B_X hk ((permX k)⁻¹ ((permB k)⁻¹ t))
    rw [perm_apply_inv] at h1
    exact h1 (heq.trans (perm_apply_inv (permB k) t).symm)
  rw [hall, Finset.card_univ, Fintype.card_fin]

end explicit_perms

/-! Section 4: Full covers via edge permutations and inclusion-exclusion -/

section cover_ie

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A symmetric permutation assignment on edges of `G`. -/
structure PermAssign (G : SimpleGraph V) (m : ℕ) where
  π : V → V → Equiv.Perm (Fin m)
  symm : ∀ u v, G.Adj u v → π v u = (π u v)⁻¹

def coverOfAssign {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) :
    SimpleGraph (V × Fin m) where
  Adj p q := G.Adj p.1 q.1 ∧ P.π p.1 q.1 p.2 = q.2
  symm := ⟨fun p q ⟨hadj, heq⟩ => ⟨hadj.symm, by rw [P.symm _ _ hadj, ← heq, perm_inv_apply]⟩⟩
  loopless := ⟨fun p ⟨hadj, _⟩ => G.loopless.irrefl p.1 hadj⟩

lemma coverOfAssign_isFullCover {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) :
    IsFullCover G m (coverOfAssign P) := by
  refine ⟨⟨fun x y i j h => h.1, fun x y i j k h1 h2 => h1.2.symm.trans h2.2⟩, ?_⟩
  intro x y hxy i
  exact ⟨P.π x y i, hxy, rfl⟩

noncomputable def assignOfFullCover {G : SimpleGraph V} {m : ℕ} {H : SimpleGraph (V × Fin m)}
    (hH : IsFullCover G m H) : PermAssign G m := by
  classical
  refine ⟨fun u v => if h : G.Adj u v then
    { toFun := fun i => (hH.2 u v h i).choose
      invFun := fun j => (hH.2 v u h.symm j).choose
      left_inv := fun i => hH.1.2 v u _ _ _ (hH.2 v u h.symm _).choose_spec
        ((hH.2 u v h i).choose_spec.symm)
      right_inv := fun j => hH.1.2 u v _ _ _ (hH.2 u v h _).choose_spec
        ((hH.2 v u h.symm j).choose_spec.symm) }
    else 1, ?_⟩
  intro u v huv
  ext j
  simp only [dif_pos huv, dif_pos huv.symm]
  rfl

lemma coverOfAssign_assignOfFullCover {G : SimpleGraph V} {m : ℕ} {H : SimpleGraph (V × Fin m)}
    (hH : IsFullCover G m H) :
    coverOfAssign (assignOfFullCover hH) = H := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [coverOfAssign, assignOfFullCover]
  constructor
  · rintro ⟨huv, heq⟩
    simp only [dif_pos huv, Equiv.coe_fn_mk] at heq
    rw [← heq]
    exact (hH.2 u v huv i).choose_spec
  · intro hadj
    have huv : G.Adj u v := hH.1.1 u v i j hadj
    refine ⟨huv, ?_⟩
    simp only [dif_pos huv, Equiv.coe_fn_mk]
    exact hH.1.2 u v i _ j (hH.2 u v huv i).choose_spec hadj

lemma assign_conducive_tri {G : SimpleGraph V} {K : Set V} {m : ℕ} {H : SimpleGraph (V × Fin m)}
    (hC : IsConducive G K m H) {a b c : V}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    let P := assignOfFullCover hC.1
    P.π c a * P.π b c * P.π a b = 1 := by
  obtain ⟨hfull, φ, hφ⟩ := hC
  intro P
  have hP : ∀ u ∈ K, ∀ v ∈ K, G.Adj u v → ∀ i, φ v (P.π u v i) = φ u i := by
    intro u hu v hv huv i
    have hadj : H.Adj (u, i) (v, P.π u v i) := by
      rw [← coverOfAssign_assignOfFullCover hfull]
      exact ⟨huv, rfl⟩
    exact ((hφ u hu v hv huv i (P.π u v i)).1 hadj).symm
  apply Equiv.ext
  intro i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  apply (φ a).injective
  rw [hP c hc a ha hca, hP b hb c hc hbc, hP a ha b hb hab]

/-- Holonomy of a triangle `(a, b, c)`. -/
def triHol {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) (a b c : V) : Equiv.Perm (Fin m) :=
  P.π c a * P.π b c * P.π a b

/-- Holonomy of a 4-cycle `(a, b, c, d)`. -/
def c4Hol {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) (a b c d : V) : Equiv.Perm (Fin m) :=
  P.π d a * P.π c d * P.π b c * P.π a b

omit [Fintype V] [DecidableEq V] in
lemma defect_triHol_cycle {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c : V}
    (hab : G.Adj a b) :
    defect (triHol P b c a) = defect (triHol P a b c) := by
  have h : triHol P b c a = P.π a b * triHol P a b c * (P.π a b)⁻¹ := by
    unfold triHol
    group
  rw [h, defect_conj]

omit [Fintype V] [DecidableEq V] in
lemma defect_triHol_swap {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    defect (triHol P a c b) = defect (triHol P a b c) := by
  have h : triHol P a c b = (triHol P a b c)⁻¹ := by
    unfold triHol
    rw [P.symm _ _ hca.symm, P.symm _ _ hbc.symm, P.symm _ _ hab.symm]
    group
  rw [h, defect_inv]

lemma defect_triHol_perm {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m)
    {a b c a' b' c' : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (heq : ({a, b, c} : Finset V) = {a', b', c'})
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hca' : c' ≠ a') :
    defect (triHol P a' b' c') = defect (triHol P a b c) := by
  have ha' : a' = a ∨ a' = b ∨ a' = c := by
    have : a' ∈ ({a, b, c} : Finset V) := by rw [heq]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hb' : b' = a ∨ b' = b ∨ b' = c := by
    have : b' ∈ ({a, b, c} : Finset V) := by rw [heq]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hc' : c' = a ∨ c' = b ∨ c' = c := by
    have : c' ∈ ({a, b, c} : Finset V) := by rw [heq]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  rcases ha' with rfl | rfl | rfl
  · rcases hb' with rfl | rfl | rfl
    · exact absurd rfl hab'
    · rcases hc' with rfl | rfl | rfl
      · exact absurd rfl hca'
      · exact absurd rfl hbc'
      · rfl
    · rcases hc' with rfl | rfl | rfl
      · exact absurd rfl hca'
      · exact defect_triHol_swap P hab hbc hca
      · exact absurd rfl hbc'
  · rcases hb' with rfl | rfl | rfl
    · rcases hc' with rfl | rfl | rfl
      · exact absurd rfl hbc'
      · exact absurd rfl hca'
      · exact (defect_triHol_swap P hbc hca hab).trans (defect_triHol_cycle P hab)
    · exact absurd rfl hab'
    · rcases hc' with rfl | rfl | rfl
      · exact defect_triHol_cycle P hab
      · exact absurd rfl hca'
      · exact absurd rfl hbc'
  · rcases hb' with rfl | rfl | rfl
    · rcases hc' with rfl | rfl | rfl
      · exact absurd rfl hbc'
      · exact (defect_triHol_cycle P hbc).trans (defect_triHol_cycle P hab)
      · exact absurd rfl hca'
    · rcases hc' with rfl | rfl | rfl
      · exact (defect_triHol_swap P hca hab hbc).trans
          ((defect_triHol_cycle P hbc).trans (defect_triHol_cycle P hab))
      · exact absurd rfl hbc'
      · exact absurd rfl hca'
    · exact absurd rfl hab'

lemma defect_c4Hol_cycle {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c d : V} :
    defect (c4Hol P b c d a) = defect (c4Hol P a b c d) := by
  have h : c4Hol P b c d a = P.π a b * c4Hol P a b c d * (P.π a b)⁻¹ := by
    unfold c4Hol; group
  rw [h, defect_conj]

lemma defect_c4Hol_rev {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    defect (c4Hol P a d c b) = defect (c4Hol P a b c d) := by
  have h : c4Hol P a d c b = (c4Hol P a b c d)⁻¹ := by
    unfold c4Hol
    rw [P.symm _ _ hab.symm, P.symm _ _ hbc.symm, P.symm _ _ hcd.symm, P.symm _ _ hda.symm]
    group
  rw [h, defect_inv]

lemma defect_c4Hol_chord_ac {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c d : V}
    (hac : G.Adj a c) :
    defect (c4Hol P a b c d) ≤ defect (triHol P a c d) + defect (triHol P a b c) := by
  have h : c4Hol P a b c d = triHol P a c d * triHol P a b c := by
    unfold c4Hol triHol
    rw [P.symm _ _ hac]
    group
  rw [h]
  exact defect_mul_le _ _

lemma defect_c4Hol_chord_bd {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c d : V}
    (hbd : G.Adj b d) :
    defect (c4Hol P a b c d) ≤ defect (triHol P b d a) + defect (triHol P b c d) := by
  rw [← defect_c4Hol_cycle (a := a)]
  exact defect_c4Hol_chord_ac P hbd

lemma defect_triHol_k4 {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {u v w z : V}
    (hzu : G.Adj z u) (hzv : G.Adj z v) (hzw : G.Adj z w) :
    defect (triHol P u v w) ≤
      defect (triHol P z w u) + defect (triHol P z v w) + defect (triHol P z u v) := by
  have h : triHol P z w u * (triHol P z v w * triHol P z u v) =
      P.π u z * triHol P u v w * (P.π u z)⁻¹ := by
    unfold triHol
    rw [P.symm _ _ hzu.symm, P.symm _ _ hzv.symm, P.symm _ _ hzw.symm]
    group
  have h1 : defect (triHol P u v w) =
      defect (triHol P z w u * (triHol P z v w * triHol P z u v)) := by
    rw [h, defect_conj]
  rw [h1]
  calc defect (triHol P z w u * (triHol P z v w * triHol P z u v))
      ≤ defect (triHol P z w u) + defect (triHol P z v w * triHol P z u v) := defect_mul_le _ _
    _ ≤ defect (triHol P z w u) + (defect (triHol P z v w) + defect (triHol P z u v)) :=
        Nat.add_le_add_left (defect_mul_le _ _) _
    _ = defect (triHol P z w u) + defect (triHol P z v w) + defect (triHol P z u v) := by omega

/-- The finset of all triangles of `G` (as 3-element clique finsets). -/
noncomputable def triangles (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact univ.filter (fun t : Finset V => t.card = 3 ∧ G.IsClique (t : Set V))

lemma mem_triangles_iff {G : SimpleGraph V} {t : Finset V} :
    t ∈ triangles G ↔ t.card = 3 ∧ G.IsClique (t : Set V) := by
  classical
  simp [triangles]

lemma tri_exists_triple {G : SimpleGraph V} {t : Finset V} (ht : t ∈ triangles G) :
    ∃ a b c : V, t = {a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  rw [mem_triangles_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.1
  exact ⟨a, b, c, rfl, ht.2 (by simp) (by simp) hab,
    ht.2 (by simp) (by simp) hbc, ht.2 (by simp) (by simp) hac.symm⟩

/-- Defect of an unordered triangle `t ∈ triangles G`. -/
noncomputable def triDefect {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) (t : Finset V) : ℕ :=
  if ht : t ∈ triangles G then
    let a := (tri_exists_triple ht).choose
    let b := (tri_exists_triple ht).choose_spec.choose
    let c := (tri_exists_triple ht).choose_spec.choose_spec.choose
    defect (triHol P a b c)
  else 0

lemma triDefect_eq {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    triDefect P {a, b, c} = defect (triHol P a b c) := by
  have ht : ({a, b, c} : Finset V) ∈ triangles G := by
    rw [mem_triangles_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, hca.ne.symm]
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hxy
  unfold triDefect
  rw [dif_pos ht]
  set a' := (tri_exists_triple ht).choose
  set b' := (tri_exists_triple ht).choose_spec.choose
  set c' := (tri_exists_triple ht).choose_spec.choose_spec.choose
  obtain ⟨heq, hab', hbc', hca'⟩ := (tri_exists_triple ht).choose_spec.choose_spec.choose_spec
  exact defect_triHol_perm P hab hbc hca heq hab'.ne hbc'.ne hca'.ne

/-- Total triangle defect `D(P)` of a cover. -/
noncomputable def totalTriDefect {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) : ℕ :=
  ∑ t ∈ triangles G, triDefect P t

lemma triDefect_le_total {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    defect (triHol P a b c) ≤ totalTriDefect P := by
  rw [← triDefect_eq P hab hbc hca]
  have ht : ({a, b, c} : Finset V) ∈ triangles G := by
    rw [mem_triangles_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, hca.ne.symm]
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hxy
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht

/-! Inclusion-exclusion machinery -/

variable [Fintype (Sym2 V)]

lemma adj_of_mem_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : s(u, v) ∈ G.edgeFinset) : G.Adj u v :=
  (G.mem_edgeSet (v := u) (w := v)).1 (G.mem_edgeFinset.1 h)

lemma mem_edgeFinset_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : s(u, v) ∈ G.edgeFinset :=
  G.mem_edgeFinset.2 ((G.mem_edgeSet (v := u) (w := v)).2 h)

lemma card_univ_sdiff (s : Finset V) : (univ \ s).card = Fintype.card V - s.card := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  rw [Finset.card_univ] at h
  omega

lemma card_c3_edges {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({s(a, b), s(b, c), s(c, a)} : Finset (Sym2 V)).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1
    · exact hab h1.symm
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hca h1.symm
    · rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 h) with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hab h2.symm
      · exact hbc h2

lemma card_c4_edges {a b c d : V} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 V)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hcd h1
    · exact hac h1.symm
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc h1
      · exact hbd h1
    · rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 h) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hbd h1
      · exact hcd h2
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hac h1
    · rcases Finset.mem_insert.1 h with h | h
      · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hac h1
        · exact hbc h2
      · rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 h) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hab h2.symm
        · exact hbd h2

def violatesEdge {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) (e : Sym2 V)
    (c : V → Fin m) : Prop :=
  ∃ u v : V, e = s(u, v) ∧ P.π u v (c u) = c v

def violatesSet {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) (S : Finset (Sym2 V))
    (c : V → Fin m) : Prop :=
  ∀ e ∈ S, violatesEdge P e c

lemma violatesEdge_mk {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {u v : V}
    (huv : G.Adj u v) (c : V → Fin m) :
    violatesEdge P s(u, v) c ↔ P.π u v (c u) = c v := by
  constructor
  · rintro ⟨x, y, hxy, hpi⟩
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpi
    · rw [P.symm _ _ huv] at hpi
      have := congrArg (fun z => P.π u v z) hpi
      simpa [Equiv.apply_symm_apply] using this.symm
  · intro h; exact ⟨u, v, rfl, h⟩

noncomputable def violCount {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m)
    (S : Finset (Sym2 V)) : ℕ := by
  classical
  exact (univ.filter (violatesSet P S)).card

lemma isDPColoring_iff_no_viol {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PermAssign G m) (c : V → Fin m) :
    IsDPColoring (coverOfAssign P) c ↔ ∀ e ∈ G.edgeFinset, ¬ violatesEdge P e c := by
  constructor
  · intro hc e he hv
    obtain ⟨u, v, rfl, hpi⟩ := hv
    have huv : G.Adj u v := adj_of_mem_edgeFinset he
    exact hc u v ⟨huv, hpi⟩
  · intro h x y ⟨hxy, hpi⟩
    exact h s(x, y) (mem_edgeFinset_of_adj hxy) ⟨x, y, rfl, hpi⟩

lemma inclusion_exclusion {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m) :
    (numColorings (coverOfAssign P) : ℤ) =
      ∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card * (violCount P S : ℤ) := by
  classical
  have hnum : numColorings (coverOfAssign P) =
      (univ.filter (IsDPColoring (coverOfAssign P))).card := by
    unfold numColorings
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hnum, Finset.card_filter, Nat.cast_sum]
  have hpt : ∀ c : V → Fin m,
      ((if IsDPColoring (coverOfAssign P) c then 1 else 0 : ℕ) : ℤ) =
        ∑ S ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ S.card * (if violatesSet P S c then 1 else 0) := by
    intro c
    have hcast : ((if IsDPColoring (coverOfAssign P) c then 1 else 0 : ℕ) : ℤ) =
        if IsDPColoring (coverOfAssign P) c then (1 : ℤ) else 0 := by
      split_ifs <;> simp
    have hprod :
        ∏ e ∈ G.edgeFinset, ((if violatesEdge P e c then (-1 : ℤ) else 0) + 1) =
          if IsDPColoring (coverOfAssign P) c then (1 : ℤ) else 0 := by
      by_cases hc : IsDPColoring (coverOfAssign P) c
      · rw [if_pos hc]
        apply Finset.prod_eq_one
        intro e he
        have hnv := (isDPColoring_iff_no_viol P c).1 hc e he
        simp [hnv]
      · rw [if_neg hc]
        rw [isDPColoring_iff_no_viol] at hc
        push_neg at hc
        obtain ⟨e, he, hv⟩ := hc
        exact Finset.prod_eq_zero he (by simp [hv])
    rw [hcast, ← hprod, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_const_one, mul_one]
    by_cases hS : violatesSet P S c
    · rw [if_pos hS, mul_one]
      calc ∏ e ∈ S, (if violatesEdge P e c then (-1 : ℤ) else 0)
          = ∏ _e ∈ S, (-1 : ℤ) := Finset.prod_congr rfl (fun e he => by simp [hS e he])
        _ = (-1 : ℤ) ^ S.card := Finset.prod_const _
    · rw [if_neg hS, mul_zero]
      unfold violatesSet at hS
      push_neg at hS
      obtain ⟨e, he, hne⟩ := hS
      exact Finset.prod_eq_zero he (by simp [hne])
  simp_rw [hpt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.mul_sum]
  congr 1
  unfold violCount
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp

/-- Spanning subgraph corresponding to an edge finset `S`. -/
def subG (S : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

noncomputable def compCount (S : Finset (Sym2 V)) : ℕ := by
  classical
  exact Fintype.card (subG S).ConnectedComponent

lemma compCount_le (S : Finset (Sym2 V)) : compCount S ≤ Fintype.card V := by
  classical
  unfold compCount
  exact Fintype.card_le_of_surjective _ (fun C => ⟨C.out, C.out_eq⟩)

lemma subG_adj_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) (u v : V) :
    (subG S).Adj u v ↔ s(u, v) ∈ S := by
  simp only [subG, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
  intro hmem
  exact (adj_of_mem_edgeFinset (hS hmem)).ne

lemma walkPerm_eq {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    {c1 c2 : V → Fin m} (hc1 : violatesSet P S c1) (hc2 : violatesSet P S c2)
    {a b : V} (w : (subG S).Walk a b) (h0 : c1 a = c2 a) : c1 b = c2 b := by
  induction w with
  | nil => exact h0
  | @cons x y z hxy _ ih =>
    apply ih
    have hmem : s(x, y) ∈ S := (subG_adj_iff hS x y).1 hxy
    have hadj : G.Adj x y := adj_of_mem_edgeFinset (hS hmem)
    have h1 := (violatesEdge_mk P hadj c1).1 (hc1 _ hmem)
    have h2 := (violatesEdge_mk P hadj c2).1 (hc2 _ hmem)
    rw [← h1, ← h2, h0]

def walkPerm {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m) {S : Finset (Sym2 V)} :
    ∀ {a b : V}, (subG S).Walk a b → Equiv.Perm (Fin m)
  | _, _, .nil => 1
  | a, _, .cons (v := b) _ w' => walkPerm P w' * P.π a b

lemma walkPerm_apply {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    {a b : V} (w : (subG S).Walk a b) (c : V → Fin m) (hc : violatesSet P S c) :
    walkPerm P w (c a) = c b := by
  induction w with
  | nil => simp [walkPerm]
  | @cons x y z hxy w' ihw =>
    simp only [walkPerm, Equiv.Perm.mul_apply]
    have hmem : s(x, y) ∈ S := (subG_adj_iff hS x y).1 hxy
    have hadj : G.Adj x y := adj_of_mem_edgeFinset (hS hmem)
    rw [(violatesEdge_mk P hadj c).1 (hc _ hmem)]
    exact ihw

lemma violCount_le_pow {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    violCount P S ≤ m ^ compCount S := by
  classical
  unfold violCount compCount
  have hcard : m ^ Fintype.card (subG S).ConnectedComponent =
      Fintype.card ((subG S).ConnectedComponent → Fin m) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hcard, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun c C => c C.out) (fun _ _ => Finset.mem_univ _)
  intro c1 hc1 c2 hc2 heq
  have hc1' : violatesSet P S c1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc1)).2
  have hc2' : violatesSet P S c2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc2)).2
  funext v
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (((subG S).connectedComponentMk v).out_eq)
  exact walkPerm_eq P hS hc1' hc2' w (congrFun heq ((subG S).connectedComponentMk v))

/-- Sum of `(component size - 1)` equals `n - compCount S`. -/
lemma sum_comp_size_sub_one (S : Finset (Sym2 V)) [DecidableEq (subG S).ConnectedComponent]
    [Fintype (subG S).ConnectedComponent] :
    ∑ C : (subG S).ConnectedComponent,
      ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) =
    Fintype.card V - compCount S := by
  have hle := compCount_le S
  unfold compCount at hle ⊢
  have hsum_card : ∑ C : (subG S).ConnectedComponent,
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = Fintype.card V := by
    have h := Finset.card_eq_sum_card_fiberwise (f := (subG S).connectedComponentMk)
      (s := (univ : Finset V)) (t := (univ : Finset (subG S).ConnectedComponent))
      (fun _ _ => mem_univ _)
    simpa using h.symm
  have hpos : ∀ C : (subG S).ConnectedComponent,
      1 ≤ (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card := by
    intro C
    exact Finset.card_pos.2 ⟨C.out, Finset.mem_filter.2 ⟨Finset.mem_univ _, C.out_eq⟩⟩
  have hadd : (∑ C : (subG S).ConnectedComponent,
      ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)) +
      Fintype.card (subG S).ConnectedComponent = Fintype.card V := by
    rw [show Fintype.card (subG S).ConnectedComponent =
        ∑ _C : (subG S).ConnectedComponent, 1 by simp]
    rw [← Finset.sum_add_distrib]
    calc ∑ C : (subG S).ConnectedComponent,
            (((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) + 1)
        = ∑ C : (subG S).ConnectedComponent,
            (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card :=
          Finset.sum_congr rfl (fun C _ => Nat.sub_add_cancel (hpos C))
      _ = Fintype.card V := hsum_card
  convert Nat.eq_sub_of_add_eq hadd

/-- Number of edges in `S` inside a connected component of size `s` is at most `s * (s - 1) / 2`. -/
lemma edges_in_comp_le {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) [DecidableEq (subG S).ConnectedComponent]
    (C : (subG S).ConnectedComponent)
    (hdec : DecidablePred (fun e : Sym2 V =>
      ∃ u ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C),
      ∃ v ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C), e = s(u, v))) :
    let U := univ.filter (fun v : V => (subG S).connectedComponentMk v = C)
    (@Finset.filter _ (fun e => ∃ u ∈ U, ∃ v ∈ U, e = s(u, v)) hdec S).card ≤
      U.card * (U.card - 1) / 2 := by
  intro U
  let E_U := @Finset.filter _ (fun e => ∃ u ∈ U, ∃ v ∈ U, e = s(u, v)) hdec S
  have h2 : 2 * E_U.card ≤ (U.offDiag).card := by
    have hfib : ∀ e ∈ E_U, 2 ≤ (U.offDiag.filter (fun p => s(p.1, p.2) = e)).card := by
      intro e he
      obtain ⟨heS, u, hu, v, hv, rfl⟩ := Finset.mem_filter.1 he
      have huv : u ≠ v := (adj_of_mem_edgeFinset (hS heS)).ne
      have hsub : ({(u, v), (v, u)} : Finset (V × V)) ⊆
          U.offDiag.filter (fun p => s(p.1, p.2) = s(u, v)) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        refine Finset.mem_filter.2 ?_
        rcases hp with rfl | rfl
        · exact ⟨Finset.mem_offDiag.2 ⟨hu, hv, huv⟩, rfl⟩
        · exact ⟨Finset.mem_offDiag.2 ⟨hv, hu, huv.symm⟩, Sym2.eq_swap⟩
      have hp : ({(u, v), (v, u)} : Finset (V × V)).card = 2 :=
        Finset.card_pair (fun h => huv (congrArg Prod.fst h))
      exact hp ▸ Finset.card_le_card hsub
    have hsum : ∑ e ∈ E_U, (U.offDiag.filter (fun p => s(p.1, p.2) = e)).card ≤ U.offDiag.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (fun p hp => by
          obtain ⟨_, _, hp2⟩ := Finset.mem_biUnion.1 hp
          exact (Finset.mem_filter.1 hp2).1)
      · intro e1 _ e2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
    calc 2 * E_U.card = ∑ _e ∈ E_U, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ E_U, (U.offDiag.filter (fun p => s(p.1, p.2) = e)).card :=
          Finset.sum_le_sum hfib
      _ ≤ U.offDiag.card := hsum
  rw [Finset.offDiag_card] at h2
  have hsq : U.card * U.card - U.card = U.card * (U.card - 1) := by
    rw [Nat.mul_sub_one]
  rw [hsq] at h2
  exact Nat.le_div_iff_mul_le (by omega : 0 < 2) |>.2 (by linarith)

/-- Every edge of `S` has both endpoints in the same component of `subG S`. -/
lemma edge_in_some_comp {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) {e : Sym2 V} (he : e ∈ S) :
    ∃! C : (subG S).ConnectedComponent,
      ∃ u v : V, (subG S).connectedComponentMk u = C ∧ (subG S).connectedComponentMk v = C ∧
        e = s(u, v) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (subG S).Adj u v := (subG_adj_iff hS u v).2 he
    have heq : (subG S).connectedComponentMk u = (subG S).connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    refine ⟨(subG S).connectedComponentMk u, ⟨u, v, rfl, heq.symm, rfl⟩, ?_⟩
    rintro C ⟨x, y, hx, _, hxy⟩
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx.symm
    · exact (heq.trans hx).symm

lemma edges_le_sum_comp_pairs {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) [DecidableEq (subG S).ConnectedComponent]
    [Fintype (subG S).ConnectedComponent] :
    S.card ≤ ∑ C : (subG S).ConnectedComponent,
      let U := univ.filter (fun v : V => (subG S).connectedComponentMk v = C)
      U.card * (U.card - 1) / 2 := by
  letI : ∀ C : (subG S).ConnectedComponent, DecidablePred (fun e : Sym2 V =>
      ∃ u ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C),
      ∃ v ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C), e = s(u, v)) :=
    fun _ => Classical.decPred _
  have hpart : S = Finset.biUnion univ (fun C : (subG S).ConnectedComponent =>
      let U := univ.filter (fun v : V => (subG S).connectedComponentMk v = C)
      S.filter (fun e => ∃ u ∈ U, ∃ v ∈ U, e = s(u, v))) := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · intro he
      obtain ⟨C, ⟨u, v, hu, hv, rfl⟩, _⟩ := edge_in_some_comp hS he
      exact ⟨C, he, u, hu, v, hv, rfl⟩
    · rintro ⟨_, he, _⟩; exact he
  calc S.card
      = (Finset.biUnion univ (fun C : (subG S).ConnectedComponent =>
          let U := univ.filter (fun v : V => (subG S).connectedComponentMk v = C)
          S.filter (fun e => ∃ u ∈ U, ∃ v ∈ U, e = s(u, v)))).card := by rw [← hpart]
    _ ≤ ∑ C : (subG S).ConnectedComponent,
          (S.filter (fun e => ∃ u ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C),
            ∃ v ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C), e = s(u, v))).card :=
        Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun C _ => edges_in_comp_le hS C _)

/-- Number of edges in a connected component of size `s` is at least `s - 1`. -/
lemma comp_size_sub_one_le_edges {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) :
    Fintype.card V - compCount S ≤ S.card := by
  classical
  suffices h : ∀ (T : Finset (Sym2 V)), T ⊆ G.edgeFinset → Fintype.card V ≤ compCount T + T.card by
    have := h S hS; omega
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [card_empty, add_zero]
    unfold compCount
    have hbij : Fintype.card (subG (∅ : Finset (Sym2 V))).ConnectedComponent = Fintype.card V := by
      apply Fintype.card_of_bijective (f := fun C => C.out)
      constructor
      · intro C1 C2 h
        have h1 : (subG (∅ : Finset (Sym2 V))).connectedComponentMk C1.out =
            (subG (∅ : Finset (Sym2 V))).connectedComponentMk C2.out := congrArg _ h
        exact C1.out_eq.symm.trans (h1.trans C2.out_eq)
      · intro v
        refine ⟨(subG (∅ : Finset (Sym2 V))).connectedComponentMk v, ?_⟩
        have hr : (subG (∅ : Finset (Sym2 V))).Reachable
            ((subG (∅ : Finset (Sym2 V))).connectedComponentMk v).out v :=
          SimpleGraph.ConnectedComponent.exact (((subG (∅ : Finset (Sym2 V))).connectedComponentMk v).out_eq)
        obtain ⟨w⟩ := hr
        have hnil : ∀ {a b : V}, (subG (∅ : Finset (Sym2 V))).Walk a b → a = b := by
          intro a b w'
          cases w' with
          | nil => rfl
          | cons hadj _ => simp [subG] at hadj
        exact hnil w
    omega
  | @insert e T heT ih =>
    intro hsub
    have hTsub : T ⊆ G.edgeFinset := Finset.Subset.trans (Finset.subset_insert e T) hsub
    have hih := ih hTsub
    rw [Finset.card_insert_of_notMem heT]
    induction e using Sym2.ind with
    | _ u v =>
      let f : (subG T).ConnectedComponent → (subG (insert s(u, v) T)).ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (by
          intro a b hab
          rw [subG_adj_iff hsub]
          exact Finset.mem_insert_of_mem ((subG_adj_iff hTsub a b).1 hab)))
      have hf_inj : ∀ C1 C2 : (subG T).ConnectedComponent,
          f C1 = f C2 → C1 = C2 ∨
          (C1 = (subG T).connectedComponentMk u ∧ C2 = (subG T).connectedComponentMk v) ∨
          (C1 = (subG T).connectedComponentMk v ∧ C2 = (subG T).connectedComponentMk u) := by
        intro C1 C2 hfeq
        have hreach : (subG (insert s(u, v) T)).Reachable C1.out C2.out := by
          apply SimpleGraph.ConnectedComponent.exact
          have h1 : f C1 = (subG (insert s(u, v) T)).connectedComponentMk C1.out := by
            conv_lhs => rw [← C1.out_eq]
            rfl
          have h2 : f C2 = (subG (insert s(u, v) T)).connectedComponentMk C2.out := by
            conv_lhs => rw [← C2.out_eq]
            rfl
          rw [← h1, ← h2, hfeq]
        have hwalk : ∀ a b : V, (subG (insert s(u, v) T)).Reachable a b →
            (subG T).connectedComponentMk a = (subG T).connectedComponentMk b ∨
            ((subG T).connectedComponentMk a = (subG T).connectedComponentMk u ∧
             (subG T).connectedComponentMk b = (subG T).connectedComponentMk v) ∨
            ((subG T).connectedComponentMk a = (subG T).connectedComponentMk v ∧
             (subG T).connectedComponentMk b = (subG T).connectedComponentMk u) := by
          intro a b ⟨w⟩
          induction w with
          | nil => exact Or.inl rfl
          | @cons x y z hxy _ ihw =>
            have hstep : (subG T).connectedComponentMk x = (subG T).connectedComponentMk y ∨
                ((subG T).connectedComponentMk x = (subG T).connectedComponentMk u ∧
                 (subG T).connectedComponentMk y = (subG T).connectedComponentMk v) ∨
                ((subG T).connectedComponentMk x = (subG T).connectedComponentMk v ∧
                 (subG T).connectedComponentMk y = (subG T).connectedComponentMk u) := by
              have hm := (subG_adj_iff hsub x y).1 hxy
              rcases Finset.mem_insert.1 hm with heq | hmT
              · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inl (SimpleGraph.ConnectedComponent.sound
                  ((subG_adj_iff hTsub x y).2 hmT).reachable)
            rcases hstep with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases ihw with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl (h1.trans h3)
            · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
            · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
            · exact Or.inr (Or.inl ⟨h1, h3.symm.trans h2⟩)
            · exact Or.inr (Or.inl ⟨h1, h4⟩)
            · exact Or.inl (h1.trans h4.symm)
            · exact Or.inr (Or.inr ⟨h1, h3.symm.trans h2⟩)
            · exact Or.inl (h1.trans h4.symm)
            · exact Or.inr (Or.inr ⟨h1, h4⟩)
        have hres := hwalk C1.out C2.out hreach
        change C1 = C2 ∨ (C1 = _ ∧ C2 = _) ∨ (C1 = _ ∧ C2 = _)
        rcases hres with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (C1.out_eq.symm.trans (h.trans C2.out_eq))
        · exact Or.inr (Or.inl ⟨C1.out_eq.symm.trans h1, C2.out_eq.symm.trans h2⟩)
        · exact Or.inr (Or.inr ⟨C1.out_eq.symm.trans h1, C2.out_eq.symm.trans h2⟩)
      have hle : compCount T ≤ compCount (insert s(u, v) T) + 1 := by
        unfold compCount
        let Cu := (subG T).connectedComponentMk u
        have hcard : (univ.erase Cu).card ≤
            (univ : Finset (subG (insert s(u, v) T)).ConnectedComponent).card := by
          apply Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _)
          intro C1 hC1 C2 hC2 hfeq
          have hC1' : C1 ≠ Cu := (Finset.mem_erase.1 (Finset.mem_coe.1 hC1)).1
          have hC2' : C2 ≠ Cu := (Finset.mem_erase.1 (Finset.mem_coe.1 hC2)).1
          rcases hf_inj C1 C2 hfeq with h | ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h hC1'
          · exact absurd h hC2'
        rw [Finset.card_erase_of_mem (mem_univ Cu), Finset.card_univ, Finset.card_univ] at hcard
        have hpos : 1 ≤ Fintype.card (subG T).ConnectedComponent :=
          Fintype.card_pos_iff.2 ⟨Cu⟩
        omega
      omega

/-- Exact count of violating colorings for a forest (`n - compCount S = S.card`). -/
lemma violCount_forest {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hfor : Fintype.card V - compCount S = S.card) :
    violCount P S = m ^ compCount S := by
  classical
  suffices h : ∀ (T : Finset (Sym2 V)), T ⊆ G.edgeFinset →
      Fintype.card V = compCount T + T.card → violCount P T = m ^ compCount T by
    have hle := compCount_le S
    exact h S hS (by omega)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ hcomp
    unfold violCount
    have hall : univ.filter (violatesSet P ∅) = univ := by
      ext c; simp [violatesSet]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have : compCount (∅ : Finset (Sym2 V)) = Fintype.card V := by simp at hcomp; omega
    rw [this]
  | @insert e T heT ih =>
    intro hsub hcomp
    have hTsub : T ⊆ G.edgeFinset := Finset.Subset.trans (Finset.subset_insert e T) hsub
    have hTle : Fintype.card V - compCount T ≤ T.card := comp_size_sub_one_le_edges hTsub
    have hcle : compCount (insert e T) ≤ compCount T := by
      unfold compCount
      let f : (subG T).ConnectedComponent → (subG (insert e T)).ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (by
          intro a b hab
          rw [subG_adj_iff hsub]
          exact Finset.mem_insert_of_mem ((subG_adj_iff hTsub a b).1 hab)))
      apply Fintype.card_le_of_surjective f
      intro C
      refine ⟨(subG T).connectedComponentMk C.out, ?_⟩
      change (subG (insert e T)).connectedComponentMk C.out = C
      exact C.out_eq
    rw [Finset.card_insert_of_notMem heT] at hcomp
    have hTfor : Fintype.card V = compCount T + T.card := by
      have h1 := compCount_le T
      have hle_ins : compCount T ≤ compCount (insert e T) + 1 := by
        -- From comp_size_sub_one_le_edges applied to insert e T we don't get this,
        -- wait: Fintype.card V = compCount (insert e T) + T.card + 1 and compCount (insert e T) ≤ compCount T!
        -- Actually we know compCount T ≤ Fintype.card V and Fintype.card V - compCount T ≤ T.card
        -- AND compCount (insert e T) + (T.card + 1) = Fintype.card V!
        -- Wait: we only need compCount T ≤ compCount (insert e T) + 1 to deduce compCount T = compCount (insert e T) + 1!
        induction e using Sym2.ind with
        | _ u v =>
          let f : (subG T).ConnectedComponent → (subG (insert s(u, v) T)).ConnectedComponent :=
            SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (by
              intro a b hab; rw [subG_adj_iff hsub]
              exact Finset.mem_insert_of_mem ((subG_adj_iff hTsub a b).1 hab)))
          have hwalk : ∀ a b : V, (subG (insert s(u, v) T)).Reachable a b →
              (subG T).connectedComponentMk a = (subG T).connectedComponentMk b ∨
              ((subG T).connectedComponentMk a = (subG T).connectedComponentMk u ∧
               (subG T).connectedComponentMk b = (subG T).connectedComponentMk v) ∨
              ((subG T).connectedComponentMk a = (subG T).connectedComponentMk v ∧
               (subG T).connectedComponentMk b = (subG T).connectedComponentMk u) := by
            intro a b ⟨w⟩
            induction w with
            | nil => exact Or.inl rfl
            | @cons x y z hxy _ ihw =>
              have hstep : (subG T).connectedComponentMk x = (subG T).connectedComponentMk y ∨
                  ((subG T).connectedComponentMk x = (subG T).connectedComponentMk u ∧
                   (subG T).connectedComponentMk y = (subG T).connectedComponentMk v) ∨
                  ((subG T).connectedComponentMk x = (subG T).connectedComponentMk v ∧
                   (subG T).connectedComponentMk y = (subG T).connectedComponentMk u) := by
                have hm := (subG_adj_iff hsub x y).1 hxy
                rcases Finset.mem_insert.1 hm with heq | hmT
                · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact Or.inl (SimpleGraph.ConnectedComponent.sound
                    ((subG_adj_iff hTsub x y).2 hmT).reachable)
              rcases hstep with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases ihw with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
              · exact Or.inl (h1.trans h3)
              · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
              · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
              · exact Or.inr (Or.inl ⟨h1, h3.symm.trans h2⟩)
              · exact Or.inr (Or.inl ⟨h1, h4⟩)
              · exact Or.inl (h1.trans h4.symm)
              · exact Or.inr (Or.inr ⟨h1, h3.symm.trans h2⟩)
              · exact Or.inl (h1.trans h4.symm)
              · exact Or.inr (Or.inr ⟨h1, h4⟩)
          unfold compCount
          let Cu := (subG T).connectedComponentMk u
          have hcard : (univ.erase Cu).card ≤
              (univ : Finset (subG (insert s(u, v) T)).ConnectedComponent).card := by
            apply Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _)
            intro C1 hC1 C2 hC2 hfeq
            have hC1' : C1 ≠ Cu := (Finset.mem_erase.1 (Finset.mem_coe.1 hC1)).1
            have hC2' : C2 ≠ Cu := (Finset.mem_erase.1 (Finset.mem_coe.1 hC2)).1
            have hreach : (subG (insert s(u, v) T)).Reachable C1.out C2.out := by
              apply SimpleGraph.ConnectedComponent.exact
              have ha : f C1 = (subG (insert s(u, v) T)).connectedComponentMk C1.out := by
                conv_lhs => rw [← C1.out_eq]
                rfl
              have hb : f C2 = (subG (insert s(u, v) T)).connectedComponentMk C2.out := by
                conv_lhs => rw [← C2.out_eq]
                rfl
              rw [← ha, ← hb, hfeq]
            rcases hwalk C1.out C2.out hreach with h | ⟨h1', _⟩ | ⟨_, h2'⟩
            · exact C1.out_eq.symm.trans (h.trans C2.out_eq)
            · exact absurd (C1.out_eq.symm.trans h1') hC1'
            · exact absurd (C2.out_eq.symm.trans h2') hC2'
          rw [Finset.card_erase_of_mem (mem_univ Cu), Finset.card_univ, Finset.card_univ] at hcard
          have hpos : 1 ≤ Fintype.card (subG T).ConnectedComponent := Fintype.card_pos_iff.2 ⟨Cu⟩
          omega
      omega
    have hstep : compCount T = compCount (insert e T) + 1 := by omega
    have hih := ih hTsub hTfor
    induction e using Sym2.ind with
    | _ u v =>
      have huv_adj : G.Adj u v := adj_of_mem_edgeFinset (hsub (Finset.mem_insert_self _ _))
      have hne_comp : (subG T).connectedComponentMk u ≠ (subG T).connectedComponentMk v := by
        intro heq
        let f := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (by
            intro a b hab
            rw [subG_adj_iff hsub]
            exact Finset.mem_insert_of_mem ((subG_adj_iff hTsub a b).1 hab)))
        have hsurj : Function.Bijective f := by
          constructor
          · intro C1 C2 hfeq
            have hreach : (subG (insert s(u, v) T)).Reachable C1.out C2.out := by
              apply SimpleGraph.ConnectedComponent.exact
              have h1 : f C1 = (subG (insert s(u, v) T)).connectedComponentMk C1.out := by
                conv_lhs => rw [← C1.out_eq]
                rfl
              have h2 : f C2 = (subG (insert s(u, v) T)).connectedComponentMk C2.out := by
                conv_lhs => rw [← C2.out_eq]
                rfl
              rw [← h1, ← h2, hfeq]
            have hreachT_gen : ∀ a b : V, (subG (insert s(u, v) T)).Walk a b → (subG T).Reachable a b := by
              intro a b w
              induction w with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x y z hxy _ ihw =>
                have hm := (subG_adj_iff hsub x y).1 hxy
                rcases Finset.mem_insert.1 hm with h | h
                · have hr : (subG T).Reachable x y := by
                    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact SimpleGraph.ConnectedComponent.exact heq
                    · exact (SimpleGraph.ConnectedComponent.exact heq).symm
                  exact hr.trans ihw
                · exact ((subG_adj_iff hTsub x y).2 h).reachable.trans ihw
            obtain ⟨w⟩ := hreach
            have hreachT := hreachT_gen C1.out C2.out w
            exact C1.out_eq.symm.trans ((SimpleGraph.ConnectedComponent.sound hreachT).trans C2.out_eq)
          · intro C
            exact ⟨(subG T).connectedComponentMk C.out, C.out_eq⟩
        have hceq : compCount T = compCount (insert s(u, v) T) := Fintype.card_of_bijective hsurj
        omega
      have hcardT : (univ.filter (violatesSet P T)).card =
          Fintype.card ((subG T).ConnectedComponent → Fin m) := by
        rw [Fintype.card_fun, Fintype.card_fin]; exact hih
      let proj : {c : V → Fin m // violatesSet P T c} → ((subG T).ConnectedComponent → Fin m) :=
        fun c C => c.1 C.out
      have hproj_inj : Function.Injective proj := by
        intro c1 c2 heq
        apply Subtype.ext; funext x
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (((subG T).connectedComponentMk x).out_eq)
        exact walkPerm_eq P hTsub c1.2 c2.2 w (congrFun heq ((subG T).connectedComponentMk x))
      have hproj_bij : Function.Bijective proj := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hproj_inj, ?_⟩
        rw [Fintype.card_subtype]
        exact hcardT
      let eT := Equiv.ofBijective proj hproj_bij
      let Cu := (subG T).connectedComponentMk u
      let Cv := (subG T).connectedComponentMk v
      have hreach_v : (subG T).Reachable Cv.out v :=
        SimpleGraph.ConnectedComponent.exact Cv.out_eq
      let wv : (subG T).Walk Cv.out v := hreach_v.some
      let wu : (subG T).Walk Cu.out u := (SimpleGraph.ConnectedComponent.exact Cu.out_eq).some
      have hcard_ins : violCount P (insert s(u, v) T) =
          Fintype.card ({C : (subG T).ConnectedComponent // C ≠ Cv} → Fin m) := by
        unfold violCount
        rw [← Fintype.card_subtype]
        apply Fintype.card_congr
        refine
          { toFun := fun c C => c.1 C.1.out
            invFun := fun f =>
              let g : (subG T).ConnectedComponent → Fin m := fun C =>
                if hC : C = Cv then
                  (walkPerm P wv)⁻¹ (P.π u v (walkPerm P wu (f ⟨Cu, hne_comp⟩)))
                else f ⟨C, hC⟩
              ⟨(eT.symm g).1, by
                intro e he
                rcases Finset.mem_insert.1 he with rfl | heT'
                · rw [violatesEdge_mk P huv_adj]
                  have hcT := (eT.symm g).2
                  have hgu : (eT.symm g).1 Cu.out = g Cu := congrFun (eT.apply_symm_apply g) Cu
                  have hgv : (eT.symm g).1 Cv.out = g Cv := congrFun (eT.apply_symm_apply g) Cv
                  have hne_uv : Cu ≠ Cv := hne_comp
                  rw [← walkPerm_apply P hTsub wu _ hcT, ← walkPerm_apply P hTsub wv _ hcT, hgu, hgv]
                  simp only [g, ↓reduceDIte, hne_uv, perm_apply_inv]
                · exact (eT.symm g).2 e heT'⟩
            left_inv := fun c => by
              apply Subtype.ext
              have hcT : violatesSet P T c.1 := fun e he => c.2 e (Finset.mem_insert_of_mem he)
              have hcv : P.π u v (c.1 u) = c.1 v :=
                (violatesEdge_mk P huv_adj c.1).1 (c.2 _ (Finset.mem_insert_self _ _))
              have hge : (fun C : (subG T).ConnectedComponent =>
                  if hC : C = Cv then
                    (walkPerm P wv)⁻¹ (P.π u v (walkPerm P wu (c.1 Cu.out)))
                  else c.1 C.out) = proj ⟨c.1, hcT⟩ := by
                funext C
                by_cases hC : C = Cv
                · subst hC
                  simp only [↓reduceDIte, proj]
                  rw [walkPerm_apply P hTsub wu _ hcT, hcv, ← walkPerm_apply P hTsub wv _ hcT,
                    perm_inv_apply]
                · simp [hC, proj]
              change (eT.symm _).1 = c.1
              rw [hge]
              exact congrArg Subtype.val (eT.symm_apply_apply ⟨c.1, hcT⟩)
            right_inv := fun f => by
              funext ⟨C, hC⟩
              let g : (subG T).ConnectedComponent → Fin m := fun C =>
                if hC : C = Cv then
                  (walkPerm P wv)⁻¹ (P.π u v (walkPerm P wu (f ⟨Cu, hne_comp⟩)))
                else f ⟨C, hC⟩
              have h : (eT.symm g).1 C.out = g C := congrFun (eT.apply_symm_apply g) C
              change (eT.symm g).1 C.out = f ⟨C, hC⟩
              rw [h]
              simp only [g, dif_neg hC] }
      rw [hcard_ins, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hsub_card : Fintype.card {C : (subG T).ConnectedComponent // C ≠ Cv} =
          compCount T - 1 := by
        unfold compCount
        rw [Fintype.card_subtype]
        have heq_er : univ.filter (fun C : (subG T).ConnectedComponent => C ≠ Cv) = univ.erase Cv := by
          ext C; simp [Finset.mem_erase, Finset.mem_filter]
        rw [heq_er, Finset.card_erase_of_mem (mem_univ Cv), Finset.card_univ]
      omega

/-- Exact count of violating colorings for a 3-cycle (triangle). -/
lemma violCount_triangle {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    violCount P {s(a, b), s(b, c), s(c, a)} =
      fixCount (triHol P a b c) * m ^ (Fintype.card V - 3) := by
  classical
  let S : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, a)}
  let R : Finset V := univ \ {a, b, c}
  have hRcard : R.card = Fintype.card V - 3 := by
    rw [card_univ_sdiff]
    have h3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, hca.ne.symm]
    rw [h3]
  unfold violCount fixCount
  have hmR : m ^ (Fintype.card V - 3) = Fintype.card (R → Fin m) := by
    rw [← hRcard, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [hmR, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
  apply Fintype.card_congr
  refine
    { toFun := fun f =>
        (⟨f.1 a, by
            have h1 := (violatesEdge_mk P hab f.1).1 (f.2 _ (by simp [S]))
            have h2 := (violatesEdge_mk P hbc f.1).1 (f.2 _ (by simp [S]))
            have h3 := (violatesEdge_mk P hca f.1).1 (f.2 _ (by simp [S]))
            simp only [triHol, Equiv.Perm.mul_apply, h1, h2, h3]⟩,
         fun x => f.1 x.1)
      invFun := fun ⟨⟨i, hi⟩, g⟩ =>
        ⟨fun x =>
          if hx : x = a then i
          else if hx' : x = b then P.π a b i
          else if hx'' : x = c then P.π b c (P.π a b i)
          else g ⟨x, by simp [R, hx, hx', hx'']⟩,
         by
          intro e he
          simp only [S, mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · rw [violatesEdge_mk P hab]; simp [hab.ne.symm]
          · rw [violatesEdge_mk P hbc]; simp [hab.ne.symm, hca.ne, hbc.ne.symm]
          · rw [violatesEdge_mk P hca]
            simp only [↓reduceDIte, hca.ne, hbc.ne.symm]
            exact hi⟩
      left_inv := fun f => by
        apply Subtype.ext; funext x
        have h1 := (violatesEdge_mk P hab f.1).1 (f.2 _ (by simp [S]))
        have h2 := (violatesEdge_mk P hbc f.1).1 (f.2 _ (by simp [S]))
        by_cases ha : x = a
        · subst ha; simp
        · by_cases hb : x = b
          · subst hb; simp [ha, h1]
          · by_cases hc : x = c
            · subst hc; simp [ha, hb, h1, h2]
            · simp [ha, hb, hc]
      right_inv := fun ⟨⟨i, hi⟩, g⟩ => by
        ext
        · simp
        · rename_i x
          have hx := x.2
          simp only [R, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hx
          simp [hx.1, hx.2.1, hx.2.2] }

/-- Exact count of violating colorings for a 4-cycle `(a, b, c, d)`. -/
lemma violCount_c4 {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    violCount P {s(a, b), s(b, c), s(c, d), s(d, a)} =
      fixCount (c4Hol P a b c d) * m ^ (Fintype.card V - 4) := by
  classical
  let S : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, d), s(d, a)}
  let R : Finset V := univ \ {a, b, c, d}
  have hRcard : R.card = Fintype.card V - 4 := by
    rw [card_univ_sdiff]
    have h4 : ({a, b, c, d} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd.ne]
      · simp [hbc.ne, hbd]
      · simp [hab.ne, hac, hda.ne.symm]
    rw [h4]
  unfold violCount fixCount
  have hmR : m ^ (Fintype.card V - 4) = Fintype.card (R → Fin m) := by
    rw [← hRcard, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [hmR, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
  apply Fintype.card_congr
  refine
    { toFun := fun f =>
        (⟨f.1 a, by
            have h1 := (violatesEdge_mk P hab f.1).1 (f.2 _ (by simp [S]))
            have h2 := (violatesEdge_mk P hbc f.1).1 (f.2 _ (by simp [S]))
            have h3 := (violatesEdge_mk P hcd f.1).1 (f.2 _ (by simp [S]))
            have h4 := (violatesEdge_mk P hda f.1).1 (f.2 _ (by simp [S]))
            simp only [c4Hol, Equiv.Perm.mul_apply, h1, h2, h3, h4]⟩,
         fun x => f.1 x.1)
      invFun := fun ⟨⟨i, hi⟩, g⟩ =>
        ⟨fun x =>
          if hx : x = a then i
          else if hx1 : x = b then P.π a b i
          else if hx2 : x = c then P.π b c (P.π a b i)
          else if hx3 : x = d then P.π c d (P.π b c (P.π a b i))
          else g ⟨x, by simp [R, hx, hx1, hx2, hx3]⟩,
         by
          intro e he
          simp only [S, mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · rw [violatesEdge_mk P hab]; simp [hab.ne.symm]
          · rw [violatesEdge_mk P hbc]; simp [hab.ne.symm, hac.symm, hbc.ne.symm]
          · rw [violatesEdge_mk P hcd]; simp [hac.symm, hbc.ne.symm, hda.ne, hbd.symm, hcd.ne.symm]
          · rw [violatesEdge_mk P hda]
            simp only [↓reduceDIte, hda.ne, hbd.symm, hcd.ne.symm]
            exact hi⟩
      left_inv := fun f => by
        apply Subtype.ext; funext x
        have h1 := (violatesEdge_mk P hab f.1).1 (f.2 _ (by simp [S]))
        have h2 := (violatesEdge_mk P hbc f.1).1 (f.2 _ (by simp [S]))
        have h3 := (violatesEdge_mk P hcd f.1).1 (f.2 _ (by simp [S]))
        by_cases ha : x = a
        · subst ha; simp
        · by_cases hb : x = b
          · subst hb; simp [ha, h1]
          · by_cases hc : x = c
            · subst hc; simp [ha, hb, h1, h2]
            · by_cases hd : x = d
              · subst hd; simp [ha, hb, hc, h1, h2, h3]
              · simp [ha, hb, hc, hd]
      right_inv := fun ⟨⟨i, hi⟩, g⟩ => by
        ext
        · simp
        · rename_i x
          have hx := x.2
          simp only [R, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hx
          simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2] }

/-- Lower bound on `violCount` for a spanning subgraph whose only non-trivial components are
    a triangle plus a disjoint edge, a paw graph, a `K_4 - e`, or a `K_4`. -/
lemma violCount_tri_plus_edge {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (P : PermAssign G m)
    {a b c x y : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (hxy : G.Adj x y)
    (hx : x ∉ ({a, b, c} : Finset V)) (hy : y ∉ ({a, b, c} : Finset V))
    (hn : 5 ≤ Fintype.card V) :
    (m - totalTriDefect P) * m ^ (Fintype.card V - 4) ≤
      violCount P {s(a, b), s(b, c), s(c, a), s(x, y)} := by
  classical
  let S : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, a), s(x, y)}
  let R : Finset V := univ \ {a, b, c, x, y}
  have h5 : ({a, b, c, x, y} : Finset V).card = 5 := by
    have h3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, hca.ne.symm]
    have hxy_ne : x ≠ y := hxy.ne
    have h_eq : ({a, b, c, x, y} : Finset V) = insert x (insert y {a, b, c}) := by
      ext z; simp [or_comm, or_left_comm, or_assoc]
    rw [h_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy, h3]
    simp [hxy_ne, hx]
  have hRcard : R.card = Fintype.card V - 5 := by
    rw [card_univ_sdiff, h5]
  have hpow : m ^ (Fintype.card V - 4) = m * m ^ (Fintype.card V - 5) := by
    rw [← pow_succ']; congr 1; omega
  have hfix : m - totalTriDefect P ≤ fixCount (triHol P a b c) := by
    have h1 := fixCount_add_defect (triHol P a b c)
    have h2 := triDefect_le_total P hab hbc hca
    omega
  rw [hpow, ← mul_assoc]
  calc (m - totalTriDefect P) * m * m ^ (Fintype.card V - 5)
      ≤ fixCount (triHol P a b c) * m * m ^ (Fintype.card V - 5) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfix)
    _ ≤ violCount P S := by
        unfold violCount fixCount
        have hmR : m * m ^ (Fintype.card V - 5) = Fintype.card (Fin m × (R → Fin m)) := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hRcard, Fintype.card_fin]
        rw [mul_assoc, hmR, ← Fintype.card_subtype, ← Fintype.card_prod, ← Fintype.card_subtype]
        apply Fintype.card_le_of_injective (fun ⟨⟨i, hi⟩, ⟨j, g⟩⟩ =>
          ⟨fun z =>
            if hz : z = a then i
            else if hz1 : z = b then P.π a b i
            else if hz2 : z = c then P.π b c (P.π a b i)
            else if hz3 : z = x then j
            else if hz4 : z = y then P.π x y j
            else g ⟨z, by simp [R, hz, hz1, hz2, hz3, hz4]⟩,
           by
            intro e he
            simp only [S, mem_insert, mem_singleton] at he
            simp only [mem_insert, mem_singleton, not_or] at hx hy
            rcases he with rfl | rfl | rfl | rfl
            · rw [violatesEdge_mk P hab]; simp [hab.ne.symm]
            · rw [violatesEdge_mk P hbc]; simp [hab.ne.symm, hca.ne, hbc.ne.symm]
            · rw [violatesEdge_mk P hca]; simp only [↓reduceDIte, hca.ne, hbc.ne.symm]; exact hi
            · rw [violatesEdge_mk P hxy]
              simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2, hxy.ne.symm]⟩)
        intro ⟨⟨i1, _⟩, ⟨j1, g1⟩⟩ ⟨⟨i2, _⟩, ⟨j2, g2⟩⟩ heq
        have hf := congrArg Subtype.val heq
        simp only [mem_insert, mem_singleton, not_or] at hx hy
        have hi : i1 = i2 := by simpa using congrFun hf a
        have hj : j1 = j2 := by simpa [hx.1, hx.2.1, hx.2.2] using congrFun hf x
        have hg : g1 = g2 := by
          funext ⟨z, hz⟩
          simp only [R, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hz
          simpa [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2] using congrFun hf z
        subst hi hj hg; rfl

/-- Lower bound for any 4-vertex subgraph containing a spanning star at `a` and triangles at `a`
    (covers paw graph, `K_4 - e`, and `K_4` all in one single lemma!). -/
lemma violCount_four_star_triangles {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PermAssign G m) {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsub : ∀ e ∈ S, ∃ u ∈ ({a, b, c, d} : Finset V), ∃ v ∈ ({a, b, c, d} : Finset V), e = s(u, v))
    (htree : (s(a, b) ∈ S ∧ s(a, c) ∈ S ∧ s(a, d) ∈ S) ∨
             (s(a, b) ∈ S ∧ s(a, c) ∈ S ∧ s(c, d) ∈ S ∧ s(a, d) ∉ S ∧ s(b, d) ∉ S)) :
    (m - 3 * totalTriDefect P) * m ^ (Fintype.card V - 4) ≤ violCount P S := by
  classical
  let R : Finset V := univ \ {a, b, c, d}
  have h4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  have hRcard : R.card = Fintype.card V - 4 := by
    rw [card_univ_sdiff, h4]
  rcases htree with ⟨hsab, hsac, hsad⟩ | ⟨hsab, hsac, hscd, hnad, hnbd⟩
  · -- Star at a: all three edges ab, ac, ad are in S!
    -- Any remaining edge of S is among {bc, bd, cd}, forming a triangle with a!
    have gab : G.Adj a b := adj_of_mem_edgeFinset (hS hsab)
    have gac : G.Adj a c := adj_of_mem_edgeFinset (hS hsac)
    have gad : G.Adj a d := adj_of_mem_edgeFinset (hS hsad)
    let Good : Finset (Fin m) := univ.filter (fun i =>
      (s(b, c) ∈ S → P.π b c (P.π a b i) = P.π a c i) ∧
      (s(b, d) ∈ S → P.π b d (P.π a b i) = P.π a d i) ∧
      (s(c, d) ∈ S → P.π c d (P.π a c i) = P.π a d i))
    have hGood : m - 3 * totalTriDefect P ≤ Good.card := by
      let B1 := univ.filter (fun i : Fin m => s(b, c) ∈ S ∧ P.π b c (P.π a b i) ≠ P.π a c i)
      let B2 := univ.filter (fun i : Fin m => s(b, d) ∈ S ∧ P.π b d (P.π a b i) ≠ P.π a d i)
      let B3 := univ.filter (fun i : Fin m => s(c, d) ∈ S ∧ P.π c d (P.π a c i) ≠ P.π a d i)
      have hB1 : B1.card ≤ totalTriDefect P := by
        by_cases hbcS : s(b, c) ∈ S
        · have gbc : G.Adj b c := adj_of_mem_edgeFinset (hS hbcS)
          have hsub1 : B1 ⊆ univ.filter (fun i => triHol P a b c i ≠ i) := by
            intro i hi
            simp only [B1, mem_filter, mem_univ, true_and] at hi ⊢
            intro heq; apply hi.2
            have := congrArg (P.π a c) heq
            simp only [triHol, Equiv.Perm.mul_apply, P.symm _ _ gac, perm_apply_inv] at this
            exact this
          exact (Finset.card_le_card hsub1).trans (triDefect_le_total P gab gbc gac.symm)
        · simp [B1, hbcS]
      have hB2 : B2.card ≤ totalTriDefect P := by
        by_cases hbdS : s(b, d) ∈ S
        · have gbd : G.Adj b d := adj_of_mem_edgeFinset (hS hbdS)
          have hsub2 : B2 ⊆ univ.filter (fun i => triHol P a b d i ≠ i) := by
            intro i hi
            simp only [B2, mem_filter, mem_univ, true_and] at hi ⊢
            intro heq; apply hi.2
            have := congrArg (P.π a d) heq
            simp only [triHol, Equiv.Perm.mul_apply, P.symm _ _ gad, perm_apply_inv] at this
            exact this
          exact (Finset.card_le_card hsub2).trans (triDefect_le_total P gab gbd gad.symm)
        · simp [B2, hbdS]
      have hB3 : B3.card ≤ totalTriDefect P := by
        by_cases hcdS : s(c, d) ∈ S
        · have gcd : G.Adj c d := adj_of_mem_edgeFinset (hS hcdS)
          have hsub3 : B3 ⊆ univ.filter (fun i => triHol P a c d i ≠ i) := by
            intro i hi
            simp only [B3, mem_filter, mem_univ, true_and] at hi ⊢
            intro heq; apply hi.2
            have := congrArg (P.π a d) heq
            simp only [triHol, Equiv.Perm.mul_apply, P.symm _ _ gad, perm_apply_inv] at this
            exact this
          exact (Finset.card_le_card hsub3).trans (triDefect_le_total P gac gcd gad.symm)
        · simp [B3, hcdS]
      have hcov : (univ : Finset (Fin m)) ⊆ Good ∪ (B1 ∪ (B2 ∪ B3)) := by
        intro i _
        simp only [mem_union, Good, B1, B2, B3, mem_filter, mem_univ, true_and]
        tauto
      have hcu : m ≤ Good.card + (B1.card + B2.card + B3.card) := by
        calc m = (univ : Finset (Fin m)).card := by simp
          _ ≤ (Good ∪ (B1 ∪ (B2 ∪ B3))).card := Finset.card_le_card hcov
          _ ≤ Good.card + (B1 ∪ (B2 ∪ B3)).card := Finset.card_union_le _ _
          _ ≤ Good.card + (B1.card + (B2 ∪ B3).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ Good.card + (B1.card + (B2.card + B3.card)) :=
              Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
          _ = Good.card + (B1.card + B2.card + B3.card) := by omega
      omega
    calc (m - 3 * totalTriDefect P) * m ^ (Fintype.card V - 4)
        ≤ Good.card * m ^ (Fintype.card V - 4) := Nat.mul_le_mul_right _ hGood
      _ ≤ violCount P S := by
          unfold violCount
          have hmR : m ^ (Fintype.card V - 4) = Fintype.card (R → Fin m) := by
            rw [← hRcard, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
          rw [hmR, ← Fintype.card_coe Good, ← Fintype.card_prod, ← Fintype.card_subtype]
          apply Fintype.card_le_of_injective (fun ⟨⟨i, hi⟩, g⟩ =>
            ⟨fun z =>
              if hz : z = a then i
              else if hz1 : z = b then P.π a b i
              else if hz2 : z = c then P.π a c i
              else if hz3 : z = d then P.π a d i
              else g ⟨z, by simp [R, hz, hz1, hz2, hz3]⟩,
             by
              intro e he
              obtain ⟨u, hu, v, hv, rfl⟩ := hsub e he
              have guv : G.Adj u v := adj_of_mem_edgeFinset (hS he)
              rw [violatesEdge_mk P guv]
              simp only [Good, mem_filter, mem_univ, true_and] at hi
              simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
              · exact absurd rfl guv.ne
              · simp [hab.symm]
              · simp [hac.symm, hbc.symm]
              · simp [had.symm, hbd.symm, hcd.symm]
              · simp [hab.symm, P.symm _ _ gab, perm_inv_apply]
              · exact absurd rfl guv.ne
              · simp [hab.symm, hac.symm, hbc.symm]; exact hi.1 he
              · simp [hab.symm, had.symm, hbd.symm, hcd.symm]; exact hi.2.1 he
              · simp [hac.symm, hbc.symm, P.symm _ _ gac, perm_inv_apply]
              · simp [hab.symm, hac.symm, hbc.symm]
                have hsw : s(v, u) ∈ S := by rw [Sym2.eq_swap]; exact he
                rw [P.symm _ _ guv.symm, ← hi.1 hsw, perm_inv_apply]
              · exact absurd rfl guv.ne
              · simp [hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm]; exact hi.2.2 he
              · simp [had.symm, hbd.symm, hcd.symm, P.symm _ _ gad, perm_inv_apply]
              · simp [hab.symm, had.symm, hbd.symm, hcd.symm]
                have hsw : s(v, u) ∈ S := by rw [Sym2.eq_swap]; exact he
                rw [P.symm _ _ guv.symm, ← hi.2.1 hsw, perm_inv_apply]
              · simp [hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm]
                have hsw : s(v, u) ∈ S := by rw [Sym2.eq_swap]; exact he
                rw [P.symm _ _ guv.symm, ← hi.2.2 hsw, perm_inv_apply]
              · exact absurd rfl guv.ne⟩)
          intro ⟨⟨i1, _⟩, g1⟩ ⟨⟨i2, _⟩, g2⟩ heq
          have hf := congrArg Subtype.val heq
          have hi : i1 = i2 := by simpa using congrFun hf a
          have hg : g1 = g2 := by
            funext ⟨z, hz⟩
            simp only [R, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hz
            simpa [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2] using congrFun hf z
          subst hi hg; rfl
  · -- Paw graph (or path): edges ab, ac, cd are in S, ad and bd are NOT in S (possibly bc is in S)!
    have gab : G.Adj a b := adj_of_mem_edgeFinset (hS hsab)
    have gac : G.Adj a c := adj_of_mem_edgeFinset (hS hsac)
    have gcd : G.Adj c d := adj_of_mem_edgeFinset (hS hscd)
    let Good : Finset (Fin m) := univ.filter (fun i =>
      s(b, c) ∈ S → P.π b c (P.π a b i) = P.π a c i)
    have hGood : m - 3 * totalTriDefect P ≤ Good.card := by
      let B1 := univ.filter (fun i : Fin m => s(b, c) ∈ S ∧ P.π b c (P.π a b i) ≠ P.π a c i)
      have hB1 : B1.card ≤ totalTriDefect P := by
        by_cases hbcS : s(b, c) ∈ S
        · have gbc : G.Adj b c := adj_of_mem_edgeFinset (hS hbcS)
          have hsub1 : B1 ⊆ univ.filter (fun i => triHol P a b c i ≠ i) := by
            intro i hi
            simp only [B1, mem_filter, mem_univ, true_and] at hi ⊢
            intro heq; apply hi.2
            have := congrArg (P.π a c) heq
            simp only [triHol, Equiv.Perm.mul_apply, P.symm _ _ gac, perm_apply_inv] at this
            exact this
          exact (Finset.card_le_card hsub1).trans (triDefect_le_total P gab gbc gac.symm)
        · simp [B1, hbcS]
      have hcov : (univ : Finset (Fin m)) ⊆ Good ∪ B1 := by
        intro i _; simp only [mem_union, Good, B1, mem_filter, mem_univ, true_and]; tauto
      have hcu : m ≤ Good.card + B1.card := by
        calc m = (univ : Finset (Fin m)).card := by simp
          _ ≤ (Good ∪ B1).card := Finset.card_le_card hcov
          _ ≤ Good.card + B1.card := Finset.card_union_le _ _
      omega
    calc (m - 3 * totalTriDefect P) * m ^ (Fintype.card V - 4)
        ≤ Good.card * m ^ (Fintype.card V - 4) := Nat.mul_le_mul_right _ hGood
      _ ≤ violCount P S := by
          unfold violCount
          have hmR : m ^ (Fintype.card V - 4) = Fintype.card (R → Fin m) := by
            rw [← hRcard, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
          rw [hmR, ← Fintype.card_coe Good, ← Fintype.card_prod, ← Fintype.card_subtype]
          apply Fintype.card_le_of_injective (fun ⟨⟨i, hi⟩, g⟩ =>
            ⟨fun z =>
              if hz : z = a then i
              else if hz1 : z = b then P.π a b i
              else if hz2 : z = c then P.π a c i
              else if hz3 : z = d then P.π c d (P.π a c i)
              else g ⟨z, by simp [R, hz, hz1, hz2, hz3]⟩,
             by
              intro e he
              obtain ⟨u, hu, v, hv, rfl⟩ := hsub e he
              have guv : G.Adj u v := adj_of_mem_edgeFinset (hS he)
              rw [violatesEdge_mk P guv]
              simp only [Good, mem_filter, mem_univ, true_and] at hi
              simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
              · exact absurd rfl guv.ne
              · simp [hab.symm]
              · simp [hac.symm, hbc.symm]
              · exact absurd he hnad
              · simp [hab.symm, P.symm _ _ gab, perm_inv_apply]
              · exact absurd rfl guv.ne
              · simp [hab.symm, hac.symm, hbc.symm]; exact hi he
              · exact absurd he hnbd
              · simp [hac.symm, hbc.symm, P.symm _ _ gac, perm_inv_apply]
              · simp [hab.symm, hac.symm, hbc.symm]
                have hsw : s(v, u) ∈ S := by rw [Sym2.eq_swap]; exact he
                rw [P.symm _ _ guv.symm, ← hi hsw, perm_inv_apply]
              · exact absurd rfl guv.ne
              · simp [hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm]
              · exact absurd (by rw [Sym2.eq_swap]; exact he) hnad
              · exact absurd (by rw [Sym2.eq_swap]; exact he) hnbd
              · simp [hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm, P.symm _ _ gcd, perm_inv_apply]
              · exact absurd rfl guv.ne⟩)
          intro ⟨⟨i1, _⟩, g1⟩ ⟨⟨i2, _⟩, g2⟩ heq
          have hf := congrArg Subtype.val heq
          have hi : i1 = i2 := by simpa using congrFun hf a
          have hg : g1 = g2 := by
            funext ⟨z, hz⟩
            simp only [R, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hz
            simpa [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2] using congrFun hf z
          subst hi hg; rfl

/-- Classification of a connected 4-vertex edge set `S` with `|S| ≥ 4`. -/
lemma classify_four_vert_edges {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    {U : Finset V} (hUcard : U.card = 4)
    (hsub : ∀ e ∈ S, ∃ u ∈ U, ∃ v ∈ U, e = s(u, v))
    (hconn : ∀ u ∈ U, ∀ v ∈ U, (subG S).Reachable u v)
    (hScard : 4 ≤ S.card) :
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      U = {a, b, c, d} ∧
      ((s(a, b) ∈ S ∧ s(a, c) ∈ S ∧ s(a, d) ∈ S) ∨
       (s(a, b) ∈ S ∧ s(a, c) ∈ S ∧ s(c, d) ∈ S ∧ s(a, d) ∉ S ∧ s(b, d) ∉ S))) ∨
    (∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      a ≠ c ∧ b ≠ d ∧ S = {s(a, b), s(b, c), s(c, d), s(d, a)}) := by
  classical
  obtain ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, hUeq⟩ :=
    Finset.card_eq_four.1 hUcard
  -- Every edge of S is one of the 6 pairs among v0, v1, v2, v3.
  -- Check by cases on whether some vertex has degree 3 in S, or degree 1 in S, or all degree 2!
  let deg (x : V) : ℕ := (U.filter (fun y => s(x, y) ∈ S)).card
  have hdeg_pos : ∀ x ∈ U, 1 ≤ deg x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ U, y ≠ x := by
      by_cases h : x = v0
      · exact ⟨v1, by rw [hUeq]; simp, h01.symm.trans_eq h.symm⟩
      · exact ⟨v0, by rw [hUeq]; simp, fun heq => h heq.symm⟩
    obtain ⟨w⟩ := hconn x hx y hy
    cases w with
    | nil => exact absurd rfl hxy
    | @cons _ z _ hxz _ =>
      have hzS : s(x, z) ∈ S := (subG_adj_iff hS x z).1 hxz
      obtain ⟨p, hp, q, hq, hpq⟩ := hsub _ hzS
      have hzU : z ∈ U := by
        rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq
        · exact hp
      exact Finset.card_pos.2 ⟨z, mem_filter.2 ⟨hzU, hzS⟩⟩
  -- Helper: if some vertex has degree 3, we get the star case!
  by_cases h3 : ∃ a ∈ U, deg a = 3
  · left
    obtain ⟨a, ha, hda⟩ := h3
    have herase : (U.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hUcard]
    obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.1 herase
    have hab : a ≠ b := fun h => (Finset.notMem_erase a U) (by rw [heq]; simp [h])
    have hac : a ≠ c := fun h => (Finset.notMem_erase a U) (by rw [heq]; simp [h])
    have had : a ≠ d := fun h => (Finset.notMem_erase a U) (by rw [heq]; simp [h])
    have hUeq' : U = {a, b, c, d} := by rw [← Finset.insert_erase ha, heq]
    have hsub_deg : U.filter (fun y => s(a, y) ∈ S) ⊆ U.erase a := by
      intro y hy
      simp only [mem_filter] at hy
      refine mem_erase.2 ⟨?_, hy.1⟩
      intro hya; subst hya
      exact (adj_of_mem_edgeFinset (hS hy.2)).ne rfl
    have heq_deg : U.filter (fun y => s(a, y) ∈ S) = U.erase a :=
      Finset.eq_of_subset_of_card_le hsub_deg (by rw [herase]; exact le_of_eq hda.symm)
    have hmem : ∀ y ∈ ({b, c, d} : Finset V), s(a, y) ∈ S := by
      intro y hy
      have : y ∈ U.filter (fun y => s(a, y) ∈ S) := by rw [heq_deg, heq]; exact hy
      exact (mem_filter.1 this).2
    exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hUeq',
      Or.inl ⟨hmem b (by simp), hmem c (by simp), hmem d (by simp)⟩⟩
  · -- No vertex has degree 3, so every vertex in U has degree 1 or 2!
    have hdeg_le2 : ∀ x ∈ U, deg x ≤ 2 := by
      intro x hx
      have hsub_deg : U.filter (fun y => s(x, y) ∈ S) ⊆ U.erase x := by
        intro y hy
        simp only [mem_filter] at hy
        refine mem_erase.2 ⟨?_, hy.1⟩
        intro hyx; subst hyx
        exact (adj_of_mem_edgeFinset (hS hy.2)).ne rfl
      have hle3 : deg x ≤ 3 := by
        have := Finset.card_le_card hsub_deg
        rw [Finset.card_erase_of_mem hx, hUcard] at this; exact this
      have hne3 : deg x ≠ 3 := fun h => h3 ⟨x, hx, h⟩
      omega
    by_cases h1 : ∃ d ∈ U, deg d = 1
    · -- Vertex d has degree 1 (unique neighbor c), so S \ {cd} has ≥ 3 edges on the remaining 3
      -- vertices {a, b, c} — which MUST be all 3 edges (a triangle!), so we get the paw case!
      left
      obtain ⟨d, hd, hdd⟩ := h1
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hdd
      have hcmem : c ∈ U.filter (fun y => s(d, y) ∈ S) := by rw [hc]; simp
      simp only [mem_filter] at hcmem
      have hcd_S : s(c, d) ∈ S := by rw [Sym2.eq_swap]; exact hcmem.2
      have hcd : c ≠ d := (adj_of_mem_edgeFinset (hS hcd_S)).ne
      have her2 : ((U.erase d).erase c).card = 2 := by
        rw [Finset.card_erase_of_mem (mem_erase.2 ⟨hcd, hcmem.1⟩),
          Finset.card_erase_of_mem hd, hUcard]
      obtain ⟨a, b, hab, heq2⟩ := Finset.card_eq_two.1 her2
      have had : a ≠ d := fun h => (Finset.notMem_erase d U) (by
        have : a ∈ (U.erase d).erase c := by rw [heq2]; simp
        exact Finset.mem_of_mem_erase this |> fun h' => h ▸ h')
      have hbd : b ≠ d := fun h => (Finset.notMem_erase d U) (by
        have : b ∈ (U.erase d).erase c := by rw [heq2]; simp
        exact Finset.mem_of_mem_erase this |> fun h' => h ▸ h')
      have hac : a ≠ c := fun h => (Finset.notMem_erase c (U.erase d)) (by rw [heq2]; simp [h])
      have hbc : b ≠ c := fun h => (Finset.notMem_erase c (U.erase d)) (by rw [heq2]; simp [h])
      have hUeq' : U = {a, b, c, d} := by
        have h1' : U.erase d = insert c {a, b} := by
          rw [← heq2, Finset.insert_erase (mem_erase.2 ⟨hcd, hcmem.1⟩)]
        rw [← Finset.insert_erase hd, h1']
        ext z; simp [or_comm, or_left_comm, or_assoc]
      have hnad : s(a, d) ∉ S := by
        intro h
        have haU : a ∈ U := by rw [hUeq']; simp
        have : a ∈ U.filter (fun y => s(d, y) ∈ S) :=
          mem_filter.2 ⟨haU, by rw [Sym2.eq_swap]; exact h⟩
        rw [hc, mem_singleton] at this
        exact hac this
      have hnbd : s(b, d) ∉ S := by
        intro h
        have hbU : b ∈ U := by rw [hUeq']; simp
        have : b ∈ U.filter (fun y => s(d, y) ∈ S) :=
          mem_filter.2 ⟨hbU, by rw [Sym2.eq_swap]; exact h⟩
        rw [hc, mem_singleton] at this
        exact hbc this
      -- Now S ⊆ {s(a,b), s(a,c), s(b,c), s(c,d)}, and S.card ≥ 4, so all 4 MUST be in S!
      have hSsub : S ⊆ {s(a, b), s(a, c), s(b, c), s(c, d)} := by
        intro e he
        obtain ⟨x, hx, y, hy, rfl⟩ := hsub e he
        have hxy : x ≠ y := (adj_of_mem_edgeFinset (hS he)).ne
        rw [hUeq'] at hx hy
        simp only [mem_insert, mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact absurd rfl hxy
        · left; rfl
        · right; left; rfl
        · exact absurd he hnad
        · left; exact Sym2.eq_swap
        · exact absurd rfl hxy
        · right; right; left; rfl
        · exact absurd he hnbd
        · right; left; exact Sym2.eq_swap
        · right; right; left; exact Sym2.eq_swap
        · exact absurd rfl hxy
        · right; right; right; rfl
        · exact absurd (by rw [Sym2.eq_swap]; exact he) hnad
        · exact absurd (by rw [Sym2.eq_swap]; exact he) hnbd
        · right; right; right; exact Sym2.eq_swap
        · exact absurd rfl hxy
      have hSeq : S = {s(a, b), s(a, c), s(b, c), s(c, d)} :=
        Finset.eq_of_subset_of_card_le hSsub (by
          have : ({s(a, b), s(a, c), s(b, c), s(c, d)} : Finset (Sym2 V)).card ≤ 4 := by
            exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (by simp)))))
          omega)
      exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hUeq',
        Or.inr ⟨by rw [hSeq]; simp, by rw [hSeq]; simp, hcd_S, hnad, hnbd⟩⟩
    · -- Every vertex in U has degree EXACTLY 2: this is a 4-cycle!
      right
      have hdeg2 : ∀ x ∈ U, deg x = 2 := by
        intro x hx
        have hp := hdeg_pos x hx
        have hl := hdeg_le2 x hx
        have hn1 : deg x ≠ 1 := fun h => h1 ⟨x, hx, h⟩
        omega
      -- Pick v0 ∈ U; it has 2 neighbors b, d ∈ U, and the 4th vertex is c!
      have hv0 : v0 ∈ U := by rw [hUeq]; simp
      obtain ⟨b, d, hbd, hv0N⟩ := Finset.card_eq_two.1 (hdeg2 v0 hv0)
      have hb_mem : b ∈ U.filter (fun y => s(v0, y) ∈ S) := by rw [hv0N]; simp
      have hd_mem : d ∈ U.filter (fun y => s(v0, y) ∈ S) := by rw [hv0N]; simp
      simp only [mem_filter] at hb_mem hd_mem
      have hab : G.Adj v0 b := adj_of_mem_edgeFinset (hS hb_mem.2)
      have hda : G.Adj d v0 := (adj_of_mem_edgeFinset (hS hd_mem.2)).symm
      have her3 : (((U.erase v0).erase b).erase d).card = 1 := by
        rw [Finset.card_erase_of_mem (mem_erase.2 ⟨hbd.symm, mem_erase.2 ⟨hda.ne, hd_mem.1⟩⟩),
          Finset.card_erase_of_mem (mem_erase.2 ⟨hab.ne.symm, hb_mem.1⟩),
          Finset.card_erase_of_mem hv0, hUcard]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.1 her3
      have hcU : c ∈ U := by
        have : c ∈ ((U.erase v0).erase b).erase d := by rw [hc_eq]; simp
        exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase this))
      have hcv0 : c ≠ v0 := by
        have : c ∈ ((U.erase v0).erase b).erase d := by rw [hc_eq]; simp
        exact (mem_erase.1 (mem_of_mem_erase (mem_of_mem_erase this))).1
      have hcb : c ≠ b := by
        have : c ∈ ((U.erase v0).erase b).erase d := by rw [hc_eq]; simp
        exact (mem_erase.1 (mem_of_mem_erase this)).1
      have hcd : c ≠ d := by
        have : c ∈ ((U.erase v0).erase b).erase d := by rw [hc_eq]; simp
        exact (mem_erase.1 this).1
      have hUeq' : U = {v0, b, c, d} := by
        have h1' : (U.erase v0).erase b = insert d {c} := by
          rw [← hc_eq, Finset.insert_erase (mem_erase.2 ⟨hbd.symm, mem_erase.2 ⟨hda.ne, hd_mem.1⟩⟩)]
        have h2' : U.erase v0 = insert b (insert d {c}) := by
          rw [← h1', Finset.insert_erase (mem_erase.2 ⟨hab.ne.symm, hb_mem.1⟩)]
        rw [← Finset.insert_erase hv0, h2']
        ext z; simp [or_comm, or_left_comm, or_assoc]
      -- c has degree 2 in U, and s(v0, c) ∉ S (since v0's neighbors are {b, d}), so c's neighbors MUST be {b, d}!
      have hnv0c : s(v0, c) ∉ S := by
        intro h
        have : c ∈ U.filter (fun y => s(v0, y) ∈ S) := mem_filter.2 ⟨hcU, h⟩
        rw [hv0N] at this; simp [hcb, hcd] at this
      have hcN_sub : U.filter (fun y => s(c, y) ∈ S) ⊆ {b, d} := by
        intro y hy
        simp only [mem_filter] at hy
        rw [hUeq'] at hy
        rcases (by simpa using hy.1 : y = v0 ∨ y = b ∨ y = c ∨ y = d) with rfl | rfl | rfl | rfl
        · exact absurd (by rw [Sym2.eq_swap]; exact hy.2) hnv0c
        · simp
        · exact absurd rfl (adj_of_mem_edgeFinset (hS hy.2)).ne
        · simp
      have hcN_eq : U.filter (fun y => s(c, y) ∈ S) = {b, d} :=
        Finset.eq_of_subset_of_card_le hcN_sub (by
          have hdc : (U.filter (fun y => s(c, y) ∈ S)).card = 2 := hdeg2 c hcU
          rw [hdc, Finset.card_pair hbd])
      have hbcS : s(b, c) ∈ S := by
        have : b ∈ U.filter (fun y => s(c, y) ∈ S) := by rw [hcN_eq]; simp
        rw [Sym2.eq_swap]; exact (mem_filter.1 this).2
      have hcdS : s(c, d) ∈ S := by
        have : d ∈ U.filter (fun y => s(c, y) ∈ S) := by rw [hcN_eq]; simp
        exact (mem_filter.1 this).2
      have hbc : G.Adj b c := adj_of_mem_edgeFinset (hS hbcS)
      have hcd_adj : G.Adj c d := adj_of_mem_edgeFinset (hS hcdS)
      -- Also s(b, d) ∉ S because deg b = 2 and b is already adj to v0 and c!
      have hnbd : s(b, d) ∉ S := by
        intro h
        have hsub_b : ({v0, c, d} : Finset V) ⊆ U.filter (fun y => s(b, y) ∈ S) := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          simp only [mem_filter]
          rcases hy with rfl | rfl | rfl
          · exact ⟨hv0, by rw [Sym2.eq_swap]; exact hb_mem.2⟩
          · exact ⟨hcU, hbcS⟩
          · exact ⟨hd_mem.1, h⟩
        have h3b : ({v0, c, d} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcd]
          simp [hcv0.symm, hda.ne.symm]
        have hle := Finset.card_le_card hsub_b
        have hdb : (U.filter (fun y => s(b, y) ∈ S)).card = 2 := hdeg2 b hb_mem.1
        omega
      have hSeq : S = {s(v0, b), s(b, c), s(c, d), s(d, v0)} := by
        ext e
        constructor
        · intro he
          obtain ⟨x, hx, y, hy, rfl⟩ := hsub e he
          have hxy : x ≠ y := (adj_of_mem_edgeFinset (hS he)).ne
          rw [hUeq'] at hx hy
          simp only [mem_insert, mem_singleton] at hx hy ⊢
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · left; rfl
          · exact absurd he hnv0c
          · right; right; right; exact Sym2.eq_swap
          · left; exact Sym2.eq_swap
          · exact absurd rfl hxy
          · right; left; rfl
          · exact absurd he hnbd
          · exact absurd (by rw [Sym2.eq_swap]; exact he) hnv0c
          · right; left; exact Sym2.eq_swap
          · exact absurd rfl hxy
          · right; right; left; rfl
          · right; right; right; rfl
          · exact absurd (by rw [Sym2.eq_swap]; exact he) hnbd
          · right; right; left; exact Sym2.eq_swap
          · exact absurd rfl hxy
        · intro he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact hb_mem.2
          · exact hbcS
          · exact hcdS
          · rw [Sym2.eq_swap]; exact hd_mem.2
      exact ⟨v0, b, c, d, hab, hbc, hcd_adj, hda, hcv0.symm, hbd, hSeq⟩

private lemma rest_case_comp4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (P1 P2 : PermAssign G m)
    (Special : Finset (Finset (Sym2 V)))
    (hOtherC4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → {s(a, b), s(b, c), s(c, d), s(d, a)} ∉ Special →
      defect (c4Hol P1 a b c d) ≤ 4 * totalTriDefect P1)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hNotSpec : S ∉ Special)
    (hSc_gt : Fintype.card V - compCount S < S.card)
    (h3eq : Fintype.card V - compCount S = 3)
    (hcomp_eq : compCount S = Fintype.card V - 3)
    (hpow3z : (m : ℤ) ^ (Fintype.card V - 3) = (m : ℤ) * (m : ℤ) ^ (Fintype.card V - 4))
    [DecidableEq (subG S).ConnectedComponent] [Fintype (subG S).ConnectedComponent]
    (hsum_sz : ∑ C : (subG S).ConnectedComponent,
      ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) =
      Fintype.card V - compCount S)
    (hcomp_pos : ∀ C : (subG S).ConnectedComponent,
      1 ≤ (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card)
    (hex4 : ∃ C : (subG S).ConnectedComponent,
      4 ≤ (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card) :
    let n := Fintype.card V;
    -((4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4)) ≤
      (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) := by
  intro n
  have hpow_ge0 : (0 : ℤ) ≤ (m : ℤ) ^ (n - 4) := by positivity
  obtain ⟨C0, hC0⟩ := hex4
  let U0 := univ.filter (fun v : V => (subG S).connectedComponentMk v = C0)
  have hU0_eq4 : U0.card = 4 := by
    have := Finset.single_le_sum (f := fun C : (subG S).ConnectedComponent =>
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ C0)
    rw [hsum_sz] at this
    dsimp only [U0]
    omega
  have hOther1 : ∀ C ≠ C0,
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 1 := by
    intro C hne
    have hpair := Finset.add_le_sum (f := fun C : (subG S).ConnectedComponent =>
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ C0) (mem_univ C) hne.symm
    rw [hsum_sz] at hpair
    have hpos := hcomp_pos C
    omega
  have hsubU0 : ∀ e ∈ S, ∃ u ∈ U0, ∃ v ∈ U0, e = s(u, v) := by
    intro e he
    obtain ⟨C, ⟨u, v, hu, hv, rfl⟩, _⟩ := edge_in_some_comp hS he
    have huv : u ≠ v := (adj_of_mem_edgeFinset (hS he)).ne
    have hCC0 : C = C0 := by
      by_contra hne
      have h1 := hOther1 C hne
      have hpair : ({u, v} : Finset V) ⊆ univ.filter (fun w => (subG S).connectedComponentMk w = C) := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      have := Finset.card_le_card hpair
      rw [Finset.card_pair huv] at this; omega
    subst hCC0
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hconnU0 : ∀ u ∈ U0, ∀ v ∈ U0, (subG S).Reachable u v := by
    intro u hu v hv
    simp only [U0, mem_filter, mem_univ, true_and] at hu hv
    exact SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  rcases classify_four_vert_edges hS hU0_eq4 hsubU0 hconnU0 (by omega) with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hUeq, htree⟩ |
    ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hbd, hSeq⟩
  · have hsub' : ∀ e ∈ S, ∃ u ∈ ({a, b, c, d} : Finset V), ∃ v ∈ ({a, b, c, d} : Finset V), e = s(u, v) := by
      simpa [hUeq] using hsubU0
    have hlo1 := violCount_four_star_triangles P1 hS hab hac had hbc hbd hcd hsub' htree
    have hlo2 := violCount_four_star_triangles P2 hS hab hac had hbc hbd hcd hsub' htree
    have hhi1 : violCount P1 S ≤ m ^ (n - 3) := hcomp_eq ▸ violCount_le_pow P1 hS
    have hhi2 : violCount P2 S ≤ m ^ (n - 3) := hcomp_eq ▸ violCount_le_pow P2 hS
    have hlo1z : ((m : ℤ) - 3 * (totalTriDefect P1 : ℤ)) * (m : ℤ) ^ (n - 4) ≤ (violCount P1 S : ℤ) := by
      by_cases h : 3 * totalTriDefect P1 ≤ m
      · have := Nat.cast_le (α := ℤ).2 hlo1
        push_cast [Nat.cast_sub h] at this; exact this
      · have hc : (m : ℤ) - 3 * (totalTriDefect P1 : ℤ) ≤ 0 := by omega
        exact (mul_nonpos_of_nonpos_of_nonneg hc hpow_ge0).trans (Nat.cast_nonneg _)
    have hlo2z : ((m : ℤ) - 3 * (totalTriDefect P2 : ℤ)) * (m : ℤ) ^ (n - 4) ≤ (violCount P2 S : ℤ) := by
      by_cases h : 3 * totalTriDefect P2 ≤ m
      · have := Nat.cast_le (α := ℤ).2 hlo2
        push_cast [Nat.cast_sub h] at this; exact this
      · have hc : (m : ℤ) - 3 * (totalTriDefect P2 : ℤ) ≤ 0 := by omega
        exact (mul_nonpos_of_nonpos_of_nonneg hc hpow_ge0).trans (Nat.cast_nonneg _)
    have hhi1z : (violCount P1 S : ℤ) ≤ (m : ℤ) * (m : ℤ) ^ (n - 4) := by
      rw [← hpow3z]; exact_mod_cast hhi1
    have hhi2z : (violCount P2 S : ℤ) ≤ (m : ℤ) * (m : ℤ) ^ (n - 4) := by
      rw [← hpow3z]; exact_mod_cast hhi2
    have hD1nn : (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) := Nat.cast_nonneg _
    have hD2nn : (0 : ℤ) ≤ (totalTriDefect P2 : ℤ) := Nat.cast_nonneg _
    rcases Nat.even_or_odd S.card with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr, Even.neg_one_pow ⟨r, rfl⟩, one_mul]
      have hc : 3 * (totalTriDefect P1 : ℤ) ≤
          4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1 := by linarith
      have hstep := mul_le_mul_of_nonneg_right hc hpow_ge0
      have halg : ((m : ℤ) - 3 * (totalTriDefect P1 : ℤ)) * (m : ℤ) ^ (n - 4) -
          (m : ℤ) * (m : ℤ) ^ (n - 4) = -(3 * (totalTriDefect P1 : ℤ) * (m : ℤ) ^ (n - 4)) := by ring
      linarith only [hlo1z, hhi2z, hstep, halg]
    · rw [hr, Odd.neg_one_pow ⟨r, rfl⟩]
      have hc : 3 * (totalTriDefect P2 : ℤ) ≤
          4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1 := by linarith
      have hstep := mul_le_mul_of_nonneg_right hc hpow_ge0
      have halg : ((m : ℤ) - 3 * (totalTriDefect P2 : ℤ)) * (m : ℤ) ^ (n - 4) -
          (m : ℤ) * (m : ℤ) ^ (n - 4) = -(3 * (totalTriDefect P2 : ℤ) * (m : ℤ) ^ (n - 4)) := by ring
      linarith only [hlo2z, hhi1z, hstep, halg]
  · subst hSeq
    have hcard4 : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 V)).card = 4 :=
      card_c4_edges hab.ne hbc.ne hcd.ne hda.ne hac hbd
    rw [hcard4, show (-1 : ℤ) ^ 4 = 1 by norm_num, one_mul]
    rw [violCount_c4 P1 hab hbc hcd hda hac hbd]
    have hhi2 : violCount P2 {s(a, b), s(b, c), s(c, d), s(d, a)} ≤ m ^ (n - 3) :=
      hcomp_eq ▸ violCount_le_pow P2 hS
    have hhi2z : (violCount P2 {s(a, b), s(b, c), s(c, d), s(d, a)} : ℤ) ≤
        (m : ℤ) * (m : ℤ) ^ (n - 4) := by rw [← hpow3z]; exact_mod_cast hhi2
    have hdef := hOtherC4 a b c d hab hbc hcd hda hac hbd hNotSpec
    have hfix := fixCount_add_defect (c4Hol P1 a b c d)
    have hfixz : ((m : ℤ) - 4 * (totalTriDefect P1 : ℤ)) ≤ (fixCount (c4Hol P1 a b c d) : ℤ) := by
      omega
    have hD1nn : (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) := Nat.cast_nonneg _
    have hD2nn : (0 : ℤ) ≤ (totalTriDefect P2 : ℤ) := Nat.cast_nonneg _
    have hmul1 : ((m : ℤ) - 4 * (totalTriDefect P1 : ℤ)) * (m : ℤ) ^ (n - 4) ≤
        (fixCount (c4Hol P1 a b c d) : ℤ) * (m : ℤ) ^ (n - 4) :=
      mul_le_mul_of_nonneg_right hfixz hpow_ge0
    have hc : 4 * (totalTriDefect P1 : ℤ) ≤
        4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1 := by linarith
    have hstep := mul_le_mul_of_nonneg_right hc hpow_ge0
    have halg : ((m : ℤ) - 4 * (totalTriDefect P1 : ℤ)) * (m : ℤ) ^ (n - 4) -
        (m : ℤ) * (m : ℤ) ^ (n - 4) = -(4 * (totalTriDefect P1 : ℤ) * (m : ℤ) ^ (n - 4)) := by ring
    push_cast
    linarith only [hmul1, hhi2z, hstep, halg]

private lemma rest_case_comp32 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn5 : 5 ≤ Fintype.card V)
    {m : ℕ} (P1 P2 : PermAssign G m)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (hSc_gt : Fintype.card V - compCount S < S.card)
    (h3eq : Fintype.card V - compCount S = 3)
    (hcomp_eq : compCount S = Fintype.card V - 3)
    (hpow3z : (m : ℤ) ^ (Fintype.card V - 3) = (m : ℤ) * (m : ℤ) ^ (Fintype.card V - 4))
    [DecidableEq (subG S).ConnectedComponent] [Fintype (subG S).ConnectedComponent]
    (hS_sum_le : S.card ≤ ∑ C : (subG S).ConnectedComponent,
      let U := univ.filter (fun v : V => (subG S).connectedComponentMk v = C)
      U.card * (U.card - 1) / 2)
    (hsum_sz : ∑ C : (subG S).ConnectedComponent,
      ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) =
      Fintype.card V - compCount S)
    (hcomp_pos : ∀ C : (subG S).ConnectedComponent,
      1 ≤ (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card)
    (hno4 : ∀ C : (subG S).ConnectedComponent,
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card < 4) :
    let n := Fintype.card V;
    -((4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4)) ≤
      (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) := by
  intro n
  have hpow_ge0 : (0 : ℤ) ≤ (m : ℤ) ^ (n - 4) := by positivity
  have hex3 : ∃ C : (subG S).ConnectedComponent,
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 3 := by
    by_contra hall
    push_neg at hall
    have hleS : S.card ≤ n - compCount S := by
      calc S.card ≤ ∑ C : (subG S).ConnectedComponent,
            (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card *
              ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) / 2 := hS_sum_le
        _ ≤ ∑ C : (subG S).ConnectedComponent,
            ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) := by
          apply Finset.sum_le_sum; intro C _
          have hlt4 := hno4 C
          have hne3 := hall C
          have hpos := hcomp_pos C
          rcases (by omega : (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 1 ∨
              (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 2) with h | h <;> simp [h]
        _ = n - compCount S := hsum_sz
    omega
  obtain ⟨C0, hC0⟩ := hex3
  have hex2 : ∃ C1 : (subG S).ConnectedComponent, C1 ≠ C0 ∧
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C1)).card = 2 := by
    by_contra hall
    push_neg at hall
    have hother1 : ∀ C ≠ C0,
        (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1 = 0 := by
      intro C hne
      have hpair := Finset.add_le_sum (f := fun C : (subG S).ConnectedComponent =>
        (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)
        (fun _ _ => Nat.zero_le _) (mem_univ C0) (mem_univ C) hne.symm
      rw [hsum_sz] at hpair
      have hne2 := hall C hne
      have hpos := hcomp_pos C
      omega
    have hsum2 : ∑ C : (subG S).ConnectedComponent,
        ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) = 2 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ C0)]
      rw [Finset.sum_eq_zero (fun C hC => hother1 C (mem_erase.1 hC).1)]
      omega
    omega
  obtain ⟨C1, hC10, hC1⟩ := hex2
  have hOther1 : ∀ C, C ≠ C0 → C ≠ C1 →
      (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 1 := by
    intro C h0 h1
    have hsum3 : (3 - 1) + (2 - 1) +
        ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) ≤ 3 := by
      have hsub3 : ({C0, C1, C} : Finset (subG S).ConnectedComponent) ⊆ univ := subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun C : (subG S).ConnectedComponent =>
          (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)
        hsub3 (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert (by simp [hC10.symm, h0.symm]),
          Finset.sum_insert (by simp [h1.symm]), Finset.sum_singleton] at hle
      rw [hC0, hC1, hsum_sz] at hle; omega
    have hpos := hcomp_pos C
    omega
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hU0⟩ := Finset.card_eq_three.1 hC0
  obtain ⟨x, y, hxy_ne, hU1⟩ := Finset.card_eq_two.1 hC1
  have hx_not : x ∉ ({a, b, c} : Finset V) := by
    intro hx
    have hx0' : x ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C0) := hU0.symm ▸ hx
    have hx1' : x ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C1) :=
      hU1.symm ▸ (by simp : x ∈ ({x, y} : Finset V))
    have hx0 : (subG S).connectedComponentMk x = C0 := (Finset.mem_filter.1 hx0').2
    have hx1 : (subG S).connectedComponentMk x = C1 := (Finset.mem_filter.1 hx1').2
    exact hC10 (hx1.symm.trans hx0)
  have hy_not : y ∉ ({a, b, c} : Finset V) := by
    intro hy
    have hy0' : y ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C0) := hU0.symm ▸ hy
    have hy1' : y ∈ univ.filter (fun v : V => (subG S).connectedComponentMk v = C1) :=
      hU1.symm ▸ (by simp : y ∈ ({x, y} : Finset V))
    have hy0 : (subG S).connectedComponentMk y = C0 := (Finset.mem_filter.1 hy0').2
    have hy1 : (subG S).connectedComponentMk y = C1 := (Finset.mem_filter.1 hy1').2
    exact hC10 (hy1.symm.trans hy0)
  have hSsub4 : S ⊆ {s(a, b), s(b, c), s(c, a), s(x, y)} := by
    intro e he
    obtain ⟨C, ⟨u, v, hu, hv, rfl⟩, _⟩ := edge_in_some_comp hS he
    have huv : u ≠ v := (adj_of_mem_edgeFinset (hS he)).ne
    have hC01 : C = C0 ∨ C = C1 := by
      by_contra hneither; push_neg at hneither
      have h1 := hOther1 C hneither.1 hneither.2
      have hpair : ({u, v} : Finset V) ⊆ univ.filter (fun w => (subG S).connectedComponentMk w = C) := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      have := Finset.card_le_card hpair
      rw [Finset.card_pair huv] at this; omega
    rcases hC01 with rfl | rfl
    · have hu0 : u ∈ ({a, b, c} : Finset V) := hU0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
      have hv0 : v ∈ ({a, b, c} : Finset V) := hU0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      simp only [mem_insert, mem_singleton] at hu0 hv0 ⊢
      rcases hu0 with rfl | rfl | rfl <;> rcases hv0 with rfl | rfl | rfl
      · exact absurd rfl huv
      · left; rfl
      · right; right; left; exact Sym2.eq_swap
      · left; exact Sym2.eq_swap
      · exact absurd rfl huv
      · right; left; rfl
      · right; right; left; rfl
      · right; left; exact Sym2.eq_swap
      · exact absurd rfl huv
    · have hu1 : u ∈ ({x, y} : Finset V) := hU1 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
      have hv1 : v ∈ ({x, y} : Finset V) := hU1 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      simp only [mem_insert, mem_singleton] at hu1 hv1 ⊢
      rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
      · exact absurd rfl huv
      · right; right; right; rfl
      · right; right; right; exact Sym2.eq_swap
      · exact absurd rfl huv
  have hSeq4 : S = {s(a, b), s(b, c), s(c, a), s(x, y)} :=
    Finset.eq_of_subset_of_card_le hSsub4 (by
      have : ({s(a, b), s(b, c), s(c, a), s(x, y)} : Finset (Sym2 V)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      omega)
  have hab : G.Adj a b := adj_of_mem_edgeFinset (hS (by rw [hSeq4]; simp))
  have hbc : G.Adj b c := adj_of_mem_edgeFinset (hS (by rw [hSeq4]; simp))
  have hca : G.Adj c a := adj_of_mem_edgeFinset (hS (by rw [hSeq4]; simp))
  have hxy : G.Adj x y := adj_of_mem_edgeFinset (hS (by rw [hSeq4]; simp))
  have hcard4 : S.card = 4 := by
    have hle : S.card ≤ 4 := by
      rw [hSeq4]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    omega
  rw [hcard4, show (-1 : ℤ) ^ 4 = 1 by norm_num, one_mul]
  have hlo1 := hSeq4 ▸ violCount_tri_plus_edge P1 hab hbc hca hxy hx_not hy_not hn5
  have hhi2 : violCount P2 S ≤ m ^ (n - 3) := hcomp_eq ▸ violCount_le_pow P2 hS
  have hlo1z : ((m : ℤ) - (totalTriDefect P1 : ℤ)) * (m : ℤ) ^ (n - 4) ≤ (violCount P1 S : ℤ) := by
    by_cases h : totalTriDefect P1 ≤ m
    · have := Nat.cast_le (α := ℤ).2 hlo1
      push_cast [Nat.cast_sub h] at this; exact this
    · have hc : (m : ℤ) - (totalTriDefect P1 : ℤ) ≤ 0 := by omega
      have hmle : ((m : ℤ) - (totalTriDefect P1 : ℤ)) * (m : ℤ) ^ (n - 4) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hpow_ge0
      exact hmle.trans (Nat.cast_nonneg _)
  have hhi2z : (violCount P2 S : ℤ) ≤ (m : ℤ) * (m : ℤ) ^ (n - 4) := by
    rw [← hpow3z]; exact_mod_cast hhi2
  have hD1nn : (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) := Nat.cast_nonneg _
  have hD2nn : (0 : ℤ) ≤ (totalTriDefect P2 : ℤ) := Nat.cast_nonneg _
  have hc : (totalTriDefect P1 : ℤ) ≤
      4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1 := by linarith
  have hstep := mul_le_mul_of_nonneg_right hc hpow_ge0
  have halg : ((m : ℤ) - (totalTriDefect P1 : ℤ)) * (m : ℤ) ^ (n - 4) -
      (m : ℤ) * (m : ℤ) ^ (n - 4) = -((totalTriDefect P1 : ℤ) * (m : ℤ) ^ (n - 4)) := by ring
  linarith only [hlo1z, hhi2z, hstep, halg]

private lemma rest_term_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn5 : 5 ≤ Fintype.card V)
    {m : ℕ} (hm : 1 ≤ m) (P1 P2 : PermAssign G m)
    (Special : Finset (Finset (Sym2 V)))
    (hOtherC4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → {s(a, b), s(b, c), s(c, d), s(d, a)} ∉ Special →
      defect (c4Hol P1 a b c d) ≤ 4 * totalTriDefect P1)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (hNotTri : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → S ≠ {s(a, b), s(b, c), s(c, a)})
    (hNotSpec : S ∉ Special) :
    let n := Fintype.card V;
    -((4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4)) ≤
      (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) := by
  classical
  intro n
  have hpow_ge0 : (0 : ℤ) ≤ (m : ℤ) ^ (n - 4) := by positivity
  have hcomp_le : compCount S ≤ n := compCount_le S
  have hcomp_pos : ∀ C : (subG S).ConnectedComponent,
      1 ≤ (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card :=
    fun C => Finset.card_pos.2 ⟨C.out, Finset.mem_filter.2 ⟨Finset.mem_univ _, C.out_eq⟩⟩
  by_cases h4 : 4 ≤ n - compCount S
  · have h1 : violCount P1 S ≤ m ^ (n - 4) :=
      (violCount_le_pow P1 hS).trans (Nat.pow_le_pow_right hm (by omega))
    have h2 : violCount P2 S ≤ m ^ (n - 4) :=
      (violCount_le_pow P2 hS).trans (Nat.pow_le_pow_right hm (by omega))
    have h1z : (violCount P1 S : ℤ) ≤ (m : ℤ) ^ (n - 4) := by exact_mod_cast h1
    have h2z : (violCount P2 S : ℤ) ≤ (m : ℤ) ^ (n - 4) := by exact_mod_cast h2
    rcases Nat.even_or_odd S.card with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr, Even.neg_one_pow ⟨r, rfl⟩, one_mul]
      nlinarith [show (0 : ℤ) ≤ (violCount P1 S : ℤ) by positivity,
                 show (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) by positivity,
                 show (0 : ℤ) ≤ (totalTriDefect P2 : ℤ) by positivity]
    · rw [hr, Odd.neg_one_pow ⟨r, rfl⟩]
      nlinarith [show (0 : ℤ) ≤ (violCount P2 S : ℤ) by positivity,
                 show (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) by positivity,
                 show (0 : ℤ) ≤ (totalTriDefect P2 : ℤ) by positivity]
  · by_cases hfor : n - compCount S = S.card
    · rw [violCount_forest P1 hS hfor, violCount_forest P2 hS hfor, sub_self, mul_zero]
      nlinarith [show (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) by positivity,
                 show (0 : ℤ) ≤ (totalTriDefect P2 : ℤ) by positivity]
    · have hSc_gt : n - compCount S < S.card := by
        have := comp_size_sub_one_le_edges hS; omega
      have hS_sum_le : S.card ≤ ∑ C : (subG S).ConnectedComponent,
          let U := univ.filter (fun v : V => (subG S).connectedComponentMk v = C)
          U.card * (U.card - 1) / 2 := edges_le_sum_comp_pairs hS
      have hsum_sz := sum_comp_size_sub_one S
      have h2ge : 2 ≤ n - compCount S := by
        by_contra hlt2
        have hle1 : ∀ C : (subG S).ConnectedComponent,
            (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1 ≤ 1 := by
          intro C
          have := Finset.single_le_sum (f := fun C : (subG S).ConnectedComponent =>
            (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)
            (fun _ _ => Nat.zero_le _) (mem_univ C)
          omega
        have hleS : S.card ≤ n - compCount S := by
          calc S.card ≤ ∑ C : (subG S).ConnectedComponent,
                (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card *
                  ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) / 2 := hS_sum_le
            _ ≤ ∑ C : (subG S).ConnectedComponent,
                ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) := by
              apply Finset.sum_le_sum; intro C _
              have hC := hle1 C
              have hpos := hcomp_pos C
              rcases (by omega : (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 1 ∨
                  (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 2) with h | h <;> simp [h]
            _ = n - compCount S := hsum_sz
        omega
      by_cases h2eq : n - compCount S = 2
      · exfalso
        have hex3 : ∃ C : (subG S).ConnectedComponent,
            3 ≤ (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card := by
          by_contra hall
          push_neg at hall
          have hleS : S.card ≤ n - compCount S := by
            calc S.card ≤ ∑ C : (subG S).ConnectedComponent,
                  (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card *
                    ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) / 2 := hS_sum_le
              _ ≤ ∑ C : (subG S).ConnectedComponent,
                  ((univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1) := by
                apply Finset.sum_le_sum; intro C _
                have hlt3 := hall C
                have hpos := hcomp_pos C
                rcases (by omega : (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 1 ∨
                    (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 2) with h | h <;> simp [h]
              _ = n - compCount S := hsum_sz
          omega
        obtain ⟨C0, hC0⟩ := hex3
        let U0 := univ.filter (fun v : V => (subG S).connectedComponentMk v = C0)
        have hU0_eq3 : U0.card = 3 := by
          have := Finset.single_le_sum (f := fun C : (subG S).ConnectedComponent =>
            (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)
            (fun _ _ => Nat.zero_le _) (mem_univ C0)
          rw [hsum_sz] at this
          dsimp only [U0]
          omega
        have hOther1 : ∀ C ≠ C0,
            (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card = 1 := by
          intro C hne
          have hpair := Finset.add_le_sum (f := fun C : (subG S).ConnectedComponent =>
            (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card - 1)
            (fun _ _ => Nat.zero_le _) (mem_univ C0) (mem_univ C) hne.symm
          rw [hsum_sz] at hpair
          have hpos := hcomp_pos C
          omega
        obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hU0⟩ := Finset.card_eq_three.1 hU0_eq3
        have hS_sub3 : S ⊆ {s(a, b), s(b, c), s(c, a)} := by
          intro e he
          obtain ⟨C, ⟨u, v, hu, hv, rfl⟩, _⟩ := edge_in_some_comp hS he
          have huv : u ≠ v := (adj_of_mem_edgeFinset (hS he)).ne
          have hCC0 : C = C0 := by
            by_contra hne
            have h1 := hOther1 C hne
            have huM : u ∈ univ.filter (fun w => (subG S).connectedComponentMk w = C) := by simp [hu]
            have hvM : v ∈ univ.filter (fun w => (subG S).connectedComponentMk w = C) := by simp [hv]
            have hpair : ({u, v} : Finset V) ⊆ univ.filter (fun w => (subG S).connectedComponentMk w = C) := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
            have := Finset.card_le_card hpair
            rw [Finset.card_pair huv] at this; omega
          subst hCC0
          have hu0 : u ∈ U0 := by simp [U0, hu]
          have hv0 : v ∈ U0 := by simp [U0, hv]
          rw [hU0] at hu0 hv0
          simp only [mem_insert, mem_singleton] at hu0 hv0 ⊢
          rcases hu0 with rfl | rfl | rfl <;> rcases hv0 with rfl | rfl | rfl
          · exact absurd rfl huv
          · left; rfl
          · right; right; exact Sym2.eq_swap
          · left; exact Sym2.eq_swap
          · exact absurd rfl huv
          · right; left; rfl
          · right; right; rfl
          · right; left; exact Sym2.eq_swap
          · exact absurd rfl huv
        have hS_eq3 : S = {s(a, b), s(b, c), s(c, a)} :=
          Finset.eq_of_subset_of_card_le hS_sub3 (by
            have : ({s(a, b), s(b, c), s(c, a)} : Finset (Sym2 V)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
            omega)
        have hab : G.Adj a b := adj_of_mem_edgeFinset (hS (by rw [hS_eq3]; simp))
        have hbc : G.Adj b c := adj_of_mem_edgeFinset (hS (by rw [hS_eq3]; simp))
        have hca : G.Adj c a := adj_of_mem_edgeFinset (hS (by rw [hS_eq3]; simp))
        exact hNotTri a b c hab hbc hca hS_eq3
      · have h3eq : n - compCount S = 3 := by omega
        have hcomp_eq : compCount S = n - 3 := by omega
        have hpow3 : m ^ (n - 3) = m * m ^ (n - 4) := by rw [← pow_succ']; congr 1; omega
        have hpow3z : (m : ℤ) ^ (n - 3) = (m : ℤ) * (m : ℤ) ^ (n - 4) := by exact_mod_cast hpow3
        by_cases hex4 : ∃ C : (subG S).ConnectedComponent,
            4 ≤ (univ.filter (fun v : V => (subG S).connectedComponentMk v = C)).card
        · exact rest_case_comp4 P1 P2 Special hOtherC4 hS hNotSpec hSc_gt h3eq hcomp_eq
            hpow3z hsum_sz hcomp_pos hex4
        · push_neg at hex4
          exact rest_case_comp32 hn5 P1 P2 hS hSc_gt h3eq hcomp_eq
            hpow3z hS_sum_le hsum_sz hcomp_pos hex4

/-- Master asymptotic comparison lemma between two full covers `P1, P2` of `G`. -/
lemma numColorings_diff_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn5 : 5 ≤ Fintype.card V)
    {m : ℕ} (hm : 1 ≤ m) (P1 P2 : PermAssign G m)
    (Special : Finset (Finset (Sym2 V)))
    (hSpec_sub : ∀ S ∈ Special, S ∈ G.edgeFinset.powerset ∧
      ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
        a ≠ c ∧ b ≠ d ∧ S = {s(a, b), s(b, c), s(c, d), s(d, a)} ∧
        defect (c4Hol P2 a b c d) = m)
    (hOtherC4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → {s(a, b), s(b, c), s(c, d), s(d, a)} ∉ Special →
      defect (c4Hol P1 a b c d) ≤ 4 * totalTriDefect P1)
    (bonus : ℕ)
    (hBonus : (bonus : ℤ) * (m : ℤ) ^ (Fintype.card V - 3) ≤
      ∑ S ∈ Special, (violCount P1 S : ℤ)) :
    let n := Fintype.card V
    let E := G.edgeFinset.powerset.card
    ((totalTriDefect P1 : ℤ) - (totalTriDefect P2 : ℤ) + (bonus : ℤ)) * (m : ℤ) ^ (n - 3) -
      (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) *
        (m : ℤ) ^ (n - 4) ≤
      (numColorings (coverOfAssign P1) : ℤ) - (numColorings (coverOfAssign P2) : ℤ) := by
  classical
  intro n E
  rw [inclusion_exclusion P1, inclusion_exclusion P2, ← Finset.sum_sub_distrib]
  have hterm_eq : ∀ S ∈ G.edgeFinset.powerset,
      (-1 : ℤ) ^ S.card * (violCount P1 S : ℤ) - (-1 : ℤ) ^ S.card * (violCount P2 S : ℤ) =
        (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) := fun S _ => by ring
  rw [Finset.sum_congr rfl hterm_eq]
  let triEdgeSet (t : Finset V) : Finset (Sym2 V) :=
    if ht : t ∈ triangles G then
      let a := (tri_exists_triple ht).choose
      let b := (tri_exists_triple ht).choose_spec.choose
      let c := (tri_exists_triple ht).choose_spec.choose_spec.choose
      {s(a, b), s(b, c), s(c, a)}
    else ∅
  let TriSets : Finset (Finset (Sym2 V)) := (triangles G).image triEdgeSet
  have hTri_sub : TriSets ⊆ G.edgeFinset.powerset := by
    intro S hS
    rcases mem_image.1 hS with ⟨t, ht, rfl⟩
    simp only [mem_powerset, triEdgeSet, dif_pos ht]
    obtain ⟨heq, hab, hbc, hca⟩ := (tri_exists_triple ht).choose_spec.choose_spec.choose_spec
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact mem_edgeFinset_of_adj (by assumption)
  have hSpec_pow : Special ⊆ G.edgeFinset.powerset := fun S hS => (hSpec_sub S hS).1
  have hDisj : Disjoint TriSets Special := by
    rw [Finset.disjoint_left]
    intro S hT hSp
    rcases mem_image.1 hT with ⟨t, ht, rfl⟩
    obtain ⟨_, a, b, c, d, hab, hbc, hcd, hda, hac, hbd, hSeq, _⟩ := hSpec_sub _ hSp
    have hcard3 : (triEdgeSet t).card ≤ 3 := by
      simp only [triEdgeSet, dif_pos ht]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hcard4 : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 V)).card = 4 :=
      card_c4_edges hab.ne hbc.ne hcd.ne hda.ne hac hbd
    rw [hSeq] at hcard3; omega
  have hTri_inj : Set.InjOn triEdgeSet (triangles G : Set (Finset V)) := by
    intro t1 ht1 t2 ht2 heq
    simp only [mem_coe] at ht1 ht2
    simp only [triEdgeSet, dif_pos ht1, dif_pos ht2] at heq
    set a1 := (tri_exists_triple ht1).choose
    set b1 := (tri_exists_triple ht1).choose_spec.choose
    set c1 := (tri_exists_triple ht1).choose_spec.choose_spec.choose
    set a2 := (tri_exists_triple ht2).choose
    set b2 := (tri_exists_triple ht2).choose_spec.choose
    set c2 := (tri_exists_triple ht2).choose_spec.choose_spec.choose
    obtain ⟨heq1, hab1, hbc1, hca1⟩ := (tri_exists_triple ht1).choose_spec.choose_spec.choose_spec
    obtain ⟨heq2, hab2, hbc2, hca2⟩ := (tri_exists_triple ht2).choose_spec.choose_spec.choose_spec
    change t1 = {a1, b1, c1} at heq1
    change t2 = {a2, b2, c2} at heq2
    change ({s(a1, b1), s(b1, c1), s(c1, a1)} : Finset (Sym2 V)) = {s(a2, b2), s(b2, c2), s(c2, a2)} at heq
    have hsub12 : t1 ⊆ t2 := by
      intro x hx
      rw [heq1] at hx; rw [heq2]
      have hmem_e : ∃ y, s(x, y) ∈ ({s(a1, b1), s(b1, c1), s(c1, a1)} : Finset (Sym2 V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨b1, by simp⟩
        · exact ⟨c1, by simp⟩
        · exact ⟨a1, by simp⟩
      obtain ⟨y, hy⟩ := hmem_e
      rw [heq] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hy ⊢
      rcases hy with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;>
        simp [Finset.mem_insert, Finset.mem_singleton]
    exact Finset.eq_of_subset_of_card_le hsub12
      (by rw [(mem_triangles_iff.1 ht1).1, (mem_triangles_iff.1 ht2).1])
  have hSum_Tri :
      ∑ S ∈ TriSets, (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) =
        ((totalTriDefect P1 : ℤ) - (totalTriDefect P2 : ℤ)) * (m : ℤ) ^ (n - 3) := by
    rw [Finset.sum_image hTri_inj]
    unfold totalTriDefect
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [triEdgeSet, dif_pos ht]
    set a := (tri_exists_triple ht).choose
    set b := (tri_exists_triple ht).choose_spec.choose
    set c := (tri_exists_triple ht).choose_spec.choose_spec.choose
    obtain ⟨heq, hab, hbc, hca⟩ := (tri_exists_triple ht).choose_spec.choose_spec.choose_spec
    have hcard3 : ({s(a, b), s(b, c), s(c, a)} : Finset (Sym2 V)).card = 3 :=
      card_c3_edges hab.ne hbc.ne hca.ne
    rw [hcard3, violCount_triangle P1 hab hbc hca, violCount_triangle P2 hab hbc hca]
    have hd1 : triDefect P1 t = defect (triHol P1 a b c) := by rw [heq, triDefect_eq P1 hab hbc hca]
    have hd2 : triDefect P2 t = defect (triHol P2 a b c) := by rw [heq, triDefect_eq P2 hab hbc hca]
    have hf1 := fixCount_add_defect (triHol P1 a b c)
    have hf2 := fixCount_add_defect (triHol P2 a b c)
    rw [hd1, hd2]
    have hf1z : (fixCount (triHol P1 a b c) : ℤ) = (m : ℤ) - (defect (triHol P1 a b c) : ℤ) := by omega
    have hf2z : (fixCount (triHol P2 a b c) : ℤ) = (m : ℤ) - (defect (triHol P2 a b c) : ℤ) := by omega
    push_cast
    rw [hf1z, hf2z]
    ring
  have hSum_Spec :
      (bonus : ℤ) * (m : ℤ) ^ (n - 3) ≤
        ∑ S ∈ Special, (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) := by
    have heq : ∑ S ∈ Special, (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) =
        ∑ S ∈ Special, (violCount P1 S : ℤ) := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨_, a, b, c, d, hab, hbc, hcd, hda, hac, hbd, rfl, hdef⟩ := hSpec_sub S hS
      have hcard4 : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 V)).card = 4 :=
        card_c4_edges hab.ne hbc.ne hcd.ne hda.ne hac hbd
      rw [hcard4, violCount_c4 P2 hab hbc hcd hda hac hbd]
      have hfix0 : fixCount (c4Hol P2 a b c d) = 0 := by
        have := fixCount_add_defect (c4Hol P2 a b c d); omega
      rw [hfix0]; simp
    rw [heq]; exact hBonus
  let Rest := G.edgeFinset.powerset \ (TriSets ∪ Special)
  have hTerm_Rest : ∀ S ∈ Rest,
      -((4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4)) ≤
        (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) := by
    intro S hSR
    simp only [Rest, mem_sdiff, mem_powerset, mem_union, not_or] at hSR
    obtain ⟨hS, hNotTri, hNotSpec⟩ := hSR
    apply rest_term_lower_bound hn5 hm P1 P2 Special hOtherC4 hS _ hNotSpec
    intro a b c hab hbc hca hSeq
    apply hNotTri
    have htri : ({a, b, c} : Finset V) ∈ triangles G := by
      rw [mem_triangles_iff]
      refine ⟨Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hca.ne.symm, hbc.ne, rfl⟩, ?_⟩
      intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hxy
    refine mem_image.2 ⟨{a, b, c}, htri, ?_⟩
    simp only [triEdgeSet, dif_pos htri]
    set a' := (tri_exists_triple htri).choose
    set b' := (tri_exists_triple htri).choose_spec.choose
    set c' := (tri_exists_triple htri).choose_spec.choose_spec.choose
    obtain ⟨heq', hab', hbc', hca'⟩ := (tri_exists_triple htri).choose_spec.choose_spec.choose_spec
    change ({a, b, c} : Finset V) = {a', b', c'} at heq'
    change ({s(a', b'), s(b', c'), s(c', a')} : Finset (Sym2 V)) = S
    rw [hSeq]
    have hsub : ({s(a', b'), s(b', c'), s(c', a')} : Finset (Sym2 V)) ⊆ {s(a, b), s(b, c), s(c, a)} := by
      intro e he
      have he_pair : ∃ u v, e = s(u, v) ∧ u ∈ ({a, b, c} : Finset V) ∧ v ∈ ({a, b, c} : Finset V) ∧ u ≠ v := by
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨a', b', rfl, by rw [heq']; simp, by rw [heq']; simp, hab'.ne⟩
        · exact ⟨b', c', rfl, by rw [heq']; simp, by rw [heq']; simp, hbc'.ne⟩
        · exact ⟨c', a', rfl, by rw [heq']; simp, by rw [heq']; simp, hca'.ne⟩
      obtain ⟨u, v, rfl, hu, hv, huv⟩ := he_pair
      simp only [mem_insert, mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · left; rfl
      · right; right; exact Sym2.eq_swap
      · left; exact Sym2.eq_swap
      · exact absurd rfl huv
      · right; left; rfl
      · right; right; rfl
      · right; left; exact Sym2.eq_swap
      · exact absurd rfl huv
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [card_c3_edges hab'.ne hbc'.ne hca'.ne, card_c3_edges hab.ne hbc.ne hca.ne])
  -- Combine TriSets, Special, and Rest!
  have hUnion : G.edgeFinset.powerset = (TriSets ∪ Special) ∪ Rest := by
    rw [Finset.union_sdiff_of_subset (Finset.union_subset hTri_sub hSpec_pow)]
  have hDisjR : Disjoint (TriSets ∪ Special) Rest := Finset.disjoint_sdiff
  rw [hUnion, Finset.sum_union hDisjR, Finset.sum_union hDisj, hSum_Tri]
  have hRest_card : (Rest.card : ℤ) ≤ (E : ℤ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hSum_Rest :
      -(E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4) ≤
        ∑ S ∈ Rest, (-1 : ℤ) ^ S.card * ((violCount P1 S : ℤ) - (violCount P2 S : ℤ)) := by
    calc -(E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4)
        ≤ -(Rest.card : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4) := by
          have hnn : 0 ≤ (4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4) := by
            positivity
          nlinarith
      _ = ∑ _S ∈ Rest, -((4 * (totalTriDefect P1 : ℤ) + 3 * (totalTriDefect P2 : ℤ) + 1) * (m : ℤ) ^ (n - 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hTerm_Rest
  linarith

end cover_ie

/-! Section 5: Modular graph construction (BaseGraph + 2-ring disks + Reinforce) -/

section graph_construction

abbrev vp : Fin 15 := 0
abbrev vq : Fin 15 := 1
abbrev vu : Fin 15 := 2
abbrev vw1 : Fin 15 := 3
abbrev vw2 : Fin 15 := 4
abbrev vw3 : Fin 15 := 5
abbrev vo : Fin 15 := 6
abbrev vsp : Fin 15 := 7
abbrev vsq : Fin 15 := 8
abbrev vsu : Fin 15 := 9
abbrev vsw : Fin 15 := 10
abbrev va1 : Fin 15 := 11
abbrev va2 : Fin 15 := 12
abbrev va3 : Fin 15 := 13
abbrev va4 : Fin 15 := 14

def baseEdges : List (Fin 15 × Fin 15) :=
  [ (vp, vu), (vu, vq),
    (vp, vw1), (vw1, vq),
    (vp, vw2), (vw2, vq),
    (vp, vw3), (vw3, vq),
    (vw1, vw2), (vw2, vw3),
    (vo, vsp), (vsp, vp),
    (vo, vsq), (vsq, vq),
    (vo, vsu), (vsu, vu),
    (vo, vsw), (vsw, vw1),
    (vo, va1), (va1, va2), (va2, va3), (va3, va4), (va4, vo) ]

def baseAdjB (x y : Fin 15) : Bool :=
  baseEdges.any (fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x))

def baseGraph : SimpleGraph (Fin 15) where
  Adj x y := baseAdjB x y = true
  symm := ⟨fun x y => by revert x y; decide⟩
  loopless := ⟨fun x => by revert x; decide⟩

instance : DecidableRel baseGraph.Adj := fun x y => inferInstanceAs (Decidable (baseAdjB x y = true))

lemma baseGraph_connected : baseGraph.Connected := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ z : Fin 15, baseGraph.Reachable vo z from (h x).symm.trans (h y)
  intro z
  fin_cases z
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsp)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vsp vp))
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsq)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vsq vq))
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsu)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vsu vu))
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsw)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vsw vw1))
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsw)).trans
      ((SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vsw vw1)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vw1 vw2)))
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsw)).trans
      ((SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vsw vw1)).trans
      ((SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vw1 vw2)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vw2 vw3))))
  · exact SimpleGraph.Reachable.refl vo
  · exact SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsp)
  · exact SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsq)
  · exact SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsu)
  · exact SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo vsw)
  · exact SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo va1)
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo va1)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj va1 va2))
  · exact (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo va1)).trans
      ((SimpleGraph.Adj.reachable (by decide : baseGraph.Adj va1 va2)).trans
      (SimpleGraph.Adj.reachable (by decide : baseGraph.Adj va2 va3)))
  · exact SimpleGraph.Adj.reachable (by decide : baseGraph.Adj vo va4)

lemma baseGraph_c4_fin6 : ∀ a b c d : Fin 6,
    let a' : Fin 15 := Fin.castLE (by decide) a
    let b' : Fin 15 := Fin.castLE (by decide) b
    let c' : Fin 15 := Fin.castLE (by decide) c
    let d' : Fin 15 := Fin.castLE (by decide) d
    baseGraph.Adj a' b' → baseGraph.Adj b' c' → baseGraph.Adj c' d' → baseGraph.Adj d' a' →
    a' ≠ c' → b' ≠ d' →
    baseGraph.Adj a' c' ∨ baseGraph.Adj b' d' ∨
    ({s(a', b'), s(b', c'), s(c', d'), s(d', a')} : Finset (Sym2 (Fin 15))) =
      {s(vp, vu), s(vu, vq), s(vq, vw1), s(vw1, vp)} ∨
    ({s(a', b'), s(b', c'), s(c', d'), s(d', a')} : Finset (Sym2 (Fin 15))) =
      {s(vp, vu), s(vu, vq), s(vq, vw2), s(vw2, vp)} ∨
    ({s(a', b'), s(b', c'), s(c', d'), s(d', a')} : Finset (Sym2 (Fin 15))) =
      {s(vp, vu), s(vu, vq), s(vq, vw3), s(vw3, vp)} ∨
    ({s(a', b'), s(b', c'), s(c', d'), s(d', a')} : Finset (Sym2 (Fin 15))) =
      {s(vp, vw1), s(vw1, vq), s(vq, vw3), s(vw3, vp)} := by
  decide

lemma baseGraph_no_c4_ge6 : ∀ x : Fin 15, ¬ (x.val < 6) →
    ∀ y : Fin 15, baseGraph.Adj x y →
    ∀ w : Fin 15, baseGraph.Adj x w → y ≠ w →
    ∀ z : Fin 15, z ≠ x → ¬ (baseGraph.Adj y z ∧ baseGraph.Adj z w) := by
  decide

lemma baseGraph_c4_classify {a b c d : Fin 15}
    (hab : baseGraph.Adj a b) (hbc : baseGraph.Adj b c)
    (hcd : baseGraph.Adj c d) (hda : baseGraph.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    baseGraph.Adj a c ∨ baseGraph.Adj b d ∨
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 15))) = {s(vp, vu), s(vu, vq), s(vq, vw1), s(vw1, vp)} ∨
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 15))) = {s(vp, vu), s(vu, vq), s(vq, vw2), s(vw2, vp)} ∨
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 15))) = {s(vp, vu), s(vu, vq), s(vq, vw3), s(vw3, vp)} ∨
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 15))) = {s(vp, vw1), s(vw1, vq), s(vq, vw3), s(vw3, vp)} := by
  have hlt6 : ∀ x y z w : Fin 15, baseGraph.Adj x y → baseGraph.Adj y z →
      baseGraph.Adj z w → baseGraph.Adj w x → x ≠ z → y ≠ w → x.val < 6 := by
    intro x y z w h1 h2 h3 h4 hxz hyw
    by_contra hge
    exact baseGraph_no_c4_ge6 x hge y h1 w h4.symm hyw z hxz.symm ⟨h2, h3⟩
  have ha6 : a.val < 6 := hlt6 a b c d hab hbc hcd hda hac hbd
  have hb6 : b.val < 6 := hlt6 b c d a hbc hcd hda hab hbd hac.symm
  have hc6 : c.val < 6 := hlt6 c d a b hcd hda hab hbc hac.symm hbd.symm
  have hd6 : d.val < 6 := hlt6 d a b c hda hab hbc hcd hbd.symm hac
  exact baseGraph_c4_fin6 ⟨a.val, ha6⟩ ⟨b.val, hb6⟩ ⟨c.val, hc6⟩ ⟨d.val, hd6⟩ hab hbc hcd hda hac hbd

/-! Generic 2-ring disk attachment -/

inductive DiskV (L : ℕ) : Type
  | m : Fin L → DiskV L
  | n : Fin L → DiskV L
  | c : DiskV L
  deriving DecidableEq

instance (L : ℕ) : Fintype (DiskV L) :=
  Fintype.ofEquiv (Fin L ⊕ Fin L ⊕ Unit)
    { toFun := fun x => match x with
        | .inl i => .m i
        | .inr (.inl i) => .n i
        | .inr (.inr ()) => .c
      invFun := fun x => match x with
        | .m i => .inl i
        | .n i => .inr (.inl i)
        | .c => .inr (.inr ())
      left_inv := fun x => by rcases x with _ | _ | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Attach a 2-ring triangulated disk along a closed walk `W : Fin L → V`. -/
def addDisk {V : Type} (G : SimpleGraph V) {L : ℕ} [NeZero L] (W : Fin L → V) :
    SimpleGraph (V ⊕ DiskV L) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.m i) => u = W i ∨ u = W (i + 1)
    | .inr (.m i), .inl u => u = W i ∨ u = W (i + 1)
    | .inr (.m i), .inr (.m j) => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
    | .inr (.m i), .inr (.n j) => i = j ∨ i = j + 1
    | .inr (.n j), .inr (.m i) => i = j ∨ i = j + 1
    | .inr (.n i), .inr (.n j) => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
    | .inr (.n _), .inr .c => True
    | .inr .c, .inr (.n _) => True
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x with
    | inl u => cases y with
      | inl v => exact h.symm
      | inr d => cases d <;> exact h
    | inr d1 => cases y with
      | inl v => cases d1 <;> exact h
      | inr d2 =>
        cases d1 <;> cases d2
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact h
        · exact h
        · exact h
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact h
        · exact h
        · exact h
        · exact h⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr d => cases d with
      | m i => exact h.1 rfl
      | n i => exact h.1 rfl
      | c => exact h⟩

instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} [NeZero L]
    (W : Fin L → V) : DecidableRel (addDisk G W).Adj := by
  intro x y
  cases x with
  | inl u => cases y with
    | inl v => exact inferInstanceAs (Decidable (G.Adj u v))
    | inr d => cases d with
      | m i => exact inferInstanceAs (Decidable (u = W i ∨ u = W (i + 1)))
      | n i => exact isFalse id
      | c => exact isFalse id
  | inr d1 => cases y with
    | inl v => cases d1 with
      | m i => exact inferInstanceAs (Decidable (v = W i ∨ v = W (i + 1)))
      | n i => exact isFalse id
      | c => exact isFalse id
    | inr d2 => cases d1 with
      | m i => cases d2 with
        | m j => exact inferInstanceAs (Decidable (i ≠ j ∧ (j = i + 1 ∨ i = j + 1)))
        | n j => exact inferInstanceAs (Decidable (i = j ∨ i = j + 1))
        | c => exact isFalse id
      | n i => cases d2 with
        | m j => exact inferInstanceAs (Decidable (j = i ∨ j = i + 1))
        | n j => exact inferInstanceAs (Decidable (i ≠ j ∧ (j = i + 1 ∨ i = j + 1)))
        | c => exact isTrue trivial
      | c => cases d2 with
        | m j => exact isFalse id
        | n j => exact isTrue trivial
        | c => exact isFalse id

/-- Well-formedness of a closed walk for 2-ring disk attachment. -/
structure GoodWalk {V : Type} (G : SimpleGraph V) {L : ℕ} [NeZero L] (W : Fin L → V) : Prop where
  hL : 5 ≤ L
  hadj : ∀ i : Fin L, G.Adj (W i) (W (i + 1))
  hno2 : ∀ i : Fin L, W i ≠ W (i + 2) ∧ ¬ G.Adj (W i) (W (i + 2))
  hno3 : ∀ i : Fin L, W i ≠ W (i + 3)

lemma fin_add_one_ne {L : ℕ} [NeZero L] (hL : 5 ≤ L) (i : Fin L) : i ≠ i + 1 := by
  intro h
  have := congrArg Fin.val h
  have hi := i.isLt
  have h1 : (1 : Fin L).val = 1 := by change 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1, mod_lt_two_mul (by omega) (by omega)] at this
  split_ifs at this <;> omega

lemma fin_add_two_ne {L : ℕ} [NeZero L] (hL : 5 ≤ L) (i : Fin L) : i ≠ i + 2 := by
  intro h
  have := congrArg Fin.val h
  have hi := i.isLt
  have h2 : (2 : Fin L).val = 2 := by change 2 % L = 2; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h2, mod_lt_two_mul (by omega) (by omega)] at this
  split_ifs at this <;> omega

lemma fin_add_three_ne {L : ℕ} [NeZero L] (hL : 5 ≤ L) (i : Fin L) : i ≠ i + 3 := by
  intro h
  have := congrArg Fin.val h
  have hi := i.isLt
  have h3 : (3 : Fin L).val = 3 := by change 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h3, mod_lt_two_mul (by omega) (by omega)] at this
  split_ifs at this <;> omega

lemma fin_add_four_ne {L : ℕ} [NeZero L] (hL : 5 ≤ L) (i : Fin L) : i ≠ i + 4 := by
  intro h
  have := congrArg Fin.val h
  have hi := i.isLt
  have h4 : (4 : Fin L).val = 4 := by change 4 % L = 4; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h4, mod_lt_two_mul (by omega) (by omega)] at this
  split_ifs at this <;> omega

lemma fin_add_two {L : ℕ} [NeZero L] (i : Fin L) : i + 1 + 1 = i + 2 := by
  apply Fin.ext
  change ((i.val + 1 % L) % L + 1 % L) % L = (i.val + 2 % L) % L
  have h1 : (i.val + 1 % L) % L ≡ i.val + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
  have h2 : ((i.val + 1 % L) % L + 1 % L) % L ≡ i.val + 1 + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (h1.add (Nat.mod_modEq _ _))
  have h3 : (i.val + 2 % L) % L ≡ i.val + 2 [MOD L] :=
    (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
  simpa [Nat.ModEq, Nat.mod_mod] using h2.trans h3.symm

lemma fin_add_three {L : ℕ} [NeZero L] (i : Fin L) : i + 1 + 1 + 1 = i + 3 := by
  apply Fin.ext
  change (((i.val + 1 % L) % L + 1 % L) % L + 1 % L) % L = (i.val + 3 % L) % L
  have h1 : (i.val + 1 % L) % L ≡ i.val + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
  have h2 : ((i.val + 1 % L) % L + 1 % L) % L ≡ i.val + 1 + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (h1.add (Nat.mod_modEq _ _))
  have h3 : (((i.val + 1 % L) % L + 1 % L) % L + 1 % L) % L ≡ i.val + 1 + 1 + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (h2.add (Nat.mod_modEq _ _))
  have h4 : (i.val + 3 % L) % L ≡ i.val + 3 [MOD L] :=
    (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
  simpa [Nat.ModEq, Nat.mod_mod] using h3.trans h4.symm

lemma fin_add_four {L : ℕ} [NeZero L] (i : Fin L) : i + 1 + 1 + 1 + 1 = i + 4 := by
  apply Fin.ext
  change ((((i.val + 1 % L) % L + 1 % L) % L + 1 % L) % L + 1 % L) % L = (i.val + 4 % L) % L
  have h1 : (i.val + 1 % L) % L ≡ i.val + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
  have h2 : ((i.val + 1 % L) % L + 1 % L) % L ≡ i.val + 1 + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (h1.add (Nat.mod_modEq _ _))
  have h3 : (((i.val + 1 % L) % L + 1 % L) % L + 1 % L) % L ≡ i.val + 1 + 1 + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (h2.add (Nat.mod_modEq _ _))
  have h4 : ((((i.val + 1 % L) % L + 1 % L) % L + 1 % L) % L + 1 % L) % L ≡ i.val + 1 + 1 + 1 + 1 [MOD L] :=
    (Nat.mod_modEq _ _).trans (h3.add (Nat.mod_modEq _ _))
  have h5 : (i.val + 4 % L) % L ≡ i.val + 4 [MOD L] :=
    (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
  simpa [Nat.ModEq, Nat.mod_mod] using h4.trans h5.symm

lemma addDisk_connected {V : Type} {G : SimpleGraph V} {L : ℕ} [NeZero L] {W : Fin L → V}
    (hG : G.Connected) (hW : GoodWalk G W) : (addDisk G W).Connected := by
  haveI : Nonempty V := hG.nonempty
  have hLpos : 0 < L := by have := hW.hL; omega
  let i0 : Fin L := ⟨0, hLpos⟩
  let r : V ⊕ DiskV L := .inl (W i0)
  let emb : G →g addDisk G W := ⟨Sum.inl, fun h => h⟩
  have hreach : ∀ x : V ⊕ DiskV L, (addDisk G W).Reachable r x := by
    intro x
    cases x with
    | inl v =>
      obtain ⟨w⟩ := hG.preconnected (W i0) v
      exact ⟨w.map emb⟩
    | inr d =>
      cases d with
      | m i =>
        have h1 : (addDisk G W).Reachable r (.inl (W i)) := by
          obtain ⟨w⟩ := hG.preconnected (W i0) (W i)
          exact ⟨w.map emb⟩
        have hadj : (addDisk G W).Adj (.inl (W i)) (.inr (.m i)) := Or.inl rfl
        exact h1.trans hadj.reachable
      | n i =>
        have h1 : (addDisk G W).Reachable r (.inl (W i)) := by
          obtain ⟨w⟩ := hG.preconnected (W i0) (W i)
          exact ⟨w.map emb⟩
        have hadj1 : (addDisk G W).Adj (.inl (W i)) (.inr (.m i)) := Or.inl rfl
        have hadj2 : (addDisk G W).Adj (.inr (.m i)) (.inr (.n i)) := Or.inl rfl
        exact h1.trans (hadj1.reachable.trans hadj2.reachable)
      | c =>
        have hadj1 : (addDisk G W).Adj r (.inr (.m i0)) := Or.inl rfl
        have hadj2 : (addDisk G W).Adj (.inr (.m i0)) (.inr (.n i0)) := Or.inl rfl
        have hadj3 : (addDisk G W).Adj (.inr (.n i0)) (.inr .c) := trivial
        exact hadj1.reachable.trans (hadj2.reachable.trans hadj3.reachable)
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

lemma goodWalk_lift {V : Type} {G : SimpleGraph V} {L1 L2 : ℕ} [NeZero L1] [NeZero L2] {W1 : Fin L1 → V}
    {W2 : Fin L2 → V} (hW2 : GoodWalk G W2) :
    GoodWalk (addDisk G W1) (Sum.inl ∘ W2) where
  hL := hW2.hL
  hadj i := hW2.hadj i
  hno2 i := ⟨fun h => (hW2.hno2 i).1 (Sum.inl.inj h), (hW2.hno2 i).2⟩
  hno3 i := fun h => hW2.hno3 i (Sum.inl.inj h)

/-- Every 4-cycle in `addDisk G W` either lies completely in `G` or has a chord! -/
lemma addDisk_c4_chord {V : Type} {G : SimpleGraph V} {L : ℕ} [NeZero L] {W : Fin L → V}
    (hW : GoodWalk G W) {a b c d : V ⊕ DiskV L}
    (hab : (addDisk G W).Adj a b) (hbc : (addDisk G W).Adj b c)
    (hcd : (addDisk G W).Adj c d) (hda : (addDisk G W).Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (addDisk G W).Adj a c ∨ (addDisk G W).Adj b d ∨
    (∃ a' b' c' d' : V, a = .inl a' ∧ b = .inl b' ∧ c = .inl c' ∧ d = .inl d') := by
  have hL := hW.hL
  have hLne1 := fin_add_one_ne hL
  have hLne2 := fin_add_two_ne hL
  have hLne3 := fin_add_three_ne hL
  have hLne_nat : L ≠ 1 := by omega
  have hLne3 := fin_add_three_ne hL
  have hLne4 := fin_add_four_ne hL
  -- Helper: check when a single vertex x is `c`, `n i`, or `m i`
  have hcase_c : ∀ x y z : V ⊕ DiskV L,
      (addDisk G W).Adj (.inr DiskV.c) x → (addDisk G W).Adj x y →
      (addDisk G W).Adj y z → (addDisk G W).Adj z (.inr DiskV.c) →
      (.inr DiskV.c : V ⊕ DiskV L) ≠ y → x ≠ z →
      (addDisk G W).Adj (.inr DiskV.c) y ∨ (addDisk G W).Adj x z := by
    intro x y z h1 h2 h3 h4 hny hxz
    cases x with
    | inl _ => exact False.elim h1
    | inr dx => cases dx with
      | m _ => exact False.elim h1
      | c => exact False.elim h1
      | n i =>
        cases z with
        | inl _ => exact False.elim h4
        | inr dz => cases dz with
          | m _ => exact False.elim h4
          | c => exact False.elim h4
          | n j =>
            have hij : i ≠ j := fun h => hxz (by rw [h])
            cases y with
            | inl _ => exact False.elim h2
            | inr dy => cases dy with
              | c => exact absurd rfl hny
              | n k => left; trivial
              | m k =>
                right
                rcases h2 with rfl | rfl <;> rcases h3 with h3' | h3'
                · exact absurd h3' hij
                · exact ⟨hij, Or.inr h3'⟩
                · exact ⟨hij, Or.inl h3'.symm⟩
                · exact absurd (add_right_cancel h3') hij
  have hcase_n : ∀ (i : Fin L) (x y z : V ⊕ DiskV L),
      (addDisk G W).Adj (.inr (DiskV.n i)) x → (addDisk G W).Adj x y →
      (addDisk G W).Adj y z → (addDisk G W).Adj z (.inr (DiskV.n i)) →
      (.inr (DiskV.n i) : V ⊕ DiskV L) ≠ y → x ≠ z →
      x ≠ .inr DiskV.c → y ≠ .inr DiskV.c → z ≠ .inr DiskV.c →
      (addDisk G W).Adj (.inr (DiskV.n i)) y ∨ (addDisk G W).Adj x z := by
    intro i x y z h1 h2 h3 h4 hny hxz hxc hyc hzc
    cases x with
    | inl _ => exact False.elim h1
    | inr dx => cases dx with
      | c => exact absurd rfl hxc
      | m a1 =>
        cases z with
        | inl _ => exact False.elim h4
        | inr dz => cases dz with
          | c => exact absurd rfl hzc
          | m a2 =>
            -- Both x = m a1 and z = m a2 are neighbors of n i, so {a1, a2} = {i, i + 1}, hence adjacent!
            right
            have ha12 : a1 ≠ a2 := fun h => hxz (by rw [h])
            rcases h1 with ha1 | ha1 <;> rcases h4 with ha2 | ha2
            · exact absurd (ha1.trans ha2.symm) ha12
            · exact ⟨ha12, Or.inl (ha2.trans (congrArg (· + 1) ha1.symm))⟩
            · exact ⟨ha12, Or.inr (ha1.trans (congrArg (· + 1) ha2.symm))⟩
            · exact absurd (ha1.trans ha2.symm) ha12
          | n j =>
            -- x = m a1 (a1 ∈ {i, i+1}), z = n j (j = i+1 or i = j+1)
            rcases h1 with ha1 | ha1
            · subst a1
              rcases h4.symm.2 with rfl | h4'
              · cases y with
                | inl _ => exact False.elim h3
                | inr dy => cases dy with
                  | c => exact absurd rfl hyc
                  | m k =>
                    rcases h3 with hk | hk
                    · subst k; left; exact Or.inr rfl
                    · subst k; exfalso
                      rcases h2.2 with h2' | h2'
                      · exact hLne1 i (add_right_cancel h2').symm
                      · exact hLne3 i (h2'.trans (fin_add_three i))
                  | n k =>
                    rcases h2 with h2' | h2'
                    · subst k; exact absurd rfl hny
                    · exfalso
                      rcases h3.symm.2 with h3' | h3'
                      · exact hLne3 i (h2'.trans (congrArg (· + 1) h3' |>.trans (fin_add_three i)))
                      · exact hLne1 i (h2'.trans h3'.symm)
              · right; exact Or.inr h4'
            · subst a1
              rcases h4.symm.2 with rfl | h4'
              · right; exact Or.inl rfl
              · subst h4'
                cases y with
                | inl _ => exact False.elim h3
                | inr dy => cases dy with
                  | c => exact absurd rfl hyc
                  | m k =>
                    rcases h3 with hk | hk
                    · subst k; exfalso
                      rcases h2.2 with h2' | h2'
                      · exact hLne3 j (h2'.trans (fin_add_three j))
                      · exact hLne1 j (add_right_cancel h2'.symm)
                    · subst k; left; exact Or.inl rfl
                  | n k =>
                    rcases h2 with h2' | h2'
                    · exfalso
                      rcases h3.symm.2 with h3' | h3'
                      · exact hLne1 (j + 1) (h3'.symm.trans h2'.symm)
                      · exact hLne3 j (h3'.trans (congrArg (· + 1) h2'.symm |>.trans (fin_add_three j)))
                    · have hk : k = j + 1 := add_right_cancel h2'.symm
                      subst hk; exact absurd rfl hny
      | n j =>
        cases z with
        | inl _ => exact False.elim h4
        | inr dz => cases dz with
          | c => exact absurd rfl hzc
          | m a2 =>
            rcases h4 with ha2 | ha2
            · subst a2
              rcases h1.2 with rfl | h1'
              · cases y with
                | inl _ => exact False.elim h2
                | inr dy => cases dy with
                  | c => exact absurd rfl hyc
                  | m k =>
                    rcases h2 with hk | hk
                    · subst k; left; exact Or.inr rfl
                    · subst k; exfalso
                      rcases h3.2 with h3' | h3'
                      · exact hLne3 i (h3'.trans (fin_add_three i))
                      · exact hLne1 i (add_right_cancel h3').symm
                  | n k =>
                    rcases h3 with h3' | h3'
                    · subst k; exact absurd rfl hny
                    · exfalso
                      rcases h2.2 with h2' | h2'
                      · exact hLne3 i (h3'.trans (congrArg (· + 1) h2' |>.trans (fin_add_three i)))
                      · exact hLne1 i (h3'.trans h2'.symm)
              · right; exact Or.inr h1'
            · subst a2
              rcases h1.2 with rfl | h1'
              · right; exact Or.inl rfl
              · subst h1'
                cases y with
                | inl _ => exact False.elim h2
                | inr dy => cases dy with
                  | c => exact absurd rfl hyc
                  | m k =>
                    rcases h2 with hk | hk
                    · subst k; exfalso
                      rcases h3.2 with h3' | h3'
                      · exact hLne1 j (add_right_cancel h3'.symm)
                      · exact hLne3 j (h3'.trans (fin_add_three j))
                    · subst k; left; exact Or.inl rfl
                  | n k =>
                    rcases h3 with h3' | h3'
                    · exfalso
                      rcases h2.2 with h2' | h2'
                      · exact hLne1 (j + 1) (h2'.symm.trans h3'.symm)
                      · exact hLne3 j (h2'.trans (congrArg (· + 1) h3'.symm |>.trans (fin_add_three j)))
                    · have hk : k = j + 1 := add_right_cancel h3'.symm
                      subst hk; exact absurd rfl hny
          | n j2 =>
            exfalso
            have hjj : j ≠ j2 := fun h => hxz (by rw [h])
            cases y with
            | inl _ => exact False.elim h2
            | inr dy => cases dy with
              | c => exact absurd rfl hyc
              | m k =>
                rcases h1.2 with rfl | h1' <;> rcases h4.symm.2 with rfl | h4'
                · exact hjj rfl
                · subst h4'
                  rcases h2 with hk | hk <;> rcases h3 with h3' | h3'
                  · subst k; exact hLne2 j2 (h3'.symm.trans (fin_add_two j2))
                  · subst k; exact hLne1 (j2 + 1) h3'.symm
                  · subst k; exact hLne3 j2 (h3'.symm.trans (fin_add_three j2))
                  · subst k; exact hLne2 j2 ((add_right_cancel h3'.symm).trans (fin_add_two j2))
                · subst h1'
                  rcases h3 with hk | hk <;> rcases h2 with h2' | h2'
                  · subst k; exact hLne2 j (h2'.symm.trans (fin_add_two j))
                  · subst k; exact hLne1 (j + 1) h2'.symm
                  · subst k; exact hLne3 j (h2'.symm.trans (fin_add_three j))
                  · subst k; exact hLne2 j ((add_right_cancel h2'.symm).trans (fin_add_two j))
                · exact hjj (add_right_cancel (h1'.symm.trans h4'))
              | n k =>
                rcases h1.2 with rfl | h1' <;> rcases h4.symm.2 with rfl | h4'
                · exact hjj rfl
                · subst h4'
                  rcases h2.2 with hk | h2' <;> rcases h3.2 with h3' | h3'
                  · subst k; exact hLne4 j2 (h3'.trans (fin_add_four j2))
                  · subst k; exact hLne2 j2 ((add_right_cancel h3'.symm).trans (fin_add_two j2))
                  · have hk : k = j2 + 1 := add_right_cancel h2'.symm
                    subst hk; exact hny rfl
                  · have hk : k = j2 + 1 := add_right_cancel h2'.symm
                    subst hk; exact hny rfl
                · subst h1'
                  rcases h3.symm.2 with hk | h3' <;> rcases h2.symm.2 with h2' | h2'
                  · subst k; exact hLne4 j (h2'.trans (fin_add_four j))
                  · subst k; exact hLne2 j ((add_right_cancel h2'.symm).trans (fin_add_two j))
                  · have hk : k = j + 1 := add_right_cancel h3'.symm
                    subst hk; exact hny rfl
                  · have hk : k = j + 1 := add_right_cancel h3'.symm
                    subst hk; exact hny rfl
                · exact hjj (add_right_cancel (h1'.symm.trans h4'))
  have hcase_m : ∀ (i : Fin L) (x y z : V ⊕ DiskV L),
      (addDisk G W).Adj (.inr (DiskV.m i)) x → (addDisk G W).Adj x y →
      (addDisk G W).Adj y z → (addDisk G W).Adj z (.inr (DiskV.m i)) →
      (.inr (DiskV.m i) : V ⊕ DiskV L) ≠ y → x ≠ z →
      (∀ q, x ≠ .inr (DiskV.n q) ∧ y ≠ .inr (DiskV.n q) ∧ z ≠ .inr (DiskV.n q)) →
      x ≠ .inr DiskV.c → y ≠ .inr DiskV.c → z ≠ .inr DiskV.c →
      (addDisk G W).Adj (.inr (DiskV.m i)) y ∨ (addDisk G W).Adj x z := by
    intro i x y z h1 h2 h3 h4 hny hxz hnn hxc hyc hzc
    cases x with
    | inl u =>
      cases z with
      | inl v =>
        right
        have huv : u ≠ v := fun h => hxz (by rw [h])
        rcases h1 with rfl | rfl <;> rcases h4 with h4' | h4'
        · exact absurd h4'.symm huv
        · rw [h4']; exact hW.hadj i
        · rw [h4']; exact (hW.hadj i).symm
        · exact absurd h4'.symm huv
      | inr dz => cases dz with
        | c => exact absurd rfl hzc
        | n q => exact absurd rfl (hnn q).2.2
        | m j =>
          rcases h1 with hu | hu
          · subst u
            rcases h4.symm.2 with rfl | h4'
            · cases y with
              | inl v =>
                rcases h3 with hv | hv
                · subst v; left; exact Or.inr rfl
                · subst v; rw [fin_add_two] at h2; exact absurd h2 (hW.hno2 i).2
              | inr dy => cases dy with
                | c => exact absurd rfl hyc
                | n q => exact absurd rfl (hnn q).2.1
                | m k =>
                  rcases h3.symm.2 with hk | h3'
                  · subst k; rcases h2 with h2' | h2'
                    · rw [fin_add_two] at h2'; exact absurd h2' (hW.hno2 i).1
                    · rw [fin_add_three] at h2'; exact absurd h2' (hW.hno3 i)
                  · have hk : k = i := add_right_cancel h3'.symm
                    subst hk; exact absurd rfl hny
            · right; exact Or.inr (congrArg W h4')
          · subst u
            rcases h4.symm.2 with rfl | h4'
            · right; exact Or.inl rfl
            · subst h4'
              cases y with
              | inl v =>
                rcases h3 with hv | hv
                · subst v; rw [fin_add_two] at h2; exact absurd h2.symm (hW.hno2 j).2
                · subst v; left; exact Or.inl rfl
              | inr dy => cases dy with
                | c => exact absurd rfl hyc
                | n q => exact absurd rfl (hnn q).2.1
                | m k =>
                  rcases h3.symm.2 with hk | h3'
                  · subst k; exact absurd rfl hny
                  · rcases h2 with h2' | h2'
                    · exfalso; rw [h3', fin_add_three] at h2'; exact hW.hno3 k h2'.symm
                    · exfalso; rw [h3', fin_add_two (k + 1)] at h2'; exact (hW.hno2 (k + 1)).1 h2'.symm
    | inr dx => cases dx with
      | c => exact absurd rfl hxc
      | n q => exact absurd rfl (hnn q).1
      | m j =>
        cases z with
        | inl v =>
          rcases h4 with hv | hv
          · subst v
            rcases h1.2 with rfl | h1'
            · cases y with
              | inl u =>
                rcases h2 with hu | hu
                · subst u; left; exact Or.inr rfl
                · subst u; rw [fin_add_two] at h3; exact absurd h3.symm (hW.hno2 i).2
              | inr dy => cases dy with
                | c => exact absurd rfl hyc
                | n q => exact absurd rfl (hnn q).2.1
                | m k =>
                  rcases h2.2 with hk | h2'
                  · subst k; rcases h3 with h3' | h3'
                    · rw [fin_add_two] at h3'; exact absurd h3' (hW.hno2 i).1
                    · rw [fin_add_three] at h3'; exact absurd h3' (hW.hno3 i)
                  · have hk : k = i := add_right_cancel h2'.symm
                    subst hk; exact absurd rfl hny
            · right; exact Or.inr (congrArg W h1')
          · subst v
            rcases h1.2 with rfl | h1'
            · right; exact Or.inl rfl
            · subst h1'
              cases y with
              | inl u =>
                rcases h2 with hu | hu
                · subst u; rw [fin_add_two] at h3; exact absurd h3 (hW.hno2 j).2
                · subst u; left; exact Or.inl rfl
              | inr dy => cases dy with
                | c => exact absurd rfl hyc
                | n q => exact absurd rfl (hnn q).2.1
                | m k =>
                  rcases h2.2 with hk | h2'
                  · subst k; exact absurd rfl hny
                  · rcases h3 with h3' | h3'
                    · exfalso; rw [h2', fin_add_three] at h3'; exact hW.hno3 k h3'.symm
                    · exfalso; rw [h2', fin_add_two (k + 1)] at h3'; exact (hW.hno2 (k + 1)).1 h3'.symm
        | inr dz => cases dz with
          | c => exact absurd rfl hzc
          | n q => exact absurd rfl (hnn q).2.2
          | m j2 =>
            exfalso
            have hjj : j ≠ j2 := fun h => hxz (by rw [h])
            cases y with
            | inl v =>
              rcases h1.2 with rfl | h1' <;> rcases h4.symm.2 with rfl | h4'
              · exact hjj rfl
              · subst h4'
                rcases h2 with hv | hv <;> rcases h3 with h3' | h3'
                · subst v; rw [fin_add_two] at h3'; exact (hW.hno2 j2).1 h3'.symm
                · subst v; exact (hW.hadj (j2 + 1)).ne h3'.symm
                · subst v; rw [fin_add_three] at h3'; exact hW.hno3 j2 h3'.symm
                · subst v; rw [fin_add_two (j2 + 1)] at h3'; exact (hW.hno2 (j2 + 1)).1 h3'.symm
              · subst h1'
                rcases h3 with hv | hv <;> rcases h2 with h2' | h2'
                · subst v; rw [fin_add_two] at h2'; exact (hW.hno2 j).1 h2'.symm
                · subst v; exact (hW.hadj (j + 1)).ne h2'.symm
                · subst v; rw [fin_add_three] at h2'; exact hW.hno3 j h2'.symm
                · subst v; rw [fin_add_two (j + 1)] at h2'; exact (hW.hno2 (j + 1)).1 h2'.symm
              · exact hjj (add_right_cancel (h1'.symm.trans h4'))
            | inr dy => cases dy with
              | c => exact absurd rfl hyc
              | n q => exact absurd rfl (hnn q).2.1
              | m k =>
                rcases h1.2 with rfl | h1' <;> rcases h4.symm.2 with rfl | h4'
                · exact hjj rfl
                · subst h4'
                  rcases h2.2 with hk | h2' <;> rcases h3.2 with h3' | h3'
                  · subst k; exact hLne4 j2 (h3'.trans (fin_add_four j2))
                  · subst k; exact hLne2 j2 ((add_right_cancel h3'.symm).trans (fin_add_two j2))
                  · have hk : k = j2 + 1 := add_right_cancel h2'.symm
                    subst hk; exact hny rfl
                  · have hk : k = j2 + 1 := add_right_cancel h2'.symm
                    subst hk; exact hny rfl
                · subst h1'
                  rcases h3.symm.2 with hk | h3' <;> rcases h2.symm.2 with h2' | h2'
                  · subst k; exact hLne4 j (h2'.trans (fin_add_four j))
                  · subst k; exact hLne2 j ((add_right_cancel h2'.symm).trans (fin_add_two j))
                  · have hk : k = j + 1 := add_right_cancel h3'.symm
                    subst hk; exact hny rfl
                  · have hk : k = j + 1 := add_right_cancel h3'.symm
                    subst hk; exact hny rfl
                · exact hjj (add_right_cancel (h1'.symm.trans h4'))
  -- Dispatch on which vertices are c, n _, m _, or inl!
  by_cases ha_c : a = .inr DiskV.c
  · subst ha_c; rcases hcase_c b c d hab hbc hcd hda hac hbd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hb_c : b = .inr DiskV.c
  · subst hb_c; rcases hcase_c c d a hbc hcd hda hab hbd hac.symm with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
  by_cases hc_c : c = .inr DiskV.c
  · subst hc_c; rcases hcase_c d a b hcd hda hab hbc hac.symm hbd.symm with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
  by_cases hd_c : d = .inr DiskV.c
  · subst hd_c; rcases hcase_c a b c hda hab hbc hcd hbd.symm hac with h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h
  by_cases ha_n : ∃ i, a = .inr (DiskV.n i)
  · obtain ⟨i, rfl⟩ := ha_n
    rcases hcase_n i b c d hab hbc hcd hda hac hbd hb_c hc_c hd_c with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hb_n : ∃ i, b = .inr (DiskV.n i)
  · obtain ⟨i, rfl⟩ := hb_n
    rcases hcase_n i c d a hbc hcd hda hab hbd hac.symm hc_c hd_c ha_c with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
  by_cases hc_n : ∃ i, c = .inr (DiskV.n i)
  · obtain ⟨i, rfl⟩ := hc_n
    rcases hcase_n i d a b hcd hda hab hbc hac.symm hbd.symm hd_c ha_c hb_c with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
  by_cases hd_n : ∃ i, d = .inr (DiskV.n i)
  · obtain ⟨i, rfl⟩ := hd_n
    rcases hcase_n i a b c hda hab hbc hcd hbd.symm hac ha_c hb_c hc_c with h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h
  push_neg at ha_n hb_n hc_n hd_n
  by_cases ha_m : ∃ i, a = .inr (DiskV.m i)
  · obtain ⟨i, rfl⟩ := ha_m
    rcases hcase_m i b c d hab hbc hcd hda hac hbd (fun q => ⟨hb_n q, hc_n q, hd_n q⟩) hb_c hc_c hd_c with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hb_m : ∃ i, b = .inr (DiskV.m i)
  · obtain ⟨i, rfl⟩ := hb_m
    rcases hcase_m i c d a hbc hcd hda hab hbd hac.symm (fun q => ⟨hc_n q, hd_n q, ha_n q⟩) hc_c hd_c ha_c with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
  by_cases hc_m : ∃ i, c = .inr (DiskV.m i)
  · obtain ⟨i, rfl⟩ := hc_m
    rcases hcase_m i d a b hcd hda hab hbc hac.symm hbd.symm (fun q => ⟨hd_n q, ha_n q, hb_n q⟩) hd_c ha_c hb_c with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
  by_cases hd_m : ∃ i, d = .inr (DiskV.m i)
  · obtain ⟨i, rfl⟩ := hd_m
    rcases hcase_m i a b c hda hab hbc hcd hbd.symm hac (fun q => ⟨ha_n q, hb_n q, hc_n q⟩) ha_c hb_c hc_c with h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h
  push_neg at ha_m hb_m hc_m hd_m
  -- All four vertices must be `inl`!
  cases a with
  | inr da => cases da with | m i => exact absurd rfl (ha_m i) | n i => exact absurd rfl (ha_n i) | c => exact absurd rfl ha_c
  | inl a' => cases b with
    | inr db => cases db with | m i => exact absurd rfl (hb_m i) | n i => exact absurd rfl (hb_n i) | c => exact absurd rfl hb_c
    | inl b' => cases c with
      | inr dc => cases dc with | m i => exact absurd rfl (hc_m i) | n i => exact absurd rfl (hc_n i) | c => exact absurd rfl hc_c
      | inl c' => cases d with
        | inr dd => cases dd with | m i => exact absurd rfl (hd_m i) | n i => exact absurd rfl (hd_n i) | c => exact absurd rfl hd_c
        | inl d' => exact Or.inr (Or.inr ⟨a', b', c', d', rfl, rfl, rfl, rfl⟩)

/-- Prefix product of edge permutations along a closed walk `W : Fin L → V`. -/
def walkPrefix {V : Type} {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m)
    {L : ℕ} [NeZero L] (W : Fin L → V) : ℕ → Equiv.Perm (Fin m)
  | 0 => 1
  | r + 1 => P.π (W ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩)
                 (W ⟨(r + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) * walkPrefix P W r

def walkHol {V : Type} {G : SimpleGraph V} {m : ℕ} (P : PermAssign G m)
    {L : ℕ} [NeZero L] (W : Fin L → V) : Equiv.Perm (Fin m) :=
  walkPrefix P W L

/-- Restrict a `PermAssign` on `addDisk G W` back to `G`. -/
def restrictDisk {V : Type} {G : SimpleGraph V} {L : ℕ} [NeZero L] {W : Fin L → V} {m : ℕ}
    (P : PermAssign (addDisk G W) m) : PermAssign G m where
  π u v := P.π (.inl u) (.inl v)
  symm u v huv := P.symm (.inl u) (.inl v) huv

/-- If every triangle of `addDisk G W` is canonical, then `walkHol` around `W` equals `1`! -/
lemma addDisk_canon_walkHol {V : Type} {G : SimpleGraph V} {L : ℕ} [NeZero L] {W : Fin L → V}
    (hW : GoodWalk G W) {m : ℕ} (P : PermAssign (addDisk G W) m)
    (hcanon : ∀ x y z, (addDisk G W).Adj x y → (addDisk G W).Adj y z → (addDisk G W).Adj z x →
      triHol P x y z = 1) :
    walkHol (restrictDisk P) W = 1 := by
  have hL := hW.hL
  have hLne1 := fin_add_one_ne hL
  -- Define gauge α i := P.π (n i) c * P.π (m i) (n i) * P.π (inl (W i)) (m i)
  let α : Fin L → Equiv.Perm (Fin m) := fun i =>
    P.π (.inr (.n i)) (.inr .c) * P.π (.inr (.m i)) (.inr (.n i)) * P.π (.inl (W i)) (.inr (.m i))
  have hstep : ∀ i : Fin L,
      P.π (.inl (W i)) (.inl (W (i + 1))) = (α (i + 1))⁻¹ * α i := by
    intro i
    have ht1 : triHol P (.inl (W i)) (.inl (W (i + 1))) (.inr (.m i)) = 1 :=
      hcanon _ _ _ (hW.hadj i) (Or.inr rfl) (Or.inl rfl)
    have ht2 : triHol P (.inl (W (i + 1))) (.inr (.m i)) (.inr (.m (i + 1))) = 1 :=
      hcanon _ _ _ (Or.inr rfl) ⟨hLne1 i, Or.inl rfl⟩ (Or.inl rfl)
    have ht3 : triHol P (.inr (.m i)) (.inr (.m (i + 1))) (.inr (.n i)) = 1 :=
      hcanon _ _ _ ⟨hLne1 i, Or.inl rfl⟩ (Or.inr rfl) (Or.inl rfl)
    have ht4 : triHol P (.inr (.m (i + 1))) (.inr (.n i)) (.inr (.n (i + 1))) = 1 :=
      hcanon _ _ _ (Or.inr rfl) ⟨hLne1 i, Or.inl rfl⟩ (Or.inl rfl)
    have ht5 : triHol P (.inr (.n i)) (.inr (.n (i + 1))) (.inr .c) = 1 :=
      hcanon _ _ _ ⟨hLne1 i, Or.inl rfl⟩ trivial trivial
    unfold triHol at ht1 ht2 ht3 ht4 ht5
    have s1 : P.π (.inl (W (i + 1))) (.inr (.m i)) = (P.π (.inr (.m i)) (.inl (W (i + 1))))⁻¹ :=
      P.symm _ _ (Or.inr rfl)
    have s2 : P.π (.inr (.m (i + 1))) (.inl (W (i + 1))) = (P.π (.inl (W (i + 1))) (.inr (.m (i + 1))))⁻¹ :=
      P.symm _ _ (Or.inl rfl)
    have s3 : P.π (.inr (.m i)) (.inl (W i)) = (P.π (.inl (W i)) (.inr (.m i)))⁻¹ :=
      P.symm _ _ (Or.inl rfl)
    have s4 : P.π (.inr (.m (i + 1))) (.inr (.n i)) = (P.π (.inr (.n i)) (.inr (.m (i + 1))))⁻¹ :=
      P.symm _ _ (Or.inr rfl)
    have s5 : P.π (.inr (.n i)) (.inr (.m i)) = (P.π (.inr (.m i)) (.inr (.n i)))⁻¹ :=
      P.symm _ _ (Or.inl rfl)
    have s6 : P.π (.inr (.n (i + 1))) (.inr (.m (i + 1))) = (P.π (.inr (.m (i + 1))) (.inr (.n (i + 1))))⁻¹ :=
      P.symm _ _ (Or.inl rfl)
    have s7 : P.π (.inr .c) (.inr (.n i)) = (P.π (.inr (.n i)) (.inr .c))⁻¹ :=
      P.symm _ _ trivial
    have e1 : P.π (.inl (W i)) (.inl (W (i + 1))) =
        (P.π (.inl (W (i + 1))) (.inr (.m i)))⁻¹ * P.π (.inl (W i)) (.inr (.m i)) := by
      rw [s3] at ht1
      calc P.π (.inl (W i)) (.inl (W (i + 1)))
          = (P.π (.inl (W (i + 1))) (.inr (.m i)))⁻¹ * P.π (.inl (W i)) (.inr (.m i)) *
            ((P.π (.inl (W i)) (.inr (.m i)))⁻¹ * P.π (.inl (W (i + 1))) (.inr (.m i)) *
             P.π (.inl (W i)) (.inl (W (i + 1)))) := by group
        _ = (P.π (.inl (W (i + 1))) (.inr (.m i)))⁻¹ * P.π (.inl (W i)) (.inr (.m i)) := by
            rw [ht1, mul_one]
    have e2 : (P.π (.inl (W (i + 1))) (.inr (.m i)))⁻¹ =
        (P.π (.inl (W (i + 1))) (.inr (.m (i + 1))))⁻¹ * P.π (.inr (.m i)) (.inr (.m (i + 1))) := by
      rw [s2] at ht2
      calc (P.π (.inl (W (i + 1))) (.inr (.m i)))⁻¹
          = ((P.π (.inl (W (i + 1))) (.inr (.m (i + 1))))⁻¹ *
             P.π (.inr (.m i)) (.inr (.m (i + 1))) * P.π (.inl (W (i + 1))) (.inr (.m i))) *
            (P.π (.inl (W (i + 1))) (.inr (.m i)))⁻¹ := by rw [ht2, one_mul]
        _ = (P.π (.inl (W (i + 1))) (.inr (.m (i + 1))))⁻¹ * P.π (.inr (.m i)) (.inr (.m (i + 1))) := by group
    have e3 : P.π (.inr (.m i)) (.inr (.m (i + 1))) =
        (P.π (.inr (.m (i + 1))) (.inr (.n i)))⁻¹ * P.π (.inr (.m i)) (.inr (.n i)) := by
      rw [s5] at ht3
      calc P.π (.inr (.m i)) (.inr (.m (i + 1)))
          = (P.π (.inr (.m (i + 1))) (.inr (.n i)))⁻¹ * P.π (.inr (.m i)) (.inr (.n i)) *
            ((P.π (.inr (.m i)) (.inr (.n i)))⁻¹ * P.π (.inr (.m (i + 1))) (.inr (.n i)) *
             P.π (.inr (.m i)) (.inr (.m (i + 1)))) := by group
        _ = (P.π (.inr (.m (i + 1))) (.inr (.n i)))⁻¹ * P.π (.inr (.m i)) (.inr (.n i)) := by rw [ht3, mul_one]
    have e4 : (P.π (.inr (.m (i + 1))) (.inr (.n i)))⁻¹ =
        (P.π (.inr (.m (i + 1))) (.inr (.n (i + 1))))⁻¹ * P.π (.inr (.n i)) (.inr (.n (i + 1))) := by
      rw [s6] at ht4
      calc (P.π (.inr (.m (i + 1))) (.inr (.n i)))⁻¹
          = ((P.π (.inr (.m (i + 1))) (.inr (.n (i + 1))))⁻¹ *
             P.π (.inr (.n i)) (.inr (.n (i + 1))) * P.π (.inr (.m (i + 1))) (.inr (.n i))) *
            (P.π (.inr (.m (i + 1))) (.inr (.n i)))⁻¹ := by rw [ht4, one_mul]
        _ = (P.π (.inr (.m (i + 1))) (.inr (.n (i + 1))))⁻¹ * P.π (.inr (.n i)) (.inr (.n (i + 1))) := by group
    have e5 : P.π (.inr (.n i)) (.inr (.n (i + 1))) =
        (P.π (.inr (.n (i + 1))) (.inr .c))⁻¹ * P.π (.inr (.n i)) (.inr .c) := by
      rw [s7] at ht5
      calc P.π (.inr (.n i)) (.inr (.n (i + 1)))
          = (P.π (.inr (.n (i + 1))) (.inr .c))⁻¹ * P.π (.inr (.n i)) (.inr .c) *
            ((P.π (.inr (.n i)) (.inr .c))⁻¹ * P.π (.inr (.n (i + 1))) (.inr .c) *
             P.π (.inr (.n i)) (.inr (.n (i + 1)))) := by group
        _ = (P.π (.inr (.n (i + 1))) (.inr .c))⁻¹ * P.π (.inr (.n i)) (.inr .c) := by rw [ht5, mul_one]
    rw [e1, e2, e3, e4, e5]
    simp only [α]
    group
  -- Telescoping induction on r ≤ L!
  have htel : ∀ r : ℕ, walkPrefix (restrictDisk P) W r =
      (α ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩)⁻¹ * α ⟨0, NeZero.pos L⟩ := by
    intro r
    induction r with
    | zero => simp [walkPrefix]
    | succ r ih =>
      rw [walkPrefix, ih]
      let i : Fin L := ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have hi1 : (⟨(r + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = i + 1 := by
        ext; simp [i, Fin.val_add, Nat.add_mod]
      change P.π (.inl (W i)) (.inl (W ⟨(r + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) *
          ((α i)⁻¹ * α ⟨0, NeZero.pos L⟩) =
        (α ⟨(r + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)⁻¹ * α ⟨0, NeZero.pos L⟩
      rw [hi1, hstep i]
      group
  unfold walkHol
  rw [htel L]
  simp

/-- Extend a cover `P` on `G` to `addDisk G W` so that every new triangle is canonical EXCEPT
    `(c, n (L - 1), n 0)`, which gets holonomy `walkHol P W`! -/
def extendDisk {V : Type} [DecidableEq V] {G : SimpleGraph V} {L : ℕ} [NeZero L] {W : Fin L → V}
    (hW : GoodWalk G W) {m : ℕ} (P : PermAssign G m) : PermAssign (addDisk G W) m :=
  let w : Fin L → Equiv.Perm (Fin m) := fun i => P.π (W i) (W (i + 1))
  let pref : Fin L → Equiv.Perm (Fin m) := fun i => walkPrefix P W i.val
  { π := fun x y => match x, y with
      | .inl u, .inl v => P.π u v
      | .inl u, .inr (.m i) => if u = W i then 1 else (w i)⁻¹
      | .inr (.m i), .inl u => if u = W i then 1 else w i
      | .inr (.m i), .inr (.m j) => if j = i + 1 then w i else (w j)⁻¹
      | .inr (.m i), .inr (.n j) => if i = j then 1 else (w j)⁻¹
      | .inr (.n j), .inr (.m i) => if i = j then 1 else w j
      | .inr (.n i), .inr (.n j) => if j = i + 1 then w i else (w j)⁻¹
      | .inr .c, .inr (.n i) => pref i
      | .inr (.n i), .inr .c => (pref i)⁻¹
      | _, _ => 1
    symm := by
      intro x y h
      have hL := hW.hL
      have hLne2 := fin_add_two_ne hL
      cases x with
      | inl u => cases y with
        | inl v => exact P.symm u v h
        | inr d => cases d with
          | m i =>
            by_cases hu : u = W i
            · simp [hu]
            · simp [hu]
          | n _ => exact False.elim h
          | c => exact False.elim h
      | inr d1 => cases y with
        | inl v => cases d1 with
          | m i =>
            by_cases hv : v = W i
            · simp [hv]
            · simp [hv]
          | n _ => exact False.elim h
          | c => exact False.elim h
        | inr d2 => cases d1 with
          | m i => cases d2 with
            | m j =>
              rcases h.2 with rfl | rfl
              · have hne : i ≠ i + 1 + 1 := fun h => hLne2 i (h.trans (fin_add_two i))
                simp [hne]
              · have hne : j ≠ j + 1 + 1 := fun h => hLne2 j (h.trans (fin_add_two j))
                simp [hne]
            | n j => by_cases hij : i = j <;> simp [hij]
            | c => exact False.elim h
          | n i => cases d2 with
            | m j => by_cases hij : j = i <;> simp [hij]
            | n j =>
              rcases h.2 with rfl | rfl
              · have hne : i ≠ i + 1 + 1 := fun h => hLne2 i (h.trans (fin_add_two i))
                simp [hne]
              · have hne : j ≠ j + 1 + 1 := fun h => hLne2 j (h.trans (fin_add_two j))
                simp [hne]
            | c => simp
          | c => cases d2 with
            | m _ => exact False.elim h
            | n _ => simp
            | c => exact False.elim h }

/-- Every triangle of `addDisk G W` under `extendDisk hW P` is either:
    - a triangle of `G` (same holonomy as in `P`),
    - canonical (`defect = 0`), or
    - the single designated triangle `{c, n (L-1), n 0}` (defect = `defect (walkHol P W)`). -/
lemma extendDisk_tri_defect {V : Type} [DecidableEq V] {G : SimpleGraph V} {L : ℕ} [NeZero L]
    {W : Fin L → V} (hW : GoodWalk G W) {m : ℕ} (P : PermAssign G m)
    {x y z : V ⊕ DiskV L}
    (hxy : (addDisk G W).Adj x y) (hyz : (addDisk G W).Adj y z) (hzx : (addDisk G W).Adj z x) :
    (∃ a b c : V, x = .inl a ∧ y = .inl b ∧ z = .inl c ∧
      defect (triHol (extendDisk hW P) x y z) = defect (triHol P a b c)) ∨
    defect (triHol (extendDisk hW P) x y z) = 0 ∨
    (({x, y, z} : Finset (V ⊕ DiskV L)) =
      {.inr DiskV.c, .inr (DiskV.n ⟨L - 1, by have := hW.hL; omega⟩),
       .inr (DiskV.n ⟨0, NeZero.pos L⟩)} ∧
      defect (triHol (extendDisk hW P) x y z) = defect (walkHol P W)) := by
  have hL := hW.hL
  have hLne1 := fin_add_one_ne hL
  have hLne2 := fin_add_two_ne hL
  have hLne3 := fin_add_three_ne hL
  have hLne_nat : L ≠ 1 := by omega
  -- Helper for a triangle containing c: must be {c, n i, n (i+1)}
  have htri_c : ∀ u v : V ⊕ DiskV L,
      (addDisk G W).Adj (.inr DiskV.c) u → (addDisk G W).Adj u v →
      (addDisk G W).Adj v (.inr DiskV.c) →
      defect (triHol (extendDisk hW P) (.inr DiskV.c) u v) = 0 ∨
      (({.inr DiskV.c, u, v} : Finset (V ⊕ DiskV L)) =
        {.inr DiskV.c, .inr (DiskV.n ⟨L - 1, by omega⟩), .inr (DiskV.n ⟨0, NeZero.pos L⟩)} ∧
        defect (triHol (extendDisk hW P) (.inr DiskV.c) u v) = defect (walkHol P W)) := by
    intro u v h1 h2 h3
    cases u with
    | inl _ => exact False.elim h1
    | inr du => cases du with
      | m _ => exact False.elim h1
      | c => exact False.elim h1
      | n i =>
        cases v with
        | inl _ => exact False.elim h3
        | inr dv => cases dv with
          | m _ => exact False.elim h3
          | c => exact False.elim h3
          | n j =>
            have hcore : ∀ a : Fin L,
                defect (triHol (extendDisk hW P) (.inr DiskV.c) (.inr (.n a)) (.inr (.n (a + 1)))) = 0 ∨
                (a = ⟨L - 1, by omega⟩ ∧
                 defect (triHol (extendDisk hW P) (.inr DiskV.c) (.inr (.n a)) (.inr (.n (a + 1)))) =
                   defect (walkHol P W)) := by
              intro a
              simp only [triHol, extendDisk, ↓reduceIte]
              by_cases ha : a.val + 1 < L
              · left
                have hval : (a + 1).val = a.val + 1 := by
                  simp [Fin.val_add, Nat.mod_eq_of_lt ha]
                have hpref : walkPrefix P W (a + 1).val = P.π (W a) (W (a + 1)) * walkPrefix P W a.val := by
                  rw [hval, walkPrefix]
                  congr 1
                  · congr 1
                    · congr 1; ext; simp [Nat.mod_eq_of_lt a.isLt]
                    · congr 1; ext; simp [hval, Nat.mod_eq_of_lt ha]
                rw [hpref]
                have hone : (P.π (W a) (W (a + 1)) * walkPrefix P W a.val)⁻¹ *
                    P.π (W a) (W (a + 1)) * walkPrefix P W a.val = 1 := by group
                rw [hone, defect_one]
              · right
                have haL : a.val = L - 1 := by have := a.isLt; omega
                have haeq : a = ⟨L - 1, by omega⟩ := Fin.ext haL
                refine ⟨haeq, ?_⟩
                have ha1 : (a + 1).val = 0 := by
                  simp [Fin.val_add, haL]
                  have : L - 1 + 1 = L := by omega
                  rw [this, Nat.mod_self]
                rw [ha1, walkPrefix, inv_one, one_mul]
                have hwh : walkHol P W = P.π (W a) (W (a + 1)) * walkPrefix P W a.val := by
                  unfold walkHol
                  have hL1 : L = a.val + 1 := by omega
                  rw [congrArg (walkPrefix P W) hL1, walkPrefix]
                  congr 1
                  congr 1
                  · congr 1; ext; simp [Nat.mod_eq_of_lt a.isLt]
                  · congr 1; ext; simp [← hL1, ha1]
                rw [← hwh]
            rcases h2.2 with rfl | rfl
            · rcases hcore i with h0 | ⟨rfl, hd⟩
              · exact Or.inl h0
              · right; refine ⟨?_, hd⟩
                have h10 : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, NeZero.pos L⟩ := by
                  apply Fin.ext
                  change (L - 1 + 1 % L) % L = 0
                  rw [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.sub_add_cancel (by omega), Nat.mod_self]
                rw [h10]
            · rw [← defect_triHol_swap (extendDisk hW P) h1 h2 h3]
              rcases hcore j with h0 | ⟨rfl, hd⟩
              · exact Or.inl h0
              · right; refine ⟨?_, hd⟩
                have h10 : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, NeZero.pos L⟩ := by
                  apply Fin.ext
                  change (L - 1 + 1 % L) % L = 0
                  rw [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.sub_add_cancel (by omega), Nat.mod_self]
                rw [h10]; ext q; simp [or_comm, or_left_comm]
  -- Helper for a triangle containing n i (and not c)
  have htri_n : ∀ (i : Fin L) (u v : V ⊕ DiskV L),
      (addDisk G W).Adj (.inr (DiskV.n i)) u → (addDisk G W).Adj u v →
      (addDisk G W).Adj v (.inr (DiskV.n i)) →
      u ≠ .inr DiskV.c → v ≠ .inr DiskV.c →
      defect (triHol (extendDisk hW P) (.inr (DiskV.n i)) u v) = 0 := by
    intro i u v h1 h2 h3 huc hvc
    cases u with
    | inl _ => exact False.elim h1
    | inr du => cases du with
      | c => exact absurd rfl huc
      | m a => cases v with
        | inl _ => exact False.elim h3
        | inr dv => cases dv with
          | c => exact absurd rfl hvc
          | m b =>
            -- {n i, m i, m (i+1)}
            have hne : a ≠ b := h2.1
            have h1' := h1
            have h3' := h3
            rcases h1 with ha | ha <;> rcases h3 with hb | hb
            · exact absurd (ha.trans hb.symm) hne
            · subst a; subst b; simp [triHol, extendDisk, hLne1 i, hLne_nat, defect_one]
            · rw [← defect_triHol_swap (extendDisk hW P) h1' h2 h3']
              subst a; subst b
              simp [triHol, extendDisk, hLne1 i, hLne_nat, defect_one]
            · exact absurd (ha.trans hb.symm) hne
          | n j =>
            rcases h1 with ha | ha
            · subst a
              rcases h3.symm.2 with rfl | h3'
              · rcases h2 with h2' | h2'
                · exact absurd h2' (hLne1 i)
                · exact absurd (h2'.trans (fin_add_two i)) (hLne2 i)
              · subst h3'
                have hne2 : j ≠ j + 1 + 1 := fun h => hLne2 j (h.trans (fin_add_two j))
                simp [triHol, extendDisk, hLne1 j, hne2, hLne_nat, defect_one]
            · subst a
              rcases h3.symm.2 with rfl | h3'
              · have hne2 : i ≠ i + 1 + 1 := fun h => hLne2 i (h.trans (fin_add_two i))
                simp [triHol, extendDisk, (hLne1 i).symm, hne2, hLne_nat, defect_one]
              · subst h3'
                rcases h2 with h2' | h2'
                · exact absurd (h2'.symm.trans (fin_add_two j)) (hLne2 j)
                · exact absurd (add_right_cancel h2') (hLne1 j).symm
      | n j => cases v with
        | inl _ => exact False.elim h3
        | inr dv => cases dv with
          | c => exact absurd rfl hvc
          | n k =>
            exfalso
            rcases h1.2 with rfl | h1' <;> rcases h3.symm.2 with rfl | h3'
            · exact h2.1 rfl
            · subst h3'
              rcases h2.2 with h2' | h2'
              · exact hLne3 k (h2'.trans (fin_add_three k))
              · exact hLne1 (k + 1) h2'.symm
            · subst h1'
              rcases h2.2 with h2' | h2'
              · exact hLne1 (j + 1) h2'.symm
              · exact hLne3 j (h2'.trans (fin_add_three j))
            · exact h2.1 (add_right_cancel (h1'.symm.trans h3'))
          | m b =>
            rw [← defect_triHol_swap (extendDisk hW P) h1 h2 h3]
            rcases h3 with hb | hb
            · subst b
              rcases h1.2 with rfl | h1'
              · rcases h2 with h2' | h2'
                · exact absurd h2' (hLne1 i)
                · exact absurd (h2'.trans (fin_add_two i)) (hLne2 i)
              · subst h1'
                have hne2 : j ≠ j + 1 + 1 := fun h => hLne2 j (h.trans (fin_add_two j))
                simp [triHol, extendDisk, hLne1 j, hne2, hLne_nat, defect_one]
            · subst b
              rcases h1.2 with rfl | h1'
              · have hne2 : i ≠ i + 1 + 1 := fun h => hLne2 i (h.trans (fin_add_two i))
                simp [triHol, extendDisk, (hLne1 i).symm, hne2, hLne_nat, defect_one]
              · subst h1'
                rcases h2 with h2' | h2'
                · exact absurd (h2'.symm.trans (fin_add_two j)) (hLne2 j)
                · exact absurd (add_right_cancel h2') (hLne1 j).symm
  -- Helper for a triangle containing m i (and no c, no n _)
  have htri_m : ∀ (i : Fin L) (u v : V ⊕ DiskV L),
      (addDisk G W).Adj (.inr (DiskV.m i)) u → (addDisk G W).Adj u v →
      (addDisk G W).Adj v (.inr (DiskV.m i)) →
      u ≠ .inr DiskV.c → v ≠ .inr DiskV.c →
      (∀ q, u ≠ .inr (DiskV.n q) ∧ v ≠ .inr (DiskV.n q)) →
      defect (triHol (extendDisk hW P) (.inr (DiskV.m i)) u v) = 0 := by
    intro i u v h1 h2 h3 huc hvc hnn
    cases u with
    | inl a => cases v with
      | inl b =>
        -- {m i, inl (W i), inl (W (i+1))}
        have hab : a ≠ b := fun h => h2.ne (congrArg Sum.inl h)
        have hWi : W i ≠ W (i + 1) := (hW.hadj i).ne
        have h1' := h1
        have h3' := h3
        rcases h1 with ha | ha <;> rcases h3 with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · subst a; subst b; simp [triHol, extendDisk, hWi.symm, defect_one]
        · rw [← defect_triHol_swap (extendDisk hW P) h1' h2 h3']
          subst a; subst b
          simp [triHol, extendDisk, hWi.symm, defect_one]
        · exact absurd (ha.trans hb.symm) hab
      | inr dv => cases dv with
        | c => exact absurd rfl hvc
        | n q => exact absurd rfl (hnn q).2
        | m j =>
          have hWi : W i ≠ W (i + 1) := (hW.hadj i).ne
          rcases h1 with ha | ha
          · subst a
            rcases h3.symm.2 with rfl | h3'
            · rcases h2 with h2' | h2'
              · exact absurd h2' hWi
              · rw [fin_add_two] at h2'; exact absurd h2' (hW.hno2 i).1
            · subst h3'
              have hWj : W j ≠ W (j + 1) := (hW.hadj j).ne
              have hne2 : j ≠ j + 1 + 1 := fun h => hLne2 j (h.trans (fin_add_two j))
              simp [triHol, extendDisk, hWj.symm, hne2, hLne_nat, defect_one]
          · subst a
            rcases h3.symm.2 with rfl | h3'
            · have hne2 : i ≠ i + 1 + 1 := fun h => hLne2 i (h.trans (fin_add_two i))
              simp [triHol, extendDisk, hWi.symm, hne2, hLne_nat, defect_one]
            · subst h3'
              rcases h2 with h2' | h2'
              · rw [fin_add_two] at h2'; exact absurd h2'.symm (hW.hno2 j).1
              · exact absurd h2'.symm (hW.hadj (j + 1)).ne
    | inr du => cases du with
      | c => exact absurd rfl huc
      | n q => exact absurd rfl (hnn q).1
      | m j => cases v with
        | inr dv => cases dv with
          | c => exact absurd rfl hvc
          | n q => exact absurd rfl (hnn q).2
          | m k =>
            exfalso
            rcases h1.2 with rfl | h1' <;> rcases h3.symm.2 with rfl | h3'
            · exact h2.1 rfl
            · subst h3'
              rcases h2.2 with h2' | h2'
              · exact hLne3 k (h2'.trans (fin_add_three k))
              · exact hLne1 (k + 1) h2'.symm
            · subst h1'
              rcases h2.2 with h2' | h2'
              · exact hLne1 (j + 1) h2'.symm
              · exact hLne3 j (h2'.trans (fin_add_three j))
            · exact h2.1 (add_right_cancel (h1'.symm.trans h3'))
        | inl b =>
          rw [← defect_triHol_swap (extendDisk hW P) h1 h2 h3]
          have hWi : W i ≠ W (i + 1) := (hW.hadj i).ne
          rcases h3 with hb | hb
          · subst b
            rcases h1.2 with rfl | h1'
            · rcases h2 with h2' | h2'
              · exact absurd h2' hWi
              · rw [fin_add_two] at h2'; exact absurd h2' (hW.hno2 i).1
            · subst h1'
              have hWj : W j ≠ W (j + 1) := (hW.hadj j).ne
              have hne2 : j ≠ j + 1 + 1 := fun h => hLne2 j (h.trans (fin_add_two j))
              simp [triHol, extendDisk, hWj.symm, hne2, hLne_nat, defect_one]
          · subst b
            rcases h1.2 with rfl | h1'
            · have hne2 : i ≠ i + 1 + 1 := fun h => hLne2 i (h.trans (fin_add_two i))
              simp [triHol, extendDisk, hWi.symm, hne2, hLne_nat, defect_one]
            · subst h1'
              rcases h2 with h2' | h2'
              · rw [fin_add_two] at h2'; exact absurd h2'.symm (hW.hno2 j).1
              · exact absurd h2'.symm (hW.hadj (j + 1)).ne
  -- Dispatch!
  by_cases hx_c : x = .inr DiskV.c
  · subst hx_c
    rcases htri_c y z hxy hyz hzx with h0 | ⟨hset, hd⟩
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨hset, hd⟩)
  by_cases hy_c : y = .inr DiskV.c
  · subst hy_c
    rw [← defect_triHol_cycle (extendDisk hW P) hxy]
    rcases htri_c z x hyz hzx hxy with h0 | ⟨hset, hd⟩
    · exact Or.inr (Or.inl h0)
    · refine Or.inr (Or.inr ⟨?_, hd⟩)
      rw [← hset]; ext q; simp [or_comm, or_left_comm, or_assoc]
  by_cases hz_c : z = .inr DiskV.c
  · subst hz_c
    rw [← defect_triHol_cycle (extendDisk hW P) hxy, ← defect_triHol_cycle (extendDisk hW P) hyz]
    rcases htri_c x y hzx hxy hyz with h0 | ⟨hset, hd⟩
    · exact Or.inr (Or.inl h0)
    · refine Or.inr (Or.inr ⟨?_, hd⟩)
      rw [← hset]; ext q; simp [or_comm, or_left_comm, or_assoc]
  by_cases hx_n : ∃ i, x = .inr (DiskV.n i)
  · obtain ⟨i, rfl⟩ := hx_n
    exact Or.inr (Or.inl (htri_n i y z hxy hyz hzx hy_c hz_c))
  by_cases hy_n : ∃ i, y = .inr (DiskV.n i)
  · obtain ⟨i, rfl⟩ := hy_n
    rw [← defect_triHol_cycle (extendDisk hW P) hxy]
    exact Or.inr (Or.inl (htri_n i z x hyz hzx hxy hz_c hx_c))
  by_cases hz_n : ∃ i, z = .inr (DiskV.n i)
  · obtain ⟨i, rfl⟩ := hz_n
    rw [← defect_triHol_cycle (extendDisk hW P) hxy, ← defect_triHol_cycle (extendDisk hW P) hyz]
    exact Or.inr (Or.inl (htri_n i x y hzx hxy hyz hx_c hy_c))
  push_neg at hx_n hy_n hz_n
  by_cases hx_m : ∃ i, x = .inr (DiskV.m i)
  · obtain ⟨i, rfl⟩ := hx_m
    exact Or.inr (Or.inl (htri_m i y z hxy hyz hzx hy_c hz_c (fun q => ⟨hy_n q, hz_n q⟩)))
  by_cases hy_m : ∃ i, y = .inr (DiskV.m i)
  · obtain ⟨i, rfl⟩ := hy_m
    rw [← defect_triHol_cycle (extendDisk hW P) hxy]
    exact Or.inr (Or.inl (htri_m i z x hyz hzx hxy hz_c hx_c (fun q => ⟨hz_n q, hx_n q⟩)))
  by_cases hz_m : ∃ i, z = .inr (DiskV.m i)
  · obtain ⟨i, rfl⟩ := hz_m
    rw [← defect_triHol_cycle (extendDisk hW P) hxy, ← defect_triHol_cycle (extendDisk hW P) hyz]
    exact Or.inr (Or.inl (htri_m i x y hzx hxy hyz hx_c hy_c (fun q => ⟨hx_n q, hy_n q⟩)))
  push_neg at hx_m hy_m hz_m
  cases x with
  | inr dx => cases dx with | m i => exact absurd rfl (hx_m i) | n i => exact absurd rfl (hx_n i) | c => exact absurd rfl hx_c
  | inl a => cases y with
    | inr dy => cases dy with | m i => exact absurd rfl (hy_m i) | n i => exact absurd rfl (hy_n i) | c => exact absurd rfl hy_c
    | inl b => cases z with
      | inr dz => cases dz with | m i => exact absurd rfl (hz_m i) | n i => exact absurd rfl (hz_n i) | c => exact absurd rfl hz_c
      | inl c => exact Or.inl ⟨a, b, c, rfl, rfl, rfl, rfl⟩

/-! Generic Reinforcement of all triangles except `K` -/

abbrev NonKTri {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (K : Finset V) :=
  { t : Finset V // t.card = 3 ∧ G.IsClique (t : Set V) ∧ t ≠ K }

noncomputable instance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (K : Finset V) :
    Fintype (NonKTri G K) := by
  classical exact inferInstance

def reinforce {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (K : Finset V) :
    SimpleGraph (V ⊕ NonKTri G K) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr t => u ∈ t.1
    | .inr t, .inl u => u ∈ t.1
    | .inr _, .inr _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h => by
    cases x
    · exact G.loopless.irrefl _ h
    · exact h⟩

lemma reinforce_connected {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} (hG : G.Connected) : (reinforce G K).Connected := by
  haveI : Nonempty V := hG.nonempty
  obtain ⟨r0⟩ := hG.nonempty
  let emb : G →g reinforce G K := ⟨Sum.inl, fun h => h⟩
  have hreach : ∀ x : V ⊕ NonKTri G K, (reinforce G K).Reachable (.inl r0) x := by
    intro x
    cases x with
    | inl v =>
      obtain ⟨w⟩ := hG.preconnected r0 v
      exact ⟨w.map emb⟩
    | inr t =>
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < t.1.card by rw [t.2.1]; omega)
      obtain ⟨w⟩ := hG.preconnected r0 u
      have h1 : (reinforce G K).Reachable (.inl r0) (.inl u) := ⟨w.map emb⟩
      have hadj : (reinforce G K).Adj (.inl u) (.inr t) := hu
      exact h1.trans hadj.reachable
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

/-- Every 4-cycle in `reinforce G K` either lies in `G` or has a chord! -/
lemma reinforce_c4_chord {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} {a b c d : V ⊕ NonKTri G K}
    (hab : (reinforce G K).Adj a b) (hbc : (reinforce G K).Adj b c)
    (hcd : (reinforce G K).Adj c d) (hda : (reinforce G K).Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (reinforce G K).Adj a c ∨ (reinforce G K).Adj b d ∨
    (∃ a' b' c' d' : V, a = .inl a' ∧ b = .inl b' ∧ c = .inl c' ∧ d = .inl d') := by
  cases a with
  | inr t =>
    cases b with
    | inr _ => exact False.elim hab
    | inl u => cases d with
      | inr _ => exact False.elim hda
      | inl v =>
        right; left
        exact t.2.2.1 hab hda (fun h => hbd (by rw [h]))
  | inl a' => cases b with
    | inr t =>
      cases c with
      | inr _ => exact False.elim hbc
      | inl c' =>
        left
        exact t.2.2.1 hab hbc (fun h => hac (by rw [h]))
    | inl b' => cases c with
      | inr t =>
        cases d with
        | inr _ => exact False.elim hcd
        | inl d' =>
          right; left
          exact t.2.2.1 hbc hcd (fun h => hbd (by rw [h]))
      | inl c' => cases d with
        | inr t =>
          left
          exact t.2.2.1 hda hcd (fun h => hac (by rw [h]))
        | inl d' => exact Or.inr (Or.inr ⟨a', b', c', d', rfl, rfl, rfl, rfl⟩)

/-- Restrict a cover from `reinforce G K` to `G`. -/
def restrictReinforce {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {K : Finset V}
    {m : ℕ} (P : PermAssign (reinforce G K) m) : PermAssign G m where
  π u v := P.π (.inl u) (.inl v)
  symm u v huv := P.symm (.inl u) (.inl v) huv

/-- If some core triangle `t ≠ K` has non-zero defect, then `totalTriDefect P ≥ 4`! -/
lemma reinforce_defect_ge_four {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} {m : ℕ} (P : PermAssign (reinforce G K) m)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hneK : ({u, v, w} : Finset V) ≠ K)
    (hpos : triHol (restrictReinforce P) u v w ≠ 1) :
    4 ≤ totalTriDefect P := by
  classical
  have hcard3 : ({u, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]
    simp [huv.ne, hwu.ne.symm]
  have hcliq : G.IsClique (({u, v, w} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · exact hwu.symm
    · exact huv.symm
    · exact absurd rfl hxy
    · exact hvw
    · exact hwu
    · exact hvw.symm
    · exact absurd rfl hxy
  let t : NonKTri G K := ⟨{u, v, w}, hcard3, hcliq, hneK⟩
  let z : V ⊕ NonKTri G K := .inr t
  have hzu : (reinforce G K).Adj z (.inl u) := by simp [reinforce, z, t]
  have hzv : (reinforce G K).Adj z (.inl v) := by simp [reinforce, z, t]
  have hzw : (reinforce G K).Adj z (.inl w) := by simp [reinforce, z, t]
  have hk4 := defect_triHol_k4 P hzu hzv hzw
  have hd0 : 2 ≤ defect (triHol P (.inl u) (.inl v) (.inl w)) := defect_ne_one hpos
  let T0 : Finset (V ⊕ NonKTri G K) := {.inl u, .inl v, .inl w}
  let T1 : Finset (V ⊕ NonKTri G K) := {z, .inl u, .inl v}
  let T2 : Finset (V ⊕ NonKTri G K) := {z, .inl v, .inl w}
  let T3 : Finset (V ⊕ NonKTri G K) := {z, .inl w, .inl u}
  have hmemT : ∀ T ∈ ({T0, T1, T2, T3} : Finset (Finset (V ⊕ NonKTri G K))),
      T ∈ triangles (reinforce G K) := by
    intro T hT
    simp only [mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> rw [mem_triangles_iff]
    · refine ⟨(by rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h => hvw.ne (Sum.inl.inj h))]; simp [huv.ne, hwu.ne.symm]), ?_⟩
      intro a ha b hb hab
      simp only [T0, mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact hwu.symm
      · exact huv.symm
      · exact absurd rfl hab
      · exact hvw
      · exact hwu
      · exact hvw.symm
      · exact absurd rfl hab
    · refine ⟨(by rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h => huv.ne (Sum.inl.inj h))]; simp [z]), ?_⟩
      intro a ha b hb hab
      simp only [T1, mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hzu
      · exact hzv
      · exact hzu.symm
      · exact absurd rfl hab
      · exact huv
      · exact hzv.symm
      · exact huv.symm
      · exact absurd rfl hab
    · refine ⟨(by rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h => hvw.ne (Sum.inl.inj h))]; simp [z]), ?_⟩
      intro a ha b hb hab
      simp only [T2, mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hzv
      · exact hzw
      · exact hzv.symm
      · exact absurd rfl hab
      · exact hvw
      · exact hzw.symm
      · exact hvw.symm
      · exact absurd rfl hab
    · refine ⟨(by rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h => hwu.ne (Sum.inl.inj h))]; simp [z]), ?_⟩
      intro a ha b hb hab
      simp only [T3, mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hzw
      · exact hzu
      · exact hzw.symm
      · exact absurd rfl hab
      · exact hwu
      · exact hzu.symm
      · exact hwu.symm
      · exact absurd rfl hab
  have hne01 : T0 ≠ T1 := fun h => by
    have : z ∈ T0 := h ▸ (by simp [T1])
    simp [T0, z] at this
  have hne02 : T0 ≠ T2 := fun h => by
    have : z ∈ T0 := h ▸ (by simp [T2])
    simp [T0, z] at this
  have hne03 : T0 ≠ T3 := fun h => by
    have : z ∈ T0 := h ▸ (by simp [T3])
    simp [T0, z] at this
  have hne12 : T1 ≠ T2 := fun h => by
    have : (.inl u : V ⊕ NonKTri G K) ∈ T2 := h ▸ (by simp [T1])
    simp [T2, z, huv.ne, hwu.ne.symm] at this
  have hne13 : T1 ≠ T3 := fun h => by
    have : (.inl v : V ⊕ NonKTri G K) ∈ T3 := h ▸ (by simp [T1])
    simp [T3, z, huv.ne.symm, hvw.ne] at this
  have hne23 : T2 ≠ T3 := fun h => by
    have : (.inl v : V ⊕ NonKTri G K) ∈ T3 := h ▸ (by simp [T2])
    simp [T3, z, huv.ne.symm, hvw.ne] at this
  have hsum_le : triDefect P T0 + triDefect P T1 + triDefect P T2 + triDefect P T3 ≤ totalTriDefect P := by
    have hsub : ({T0, T1, T2, T3} : Finset (Finset (V ⊕ NonKTri G K))) ⊆ triangles (reinforce G K) := hmemT
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := triDefect P) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
        Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_insert (by simp [hne23]), Finset.sum_singleton] at hle
    unfold totalTriDefect; omega
  have huv' : (reinforce G K).Adj (.inl u) (.inl v) := huv
  have hvw' : (reinforce G K).Adj (.inl v) (.inl w) := hvw
  have hwu' : (reinforce G K).Adj (.inl w) (.inl u) := hwu
  rw [triDefect_eq P huv' hvw' hwu',
      triDefect_eq P hzu huv' hzv.symm,
      triDefect_eq P hzv hvw' hzw.symm,
      triDefect_eq P hzw hwu' hzu.symm] at hsum_le
  omega

/-- Extend a cover `P` on `G` (where every triangle `t ≠ K` is canonical!) to `reinforce G K`
    so that EVERY new triangle is canonical! -/
noncomputable def extendReinforce {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} {m : ℕ} (P : PermAssign G m) : PermAssign (reinforce G K) m := by
  classical
  let rep : NonKTri G K → V := fun t =>
    (Finset.card_pos.1 (show 0 < t.1.card by rw [t.2.1]; omega)).choose
  refine
    { π := fun x y => match x, y with
        | .inl u, .inl v => P.π u v
        | .inr t, .inl u => if u = rep t then 1 else P.π (rep t) u
        | .inl u, .inr t => if u = rep t then 1 else (P.π (rep t) u)⁻¹
        | .inr _, .inr _ => 1
      symm := by
        intro x y h
        cases x with
        | inl u => cases y with
          | inl v => exact P.symm u v h
          | inr t => by_cases hu : u = rep t <;> simp [hu]
        | inr t => cases y with
          | inl u => by_cases hu : u = rep t <;> simp [hu]
          | inr _ => exact False.elim h }

lemma extendReinforce_tri_defect {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} {m : ℕ} (P : PermAssign G m)
    (hP : ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj w u →
      ({u, v, w} : Finset V) ≠ K → triHol P u v w = 1)
    {x y z : V ⊕ NonKTri G K}
    (hxy : (reinforce G K).Adj x y) (hyz : (reinforce G K).Adj y z) (hzx : (reinforce G K).Adj z x) :
    (∃ a b c : V, x = .inl a ∧ y = .inl b ∧ z = .inl c ∧
      defect (triHol (extendReinforce P) x y z) = defect (triHol P a b c)) ∨
    defect (triHol (extendReinforce P) x y z) = 0 := by
  classical
  -- Helper when first vertex is inr t
  have hnew : ∀ (t : NonKTri G K) (u v : V ⊕ NonKTri G K),
      (reinforce G K).Adj (.inr t) u → (reinforce G K).Adj u v → (reinforce G K).Adj v (.inr t) →
      defect (triHol (extendReinforce P) (.inr t) u v) = 0 := by
    intro t u v h1 h2 h3
    cases u with
    | inr _ => exact False.elim h1
    | inl a => cases v with
      | inr _ => exact False.elim h3
      | inl b =>
        let r := (Finset.card_pos.1 (show 0 < t.1.card by rw [t.2.1]; omega)).choose
        have hr : r ∈ t.1 := (Finset.card_pos.1 (show 0 < t.1.card by rw [t.2.1]; omega)).choose_spec
        have htri : triHol (extendReinforce P) (.inr t) (.inl a) (.inl b) = 1 := by
          unfold triHol extendReinforce
          dsimp only
          change (if b = r then 1 else (P.π r b)⁻¹) * P.π a b * (if a = r then 1 else P.π r a) = 1
          by_cases ha : a = r
          · subst ha
            have hb : b ≠ r := fun h => h2.ne (congrArg Sum.inl h.symm)
            simp [hb]
          · by_cases hb : b = r
            · subst hb
              simp [ha, P.symm _ _ h2.symm]
            · simp only [ha, hb, ↓reduceIte]
              have hra : G.Adj r a := t.2.2.1 hr h1 (fun h => ha h.symm)
              have hbr : G.Adj b r := t.2.2.1 h3 hr hb
              have hab_ne : a ≠ b := fun h => h2.ne (congrArg Sum.inl h)
              have hteq : ({r, a, b} : Finset V) = t.1 := by
                apply Finset.eq_of_subset_of_card_le
                · intro q hq; simp only [mem_insert, mem_singleton] at hq
                  rcases hq with rfl | rfl | rfl
                  · exact hr
                  · exact h1
                  · exact h3
                · rw [t.2.1, Finset.card_insert_of_notMem, Finset.card_pair hab_ne]
                  simp [hra.ne, hbr.ne.symm]
              have hcanon := hP r a b hra h2 hbr (hteq.symm ▸ t.2.2.2)
              unfold triHol at hcanon
              rw [P.symm _ _ hra.symm] at *
              rw [← P.symm r b hbr.symm]
              exact hcanon
        rw [htri, defect_one]
  cases x with
  | inr t => exact Or.inr (hnew t y z hxy hyz hzx)
  | inl a => cases y with
    | inr t =>
      rw [← defect_triHol_cycle (extendReinforce P) hxy]
      exact Or.inr (hnew t z (.inl a) hyz hzx hxy)
    | inl b => cases z with
      | inr t =>
        rw [← defect_triHol_cycle (extendReinforce P) hxy, ← defect_triHol_cycle (extendReinforce P) hyz]
        exact Or.inr (hnew t (.inl a) (.inl b) hzx hxy hyz)
      | inl c => exact Or.inl ⟨a, b, c, rfl, rfl, rfl, rfl⟩

/-! Section 6: Assembling the 4-disk + Reinforced BS(2,3) counterexample graph -/

def walkR1List : List (Fin 15) := [vo, vsp, vp, vu, vsu, vo, vsq, vq, vw1, vsw]
def walkR2List : List (Fin 15) := [vo, vsp, vp, vw1, vsw, vo, vsq, vq, vu, vsu]
def walkR3List : List (Fin 15) :=
  [vo, va1, va2, va3, va4, vo, vsp, vp, vw1, vsw, vo, va4, va3, va2, va1, vo, vsu, vu, vp, vsp]
def walkR4List : List (Fin 15) :=
  [vo, vsp, vp, vu, vsu, vo, vsp, vp, vu, vsu,
   vo, vsq, vq, vu, vsu, vo, vsq, vq, vu, vsu, vo, vsq, vq, vu, vsu]

def walkR1 : Fin 10 → Fin 15 := fun i => walkR1List.get ⟨i.val, i.isLt⟩
def walkR2 : Fin 10 → Fin 15 := fun i => walkR2List.get ⟨i.val, i.isLt⟩
def walkR3 : Fin 20 → Fin 15 := fun i => walkR3List.get ⟨i.val, i.isLt⟩
def walkR4 : Fin 25 → Fin 15 := fun i => walkR4List.get ⟨i.val, i.isLt⟩

lemma goodWalkR1 : GoodWalk baseGraph walkR1 :=
  ⟨by omega, by decide, by decide, by decide⟩

lemma goodWalkR2 : GoodWalk baseGraph walkR2 :=
  ⟨by omega, by decide, by decide, by decide⟩

lemma goodWalkR3 : GoodWalk baseGraph walkR3 :=
  ⟨by omega, by decide, by decide, by decide⟩

lemma goodWalkR4 : GoodWalk baseGraph walkR4 :=
  ⟨by omega, by decide, by decide, by decide⟩

-- Four-disk core graph
abbrev V1 := Fin 15 ⊕ DiskV 10
abbrev G1 : SimpleGraph V1 := addDisk baseGraph walkR1

abbrev V2 := V1 ⊕ DiskV 10
abbrev G2 : SimpleGraph V2 := addDisk G1 (Sum.inl ∘ walkR2)

abbrev V3 := V2 ⊕ DiskV 20
abbrev G3 : SimpleGraph V3 := addDisk G2 (Sum.inl ∘ Sum.inl ∘ walkR3)

abbrev V4 := V3 ⊕ DiskV 25
abbrev G4 : SimpleGraph V4 := addDisk G3 (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ walkR4)

def embBase : Fin 15 → V4 := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl

def Kcore : Finset V4 :=
  {.inr DiskV.c, .inr (DiskV.n ⟨24, by omega⟩), .inr (DiskV.n ⟨0, by omega⟩)}

abbrev Vfinal := V4 ⊕ NonKTri G4 Kcore
abbrev Gfinal : SimpleGraph Vfinal := reinforce G4 Kcore

def decEqV1 : DecidableEq V1 := @instDecidableEqSum _ _ inferInstance inferInstance
def decEqV2 : DecidableEq V2 := @instDecidableEqSum _ _ decEqV1 inferInstance
def decEqV3 : DecidableEq V3 := @instDecidableEqSum _ _ decEqV2 inferInstance
def decEqV4 : DecidableEq V4 := @instDecidableEqSum _ _ decEqV3 inferInstance
def decEqNonKTri : DecidableEq (NonKTri G4 Kcore) :=
  @Subtype.instDecidableEq _ _ (@Finset.decidableEq _ decEqV4)
local instance : DecidableEq V4 := decEqV4
local instance : DecidableEq (NonKTri G4 Kcore) := decEqNonKTri
instance instDecEqVfinal : DecidableEq Vfinal := @instDecidableEqSum _ _ decEqV4 decEqNonKTri
noncomputable instance instFintypeSym2Vfinal : Fintype (Sym2 Vfinal) :=
  Fintype.ofFinite (Sym2 Vfinal)
noncomputable instance instDecRelGfinalAdj : DecidableRel Gfinal.Adj :=
  fun x y => Classical.propDecidable (Gfinal.Adj x y)

def embFinal : Fin 15 → Vfinal := Sum.inl ∘ embBase

def Kfinal : Finset Vfinal := Kcore.image Sum.inl

lemma Kcore_card : Kcore.card = 3 := by
  unfold Kcore
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; simp at h
  · simp

lemma Kfinal_card : Kfinal.card = 3 := by
  unfold Kfinal
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Kcore_card]

lemma Kfinal_eq_triple :
    Kfinal = {.inl (.inr DiskV.c), .inl (.inr (DiskV.n ⟨24, by omega⟩)),
      .inl (.inr (DiskV.n ⟨0, by omega⟩))} := by
  ext q
  simp only [Kfinal, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ ({.inr DiskV.c, .inr (DiskV.n ⟨24, by omega⟩), .inr (DiskV.n ⟨0, by omega⟩)} : Finset V4) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inr DiskV.c, by change _ ∈ ({.inr DiskV.c, .inr (DiskV.n ⟨24, by omega⟩), .inr (DiskV.n ⟨0, by omega⟩)} : Finset V4); simp, rfl⟩
    · exact ⟨.inr (DiskV.n ⟨24, by omega⟩), by change _ ∈ ({.inr DiskV.c, .inr (DiskV.n ⟨24, by omega⟩), .inr (DiskV.n ⟨0, by omega⟩)} : Finset V4); simp, rfl⟩
    · exact ⟨.inr (DiskV.n ⟨0, by omega⟩), by change _ ∈ ({.inr DiskV.c, .inr (DiskV.n ⟨24, by omega⟩), .inr (DiskV.n ⟨0, by omega⟩)} : Finset V4); simp, rfl⟩

lemma Gfinal_adj_emb {x y : Fin 15} (h : baseGraph.Adj x y) :
    Gfinal.Adj (embFinal x) (embFinal y) := h

lemma Kfinal_isClique : Gfinal.IsClique (Kfinal : Set Vfinal) := by
  intro x hx y hy hxy
  rw [Kfinal_eq_triple, Finset.mem_coe] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact trivial
  · exact trivial
  · exact trivial
  · exact absurd rfl hxy
  · refine ⟨by decide, Or.inl (by decide)⟩
  · exact trivial
  · refine ⟨by decide, Or.inr (by decide)⟩
  · exact absurd rfl hxy

lemma Gfinal_connected : Gfinal.Connected :=
  reinforce_connected
    (addDisk_connected
      (addDisk_connected
        (addDisk_connected
          (addDisk_connected baseGraph_connected goodWalkR1)
          (goodWalk_lift goodWalkR2))
        (goodWalk_lift (goodWalk_lift goodWalkR3)))
      (goodWalk_lift (goodWalk_lift (goodWalk_lift goodWalkR4))))

lemma Vfinal_card_ge_5 : 5 ≤ Fintype.card Vfinal := by
  have h1 : Fintype.card (Fin 15) ≤ Fintype.card Vfinal :=
    Fintype.card_le_of_injective embFinal
      (Sum.inl_injective.comp (Sum.inl_injective.comp
        (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective))))
  simp only [Fintype.card_fin] at h1
  omega

inductive EdgeTag : Type
  | tagX | tagXi | tagB | tagBi | tagA | tagAi | tag1
  deriving DecidableEq

def EdgeTag.inv : EdgeTag → EdgeTag
  | .tagX => .tagXi
  | .tagXi => .tagX
  | .tagB => .tagBi
  | .tagBi => .tagB
  | .tagA => .tagAi
  | .tagAi => .tagA
  | .tag1 => .tag1

def baseTag (x y : Fin 15) : EdgeTag :=
  if (x = vp ∧ y = vu) ∨ (x = vw1 ∧ y = vq) ∨ (x = vw2 ∧ y = vq) ∨ (x = vw3 ∧ y = vq) then .tagX
  else if (x = vu ∧ y = vp) ∨ (x = vq ∧ y = vw1) ∨ (x = vq ∧ y = vw2) ∨ (x = vq ∧ y = vw3) then .tagXi
  else if (x = vu ∧ y = vq) ∨ (x = vp ∧ y = vw1) ∨ (x = vp ∧ y = vw2) ∨ (x = vp ∧ y = vw3) then .tagB
  else if (x = vq ∧ y = vu) ∨ (x = vw1 ∧ y = vp) ∨ (x = vw2 ∧ y = vp) ∨ (x = vw3 ∧ y = vp) then .tagBi
  else if x = va4 ∧ y = vo then .tagAi
  else if x = vo ∧ y = va4 then .tagA
  else .tag1

lemma baseTag_symm : ∀ x y : Fin 15, baseTag x y = (baseTag y x).inv := by decide

/-- Updated base cover where `va4 → vo` is `(permA k)⁻¹` so `walkHol walkR3 = 1`! -/
def basePermFun' (k : ℕ) (x y : Fin 15) : Equiv.Perm (Fin (mVal k)) :=
  match baseTag x y with
  | .tagX => permX k
  | .tagXi => (permX k)⁻¹
  | .tagB => permB k
  | .tagBi => (permB k)⁻¹
  | .tagA => permA k
  | .tagAi => (permA k)⁻¹
  | .tag1 => 1

def baseAssign' (k : ℕ) : PermAssign baseGraph (mVal k) where
  π := basePermFun' k
  symm := by
    intro x y _
    unfold basePermFun'
    rw [baseTag_symm x y]
    cases baseTag y x <;> simp [EdgeTag.inv]

lemma baseAssign'_all_tri_canon (k : ℕ) {a b c : Fin 15}
    (hab : baseGraph.Adj a b) (hbc : baseGraph.Adj b c) (hca : baseGraph.Adj c a) :
    triHol (baseAssign' k) a b c = 1 := by
  have htri : ∀ x y z : Fin 15, baseGraph.Adj x y → baseGraph.Adj y z → baseGraph.Adj z x →
      ({x, y, z} : Finset (Fin 15)) = {vp, vw1, vw2} ∨
      ({x, y, z} : Finset (Fin 15)) = {vp, vw2, vw3} ∨
      ({x, y, z} : Finset (Fin 15)) = {vq, vw1, vw2} ∨
      ({x, y, z} : Finset (Fin 15)) = {vq, vw2, vw3} := by decide
  have hzero : defect (triHol (baseAssign' k) a b c) = 0 := by
    rcases htri a b c hab hbc hca with h | h | h | h
    · rw [← defect_triHol_perm (baseAssign' k) hab hbc hca h (by decide) (by decide) (by decide)]
      simp [triHol, baseAssign', basePermFun', baseTag, vp, vq, vu, vw1, vw2, vw3, vo, va4, defect_one]
    · rw [← defect_triHol_perm (baseAssign' k) hab hbc hca h (by decide) (by decide) (by decide)]
      simp [triHol, baseAssign', basePermFun', baseTag, vp, vq, vu, vw1, vw2, vw3, vo, va4, defect_one]
    · rw [← defect_triHol_perm (baseAssign' k) hab hbc hca h (by decide) (by decide) (by decide)]
      simp [triHol, baseAssign', basePermFun', baseTag, vp, vq, vu, vw1, vw2, vw3, vo, va4, defect_one]
    · rw [← defect_triHol_perm (baseAssign' k) hab hbc hca h (by decide) (by decide) (by decide)]
      simp [triHol, baseAssign', basePermFun', baseTag, vp, vq, vu, vw1, vw2, vw3, vo, va4, defect_one]
  exact (defect_eq_zero_iff _).1 hzero

/-- Explicit computation of the 4 walk holonomies under `baseAssign' k`. -/
lemma walkHol_baseAssign'_R1 (k : ℕ) : walkHol (baseAssign' k) walkR1 = 1 := by
  simp [walkHol, walkPrefix, walkR1, walkR1List, baseAssign', basePermFun', baseTag,
    vp, vq, vu, vw1, vw2, vw3, vo, vsp, vsq, vsu, vsw, va1, va2, va3, va4]

lemma walkHol_baseAssign'_R2 (k : ℕ) : walkHol (baseAssign' k) walkR2 = 1 := by
  simp [walkHol, walkPrefix, walkR2, walkR2List, baseAssign', basePermFun', baseTag,
    vp, vq, vu, vw1, vw2, vw3, vo, vsp, vsq, vsu, vsw, va1, va2, va3, va4]

lemma walkHol_baseAssign'_R3 (k : ℕ) : walkHol (baseAssign' k) walkR3 = 1 := by
  have h : walkHol (baseAssign' k) walkR3 =
      (permX k)⁻¹ * (permA k * permB k * (permA k)⁻¹) := by
    simp [walkHol, walkPrefix, walkR3, walkR3List, baseAssign', basePermFun', baseTag,
      vp, vq, vu, vw1, vw2, vw3, vo, vsp, vsq, vsu, vsw, va1, va2, va3, va4, mul_assoc]
  rw [h, permA_conj_B, inv_mul_cancel]

lemma walkHol_baseAssign'_R4 (k : ℕ) :
    walkHol (baseAssign' k) walkR4 = ((permB k) ^ 3)⁻¹ * (permX k) ^ 2 := by
  simp [walkHol, walkPrefix, walkR4, walkR4List, baseAssign', basePermFun', baseTag,
    vp, vq, vu, vw1, vw2, vw3, vo, vsp, vsq, vsu, vsw, va1, va2, va3, va4,
    pow_succ, pow_zero, mul_assoc]

/-- Our explicit cover `Pours k` on `Gfinal`! -/
noncomputable def P1ours (k : ℕ) : PermAssign G1 (mVal k) :=
  extendDisk goodWalkR1 (baseAssign' k)

noncomputable def P2ours (k : ℕ) : PermAssign G2 (mVal k) :=
  extendDisk (goodWalk_lift goodWalkR2) (P1ours k)

noncomputable def P3ours (k : ℕ) : PermAssign G3 (mVal k) :=
  extendDisk (goodWalk_lift (goodWalk_lift goodWalkR3)) (P2ours k)

noncomputable def P4ours (k : ℕ) : PermAssign G4 (mVal k) :=
  extendDisk (goodWalk_lift (goodWalk_lift (goodWalk_lift goodWalkR4))) (P3ours k)

noncomputable def Pours (k : ℕ) : PermAssign Gfinal (mVal k) :=
  extendReinforce (P4ours k)

lemma walkHol_lift1 {V : Type} [DecidableEq V] {G : SimpleGraph V} {L1 L2 : ℕ}
    [NeZero L1] [NeZero L2] {W1 : Fin L1 → V} {W2 : Fin L2 → V} (hW1 : GoodWalk G W1) {m : ℕ}
    (P : PermAssign G m) :
    walkHol (extendDisk hW1 P) (Sum.inl ∘ W2) = walkHol P W2 := by
  unfold walkHol
  suffices h : ∀ r : ℕ, walkPrefix (extendDisk hW1 P) (Sum.inl ∘ W2) r = walkPrefix P W2 r from h L2
  intro r
  induction r with
  | zero => rfl
  | succ r ih => rw [walkPrefix, ih]; rfl

lemma P4ours_tri_defect (k : ℕ) {x y z : V4}
    (hxy : G4.Adj x y) (hyz : G4.Adj y z) (hzx : G4.Adj z x) :
    (defect (triHol (P4ours k) x y z) = 0) ∨
    (({x, y, z} : Finset V4) = Kcore ∧ defect (triHol (P4ours k) x y z) = 2) := by
  unfold P4ours
  have h4 := extendDisk_tri_defect (goodWalk_lift (goodWalk_lift (goodWalk_lift goodWalkR4)))
    (P3ours k) hxy hyz hzx
  rcases h4 with ⟨x3, y3, z3, rfl, rfl, rfl, heq4⟩ | h0 | ⟨hset, hd⟩
  · rw [heq4]; unfold P3ours
    have h3 := extendDisk_tri_defect (goodWalk_lift (goodWalk_lift goodWalkR3))
      (P2ours k) hxy hyz hzx
    rcases h3 with ⟨x2, y2, z2, rfl, rfl, rfl, heq3⟩ | h0 | ⟨_, hd⟩
    · rw [heq3]; unfold P2ours
      have h2 := extendDisk_tri_defect (goodWalk_lift goodWalkR2) (P1ours k) hxy hyz hzx
      rcases h2 with ⟨x1, y1, z1, rfl, rfl, rfl, heq2⟩ | h0 | ⟨_, hd⟩
      · rw [heq2]; unfold P1ours
        have h1 := extendDisk_tri_defect goodWalkR1 (baseAssign' k) hxy hyz hzx
        rcases h1 with ⟨x0, y0, z0, rfl, rfl, rfl, heq1⟩ | h0 | ⟨_, hd⟩
        · left; rw [heq1, baseAssign'_all_tri_canon k hxy hyz hzx, defect_one]
        · left; exact h0
        · left; rw [hd, walkHol_baseAssign'_R1, defect_one]
      · left; exact h0
      · left; rw [hd, P1ours, walkHol_lift1, walkHol_baseAssign'_R2, defect_one]
    · left; exact h0
    · left; rw [hd, P2ours, walkHol_lift1, P1ours, walkHol_lift1, walkHol_baseAssign'_R3, defect_one]
  · exact Or.inl h0
  · right
    refine ⟨hset, ?_⟩
    rw [hd, P3ours, walkHol_lift1, P2ours, walkHol_lift1, P1ours, walkHol_lift1, walkHol_baseAssign'_R4]
    have hconj : defect (((permB k) ^ 3)⁻¹ * (permX k) ^ 2) =
        defect ((permX k) ^ 2 * ((permB k) ^ 3)⁻¹) := by
      have := defect_conj ((permB k) ^ 3) (((permB k) ^ 3)⁻¹ * (permX k) ^ 2)
      simpa [mul_assoc] using this.symm
    rw [hconj, defect_permX2_B3]

lemma totalTriDefect_Pours (k : ℕ) : totalTriDefect (Pours k) = 2 := by
  classical
  have hP4canon : ∀ u v w : V4, G4.Adj u v → G4.Adj v w → G4.Adj w u →
      ({u, v, w} : Finset V4) ≠ Kcore → triHol (P4ours k) u v w = 1 := by
    intro u v w huv hvw hwu hne
    rcases P4ours_tri_defect k huv hvw hwu with h0 | ⟨heq, _⟩
    · exact (defect_eq_zero_iff _).1 h0
    · exact absurd heq hne
  have hKmem : Kfinal ∈ triangles Gfinal := by
    rw [mem_triangles_iff]; exact ⟨Kfinal_card, Kfinal_isClique⟩
  unfold totalTriDefect
  rw [← Finset.add_sum_erase _ _ hKmem]
  have hother : ∑ t ∈ (triangles Gfinal).erase Kfinal, triDefect (Pours k) t = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨hneK, htT⟩ := mem_erase.1 ht
    obtain ⟨x, y, z, rfl, hxy, hyz, hzx⟩ := tri_exists_triple htT
    rw [triDefect_eq (Pours k) hxy hyz hzx]
    unfold Pours
    rcases extendReinforce_tri_defect (P4ours k) hP4canon hxy hyz hzx with
      ⟨a, b, c, rfl, rfl, rfl, heq⟩ | h0
    · change defect (triHol (P4ours k) a b c) = 0
      rcases P4ours_tri_defect k hxy hyz hzx with h0 | ⟨hKeq, _⟩
      · exact h0
      · exfalso; apply hneK
        ext q
        simp only [Kfinal, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨a, hKeq ▸ (by simp), rfl⟩
          · exact ⟨b, hKeq ▸ (by simp), rfl⟩
          · exact ⟨c, hKeq ▸ (by simp), rfl⟩
        · rintro ⟨u, hu, rfl⟩
          rw [← hKeq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> simp
    · exact h0
  rw [hother, add_zero]
  have hadj1 : Gfinal.Adj (.inl (.inr DiskV.c)) (.inl (.inr (DiskV.n ⟨24, by decide⟩))) := trivial
  have hadj2 : Gfinal.Adj (.inl (.inr (DiskV.n ⟨24, by decide⟩))) (.inl (.inr (DiskV.n ⟨0, by decide⟩))) :=
    ⟨by decide, Or.inl (by decide)⟩
  have hadj3 : Gfinal.Adj (.inl (.inr (DiskV.n ⟨0, by decide⟩))) (.inl (.inr DiskV.c)) := trivial
  rw [Kfinal_eq_triple, triDefect_eq (Pours k) hadj1 hadj2 hadj3]
  have hval : defect (triHol (P4ours k) (.inr DiskV.c) (.inr (DiskV.n ⟨24, by decide⟩))
      (.inr (DiskV.n ⟨0, by decide⟩))) = 2 := by
    have hwh : walkHol (P3ours k) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ walkR4) =
        ((permB k) ^ 3)⁻¹ * (permX k) ^ 2 := by
      rw [P3ours, walkHol_lift1, P2ours, walkHol_lift1, P1ours, walkHol_lift1, walkHol_baseAssign'_R4]
    have htri_eq : triHol (P4ours k) (.inr DiskV.c) (.inr (DiskV.n ⟨24, by decide⟩))
        (.inr (DiskV.n ⟨0, by decide⟩)) = walkHol (P3ours k) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ walkR4) := by
      unfold triHol P4ours extendDisk
      dsimp only
      have h24 : (⟨0, by decide⟩ : Fin 25) = ⟨24, by decide⟩ + 1 := by decide
      simp only [h24, ↓reduceIte]
      rw [walkPrefix, inv_one, one_mul]
      change (P3ours k).π _ _ * _ = walkPrefix (P3ours k) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ walkR4) (24 + 1)
      conv_rhs => rw [walkPrefix]
      rfl
    rw [htri_eq, hwh]
    have hconj : defect (((permB k) ^ 3)⁻¹ * (permX k) ^ 2) =
        defect ((permX k) ^ 2 * ((permB k) ^ 3)⁻¹) := by
      have := defect_conj ((permB k) ^ 3) (((permB k) ^ 3)⁻¹ * (permX k) ^ 2)
      simpa [mul_assoc] using this.symm
    rw [hconj, defect_permX2_B3]
  have htr : triHol (Pours k) (.inl (.inr DiskV.c)) (.inl (.inr (DiskV.n ⟨24, by decide⟩)))
      (.inl (.inr (DiskV.n ⟨0, by decide⟩))) =
      triHol (P4ours k) (.inr DiskV.c) (.inr (DiskV.n ⟨24, by decide⟩))
      (.inr (DiskV.n ⟨0, by decide⟩)) := rfl
  rw [htr]
  exact hval

/-- The 3 special `[x, b]` 4-cycles in `Gfinal`. -/
def specC4 (w : Fin 15) : Finset (Sym2 Vfinal) :=
  {s(embFinal vp, embFinal vu), s(embFinal vu, embFinal vq),
   s(embFinal vq, embFinal w), s(embFinal w, embFinal vp)}

def SpecialSets : Finset (Finset (Sym2 Vfinal)) :=
  {specC4 vw1, specC4 vw2, specC4 vw3}

lemma SpecialSets_card : SpecialSets.card = 3 := by
  have h12 : specC4 vw1 ≠ specC4 vw2 := by
    intro h
    have hm : s(embFinal vp, embFinal vw1) ∈ specC4 vw2 := by
      rw [← h]; simp [specC4, Sym2.eq_swap]
    simp only [specC4, mem_insert, mem_singleton, Sym2.eq_iff] at hm
    have hinj := (Sum.inl_injective.comp (Sum.inl_injective.comp
      (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective))) : Function.Injective embFinal)
    rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd (hinj h2) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h2) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h2) (by decide)
  have h13 : specC4 vw1 ≠ specC4 vw3 := by
    intro h
    have hm : s(embFinal vp, embFinal vw1) ∈ specC4 vw3 := by
      rw [← h]; simp [specC4, Sym2.eq_swap]
    simp only [specC4, mem_insert, mem_singleton, Sym2.eq_iff] at hm
    have hinj := (Sum.inl_injective.comp (Sum.inl_injective.comp
      (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective))) : Function.Injective embFinal)
    rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd (hinj h2) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h2) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h2) (by decide)
  have h23 : specC4 vw2 ≠ specC4 vw3 := by
    intro h
    have hm : s(embFinal vp, embFinal vw2) ∈ specC4 vw3 := by
      rw [← h]; simp [specC4, Sym2.eq_swap]
    simp only [specC4, mem_insert, mem_singleton, Sym2.eq_iff] at hm
    have hinj := (Sum.inl_injective.comp (Sum.inl_injective.comp
      (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective))) : Function.Injective embFinal)
    rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd (hinj h2) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h2) (by decide)
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h2) (by decide)
  unfold SpecialSets
  rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
  simp [h12, h13]

lemma Pours_spec_defect {k : ℕ} (hk : 1 ≤ k) (w : Fin 15) (hw : w = vw1 ∨ w = vw2 ∨ w = vw3) :
    defect (c4Hol (Pours k) (embFinal vp) (embFinal vu) (embFinal vq) (embFinal w)) = mVal k := by
  have heq : c4Hol (Pours k) (embFinal vp) (embFinal vu) (embFinal vq) (embFinal w) =
      (permB k)⁻¹ * (permX k)⁻¹ * permB k * permX k := by
    rcases hw with rfl | rfl | rfl <;>
      simp [c4Hol, Pours, P4ours, P3ours, P2ours, P1ours, extendReinforce, extendDisk,
        embFinal, embBase, baseAssign', basePermFun', baseTag, vp, vq, vu, vw1, vw2, vw3, vo, va4]
  rw [heq]
  have h1 : (permB k)⁻¹ * (permX k)⁻¹ * permB k * permX k =
      ((permX k * permB k)⁻¹ * (permX k * permB k * (permX k)⁻¹ * (permB k)⁻¹) *
        ((permX k * permB k)⁻¹)⁻¹)⁻¹ := by
    group
  rw [h1, defect_inv, defect_conj, defect_comm_XB hk]

/-- Every non-special 4-cycle in `Gfinal` has defect ≤ `4 * totalTriDefect P`! -/
lemma Gfinal_other_c4_defect {m : ℕ} (P : PermAssign Gfinal m)
    {a b c d : Vfinal}
    (hab : Gfinal.Adj a b) (hbc : Gfinal.Adj b c) (hcd : Gfinal.Adj c d) (hda : Gfinal.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hNotSpec : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 Vfinal)) ∉ SpecialSets) :
    defect (c4Hol P a b c d) ≤ 4 * totalTriDefect P := by
  have hchord : Gfinal.Adj a c ∨ Gfinal.Adj b d → defect (c4Hol P a b c d) ≤ 4 * totalTriDefect P := by
    rintro (h | h)
    · calc defect (c4Hol P a b c d)
          ≤ defect (triHol P a c d) + defect (triHol P a b c) := defect_c4Hol_chord_ac P h
        _ ≤ totalTriDefect P + totalTriDefect P :=
            Nat.add_le_add (triDefect_le_total P h hcd hda) (triDefect_le_total P hab hbc h.symm)
        _ ≤ 4 * totalTriDefect P := by omega
    · calc defect (c4Hol P a b c d)
          ≤ defect (triHol P b d a) + defect (triHol P b c d) := defect_c4Hol_chord_bd P h
        _ ≤ totalTriDefect P + totalTriDefect P :=
            Nat.add_le_add (triDefect_le_total P h hda hab) (triDefect_le_total P hbc hcd h.symm)
        _ ≤ 4 * totalTriDefect P := by omega
  rcases reinforce_c4_chord hab hbc hcd hda hac hbd with h | h | ⟨a4, b4, c4, d4, rfl, rfl, rfl, rfl⟩
  · exact hchord (Or.inl h)
  · exact hchord (Or.inr h)
  have hac4 : a4 ≠ c4 := fun h => hac (by rw [h])
  have hbd4 : b4 ≠ d4 := fun h => hbd (by rw [h])
  rcases addDisk_c4_chord (goodWalk_lift (goodWalk_lift (goodWalk_lift goodWalkR4)))
      hab hbc hcd hda hac4 hbd4 with h | h | ⟨a3, b3, c3, d3, rfl, rfl, rfl, rfl⟩
  · exact hchord (Or.inl h)
  · exact hchord (Or.inr h)
  have hac3 : a3 ≠ c3 := fun h => hac4 (by rw [h])
  have hbd3 : b3 ≠ d3 := fun h => hbd4 (by rw [h])
  rcases addDisk_c4_chord (goodWalk_lift (goodWalk_lift goodWalkR3))
      hab hbc hcd hda hac3 hbd3 with h | h | ⟨a2, b2, c2, d2, rfl, rfl, rfl, rfl⟩
  · exact hchord (Or.inl h)
  · exact hchord (Or.inr h)
  have hac2 : a2 ≠ c2 := fun h => hac3 (by rw [h])
  have hbd2 : b2 ≠ d2 := fun h => hbd3 (by rw [h])
  rcases addDisk_c4_chord (goodWalk_lift goodWalkR2)
      hab hbc hcd hda hac2 hbd2 with h | h | ⟨a1, b1, c1, d1, rfl, rfl, rfl, rfl⟩
  · exact hchord (Or.inl h)
  · exact hchord (Or.inr h)
  have hac1 : a1 ≠ c1 := fun h => hac2 (by rw [h])
  have hbd1 : b1 ≠ d1 := fun h => hbd2 (by rw [h])
  rcases addDisk_c4_chord goodWalkR1 hab hbc hcd hda hac1 hbd1 with
    h | h | ⟨a0, b0, c0, d0, rfl, rfl, rfl, rfl⟩
  · exact hchord (Or.inl h)
  · exact hchord (Or.inr h)
  have hac0 : a0 ≠ c0 := fun h => hac1 (by rw [h])
  have hbd0 : b0 ≠ d0 := fun h => hbd1 (by rw [h])
  rcases baseGraph_c4_classify hab hbc hcd hda hac0 hbd0 with h | h | h1 | h2 | h3 | h4
  · exact hchord (Or.inl h)
  · exact hchord (Or.inr h)
  · exfalso; apply hNotSpec
    have himg : ({s(embFinal a0, embFinal b0), s(embFinal b0, embFinal c0),
        s(embFinal c0, embFinal d0), s(embFinal d0, embFinal a0)} : Finset (Sym2 Vfinal)) =
        specC4 vw1 := by
      have := congrArg (Finset.image (Sym2.map embFinal)) h1
      simpa [specC4] using this
    rw [show ({s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl b0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl b0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl d0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl d0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a0)))))} : Finset (Sym2 Vfinal)) =
        specC4 vw1 from himg]
    simp [SpecialSets]
  · exfalso; apply hNotSpec
    have himg : ({s(embFinal a0, embFinal b0), s(embFinal b0, embFinal c0),
        s(embFinal c0, embFinal d0), s(embFinal d0, embFinal a0)} : Finset (Sym2 Vfinal)) =
        specC4 vw2 := by
      have := congrArg (Finset.image (Sym2.map embFinal)) h2
      simpa [specC4] using this
    rw [show ({s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl b0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl b0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl d0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl d0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a0)))))} : Finset (Sym2 Vfinal)) =
        specC4 vw2 from himg]
    simp [SpecialSets]
  · exfalso; apply hNotSpec
    have himg : ({s(embFinal a0, embFinal b0), s(embFinal b0, embFinal c0),
        s(embFinal c0, embFinal d0), s(embFinal d0, embFinal a0)} : Finset (Sym2 Vfinal)) =
        specC4 vw3 := by
      have := congrArg (Finset.image (Sym2.map embFinal)) h3
      simpa [specC4] using this
    rw [show ({s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl b0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl b0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl d0))))),
              s(Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl d0)))),
                Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a0)))))} : Finset (Sym2 Vfinal)) =
        specC4 vw3 from himg]
    simp [SpecialSets]
  · -- The single non-chorded null-homotopic 4-cycle `(vp, vw1, vq, vw3)` in baseGraph:
    -- Union of 4 triangles `(vp, vw1, vw2)`, `(vq, vw1, vw2)`, `(vp, vw2, vw3)`, `(vq, vw2, vw3)`!
    have h4tri : defect (c4Hol P (embFinal vp) (embFinal vw1) (embFinal vq) (embFinal vw3)) ≤
        4 * totalTriDefect P := by
      have hdecomp : c4Hol P (embFinal vp) (embFinal vw1) (embFinal vq) (embFinal vw3) =
          (c4Hol P (embFinal vp) (embFinal vw2) (embFinal vq) (embFinal vw3)) *
          (c4Hol P (embFinal vp) (embFinal vw1) (embFinal vq) (embFinal vw2)) := by
        unfold c4Hol
        have hpw2 : Gfinal.Adj (embFinal vp) (embFinal vw2) := Gfinal_adj_emb (by decide)
        have hqw2 : Gfinal.Adj (embFinal vq) (embFinal vw2) := Gfinal_adj_emb (by decide)
        rw [P.symm _ _ hpw2, P.symm _ _ hqw2]
        group
      rw [hdecomp]
      have h1 : defect (c4Hol P (embFinal vp) (embFinal vw2) (embFinal vq) (embFinal vw3)) ≤
          2 * totalTriDefect P := by
        have hw23 : Gfinal.Adj (embFinal vw2) (embFinal vw3) := Gfinal_adj_emb (by decide)
        have := defect_c4Hol_chord_bd P (a := embFinal vp) (c := embFinal vq) hw23
        have ht1 := triDefect_le_total P hw23
          (Gfinal_adj_emb (x := vw3) (y := vp) (by decide))
          (Gfinal_adj_emb (x := vp) (y := vw2) (by decide))
        have ht2 := triDefect_le_total P
          (Gfinal_adj_emb (x := vw2) (y := vq) (by decide))
          (Gfinal_adj_emb (x := vq) (y := vw3) (by decide)) hw23.symm
        omega
      have h2 : defect (c4Hol P (embFinal vp) (embFinal vw1) (embFinal vq) (embFinal vw2)) ≤
          2 * totalTriDefect P := by
        have hw12 : Gfinal.Adj (embFinal vw1) (embFinal vw2) := Gfinal_adj_emb (by decide)
        have := defect_c4Hol_chord_bd P (a := embFinal vp) (c := embFinal vq) hw12
        have ht1 := triDefect_le_total P hw12
          (Gfinal_adj_emb (x := vw2) (y := vp) (by decide))
          (Gfinal_adj_emb (x := vp) (y := vw1) (by decide))
        have ht2 := triDefect_le_total P
          (Gfinal_adj_emb (x := vw1) (y := vq) (by decide))
          (Gfinal_adj_emb (x := vq) (y := vw2) (by decide)) hw12.symm
        omega
      exact (defect_mul_le _ _).trans (by omega)
    -- Show (a0, b0, c0, d0) is a cyclic shift / reversal of (vp, vw1, vq, vw3)
    have hrot : ∀ x y z w : Fin 15,
        ({s(x, y), s(y, z), s(z, w), s(w, x)} : Finset (Sym2 (Fin 15))) =
          {s(vp, vw1), s(vw1, vq), s(vq, vw3), s(vw3, vp)} →
        baseGraph.Adj x y → baseGraph.Adj y z → baseGraph.Adj z w → baseGraph.Adj w x →
        x ≠ z → y ≠ w →
        (x = vp ∧ y = vw1 ∧ z = vq ∧ w = vw3) ∨
        (x = vw1 ∧ y = vq ∧ z = vw3 ∧ w = vp) ∨
        (x = vq ∧ y = vw3 ∧ z = vp ∧ w = vw1) ∨
        (x = vw3 ∧ y = vp ∧ z = vw1 ∧ w = vq) ∨
        (x = vp ∧ y = vw3 ∧ z = vq ∧ w = vw1) ∨
        (x = vw3 ∧ y = vq ∧ z = vw1 ∧ w = vp) ∨
        (x = vq ∧ y = vw1 ∧ z = vp ∧ w = vw3) ∨
        (x = vw1 ∧ y = vp ∧ z = vw3 ∧ w = vq) := by
      intro x y z w heq hx1 hx2 hx3 hx4 hxz hyw
      have hmem : ∀ u, u ∈ ({x, y, z, w} : Finset (Fin 15)) →
          u = vp ∨ u = vw1 ∨ u = vq ∨ u = vw3 := by
        intro u hu
        have he : ∃ v, s(u, v) ∈ ({s(vp, vw1), s(vw1, vq), s(vq, vw3), s(vw3, vp)} : Finset (Sym2 (Fin 15))) := by
          rw [← heq]
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact ⟨y, by simp⟩
          · exact ⟨z, by simp⟩
          · exact ⟨w, by simp⟩
          · exact ⟨x, by simp⟩
        obtain ⟨v, hv⟩ := he
        simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hv
        rcases hv with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
          (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
      have hx4' := hmem x (by simp)
      have hy4' := hmem y (by simp)
      have hz4' := hmem z (by simp)
      have hw4' := hmem w (by simp)
      have hpq : ¬ baseGraph.Adj vp vq := by decide
      have hqp : ¬ baseGraph.Adj vq vp := by decide
      have h13 : ¬ baseGraph.Adj vw1 vw3 := by decide
      have h31 : ¬ baseGraph.Adj vw3 vw1 := by decide
      have hno : ∀ u : Fin 15, ¬ baseGraph.Adj u u := fun u h => baseGraph.loopless.irrefl u h
      rcases hx4' with rfl | rfl | rfl | rfl
      · rcases hy4' with rfl | rfl | rfl | rfl
        · exact absurd hx1 (hno _)
        · rcases hz4' with rfl | rfl | rfl | rfl
          · exact absurd rfl hxz
          · exact absurd hx2 (hno _)
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact absurd hx4 (hno _)
            · exact absurd rfl hyw
            · exact absurd hx3 (hno _)
            · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
          · exact absurd hx2 h13
        · exact absurd hx1 hpq
        · rcases hz4' with rfl | rfl | rfl | rfl
          · exact absurd rfl hxz
          · exact absurd hx2 h31
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact absurd hx4 (hno _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
            · exact absurd hx3 (hno _)
            · exact absurd rfl hyw
          · exact absurd hx2 (hno _)
      · rcases hy4' with rfl | rfl | rfl | rfl
        · rcases hz4' with rfl | rfl | rfl | rfl
          · exact absurd hx2 (hno _)
          · exact absurd rfl hxz
          · exact absurd hx2 hpq
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact absurd rfl hyw
            · exact absurd hx4 (hno _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))))
            · exact absurd hx3 (hno _)
        · exact absurd hx1 (hno _)
        · rcases hz4' with rfl | rfl | rfl | rfl
          · exact absurd hx2 hqp
          · exact absurd rfl hxz
          · exact absurd hx2 (hno _)
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
            · exact absurd hx4 (hno _)
            · exact absurd rfl hyw
            · exact absurd hx3 (hno _)
        · exact absurd hx1 h13
      · rcases hy4' with rfl | rfl | rfl | rfl
        · exact absurd hx1 hqp
        · rcases hz4' with rfl | rfl | rfl | rfl
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact absurd hx3 (hno _)
            · exact absurd rfl hyw
            · exact absurd hx4 (hno _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))
          · exact absurd hx2 (hno _)
          · exact absurd rfl hxz
          · exact absurd hx2 h13
        · exact absurd hx1 (hno _)
        · rcases hz4' with rfl | rfl | rfl | rfl
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact absurd hx3 (hno _)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
            · exact absurd hx4 (hno _)
            · exact absurd rfl hyw
          · exact absurd hx2 h31
          · exact absurd rfl hxz
          · exact absurd hx2 (hno _)
      · rcases hy4' with rfl | rfl | rfl | rfl
        · rcases hz4' with rfl | rfl | rfl | rfl
          · exact absurd hx2 (hno _)
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact absurd rfl hyw
            · exact absurd hx3 (hno _)
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
            · exact absurd hx4 (hno _)
          · exact absurd hx2 hpq
          · exact absurd rfl hxz
        · exact absurd hx1 h31
        · rcases hz4' with rfl | rfl | rfl | rfl
          · exact absurd hx2 hqp
          · rcases hw4' with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
            · exact absurd hx3 (hno _)
            · exact absurd rfl hyw
            · exact absurd hx4 (hno _)
          · exact absurd hx2 (hno _)
          · exact absurd rfl hxz
        · exact absurd hx1 (hno _)
    rcases hrot a0 b0 c0 d0 h4 hab hbc hcd hda hac0 hbd0 with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact h4tri
    · change defect (c4Hol P (embFinal vw1) (embFinal vq) (embFinal vw3) (embFinal vp)) ≤ _
      rw [defect_c4Hol_cycle (a := embFinal vp)]; exact h4tri
    · change defect (c4Hol P (embFinal vq) (embFinal vw3) (embFinal vp) (embFinal vw1)) ≤ _
      rw [defect_c4Hol_cycle (a := embFinal vw1), defect_c4Hol_cycle (a := embFinal vp)]; exact h4tri
    · change defect (c4Hol P (embFinal vw3) (embFinal vp) (embFinal vw1) (embFinal vq)) ≤ _
      rw [← defect_c4Hol_cycle (a := embFinal vw3)]; exact h4tri
    · change defect (c4Hol P (embFinal vp) (embFinal vw3) (embFinal vq) (embFinal vw1)) ≤ _
      rw [defect_c4Hol_rev P (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))]
      exact h4tri
    · change defect (c4Hol P (embFinal vw3) (embFinal vq) (embFinal vw1) (embFinal vp)) ≤ _
      rw [defect_c4Hol_rev P (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide)),
          ← defect_c4Hol_cycle (a := embFinal vw3)]
      exact h4tri
    · change defect (c4Hol P (embFinal vq) (embFinal vw1) (embFinal vp) (embFinal vw3)) ≤ _
      rw [defect_c4Hol_rev P (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide)),
          defect_c4Hol_cycle (a := embFinal vw1), defect_c4Hol_cycle (a := embFinal vp)]
      exact h4tri
    · change defect (c4Hol P (embFinal vw1) (embFinal vp) (embFinal vw3) (embFinal vq)) ≤ _
      rw [defect_c4Hol_rev P (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide)),
          defect_c4Hol_cycle (a := embFinal vp)]
      exact h4tri

/-- If every triangle of `G4` is canonical under `P : PermAssign Gfinal m`, then all 3 special
    4-cycles have holonomy `1`! -/
lemma Gfinal_core_canon_spec {m : ℕ} (P : PermAssign Gfinal m)
    (hcore : ∀ x y z : V4, G4.Adj x y → G4.Adj y z → G4.Adj z x →
      triHol (restrictReinforce P) x y z = 1) :
    ∀ w : Fin 15, (w = vw1 ∨ w = vw2 ∨ w = vw3) →
      c4Hol P (embFinal vp) (embFinal vu) (embFinal vq) (embFinal w) = 1 := by
  let P4 : PermAssign G4 m := restrictReinforce P
  let P3 : PermAssign G3 m := restrictDisk P4
  let P2 : PermAssign G2 m := restrictDisk P3
  let P1 : PermAssign G1 m := restrictDisk P2
  let P0 : PermAssign baseGraph m := restrictDisk P1
  have hcanon3 : ∀ x y z : V3, G3.Adj x y → G3.Adj y z → G3.Adj z x → triHol P3 x y z = 1 :=
    fun x y z h1 h2 h3 => hcore (.inl x) (.inl y) (.inl z) h1 h2 h3
  have hcanon2 : ∀ x y z : V2, G2.Adj x y → G2.Adj y z → G2.Adj z x → triHol P2 x y z = 1 :=
    fun x y z h1 h2 h3 => hcanon3 (.inl x) (.inl y) (.inl z) h1 h2 h3
  have hcanon1 : ∀ x y z : V1, G1.Adj x y → G1.Adj y z → G1.Adj z x → triHol P1 x y z = 1 :=
    fun x y z h1 h2 h3 => hcanon2 (.inl x) (.inl y) (.inl z) h1 h2 h3
  have hcanon0 : ∀ x y z : Fin 15, baseGraph.Adj x y → baseGraph.Adj y z → baseGraph.Adj z x →
      triHol P0 x y z = 1 :=
    fun x y z h1 h2 h3 => hcanon1 (.inl x) (.inl y) (.inl z) h1 h2 h3
  -- Extract the 4 walk holonomies = 1 on P0!
  have hW1 : walkHol P0 walkR1 = 1 := addDisk_canon_walkHol goodWalkR1 P1 hcanon1
  have hW2 : walkHol P0 walkR2 = 1 := by
    have h := addDisk_canon_walkHol (goodWalk_lift goodWalkR2) P2 hcanon2
    have heq : walkHol P1 (Sum.inl ∘ walkR2) = walkHol P0 walkR2 := by
      unfold walkHol
      suffices ∀ r, walkPrefix P1 (Sum.inl ∘ walkR2) r = walkPrefix P0 walkR2 r from this 10
      intro r; induction r with | zero => rfl | succ r ih => simp [walkPrefix, ih, P0, restrictDisk]
    exact heq.symm.trans h
  have hW3 : walkHol P0 walkR3 = 1 := by
    have h := addDisk_canon_walkHol (goodWalk_lift (goodWalk_lift goodWalkR3)) P3 hcanon3
    have heq : walkHol P2 (Sum.inl ∘ Sum.inl ∘ walkR3) = walkHol P0 walkR3 := by
      unfold walkHol
      suffices ∀ r, walkPrefix P2 (Sum.inl ∘ Sum.inl ∘ walkR3) r = walkPrefix P0 walkR3 r from this 20
      intro r; induction r with | zero => rfl | succ r ih => simp [walkPrefix, ih, P0, P1, restrictDisk]
    exact heq.symm.trans h
  have hW4 : walkHol P0 walkR4 = 1 := by
    have h := addDisk_canon_walkHol (goodWalk_lift (goodWalk_lift (goodWalk_lift goodWalkR4))) P4 hcore
    have heq : walkHol P3 (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ walkR4) = walkHol P0 walkR4 := by
      unfold walkHol
      suffices ∀ r, walkPrefix P3 (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ walkR4) r = walkPrefix P0 walkR4 r from this 25
      intro r; induction r with | zero => rfl | succ r ih => simp [walkPrefix, ih, P0, P1, P2, restrictDisk]
    exact heq.symm.trans h
  -- Define the 5 loop holonomies at vo
  let x1 := P0.π vsu vo * P0.π vu vsu * P0.π vp vu * P0.π vsp vp * P0.π vo vsp
  let x2 := P0.π vsq vo * P0.π vq vsq * P0.π vw1 vq * P0.π vsw vw1 * P0.π vo vsw
  let b1 := P0.π vsw vo * P0.π vw1 vsw * P0.π vp vw1 * P0.π vsp vp * P0.π vo vsp
  let b2 := P0.π vsq vo * P0.π vq vsq * P0.π vu vq * P0.π vsu vu * P0.π vo vsu
  let a  := P0.π va4 vo * P0.π va3 va4 * P0.π va2 va3 * P0.π va1 va2 * P0.π vo va1
  -- Symmetries on baseGraph edges
  have s_osp : P0.π vsp vo = (P0.π vo vsp)⁻¹ := P0.symm vo vsp (by decide)
  have s_spp : P0.π vp vsp = (P0.π vsp vp)⁻¹ := P0.symm vsp vp (by decide)
  have s_osq : P0.π vsq vo = (P0.π vo vsq)⁻¹ := P0.symm vo vsq (by decide)
  have s_sqq : P0.π vq vsq = (P0.π vsq vq)⁻¹ := P0.symm vsq vq (by decide)
  have s_osu : P0.π vsu vo = (P0.π vo vsu)⁻¹ := P0.symm vo vsu (by decide)
  have s_suu : P0.π vu vsu = (P0.π vsu vu)⁻¹ := P0.symm vsu vu (by decide)
  have s_osw : P0.π vsw vo = (P0.π vo vsw)⁻¹ := P0.symm vo vsw (by decide)
  have s_sww : P0.π vw1 vsw = (P0.π vsw vw1)⁻¹ := P0.symm vsw vw1 (by decide)
  have s_pu  : P0.π vu vp = (P0.π vp vu)⁻¹ := P0.symm vp vu (by decide)
  have s_uq  : P0.π vq vu = (P0.π vu vq)⁻¹ := P0.symm vu vq (by decide)
  have s_pw1 : P0.π vw1 vp = (P0.π vp vw1)⁻¹ := P0.symm vp vw1 (by decide)
  have s_w1q : P0.π vq vw1 = (P0.π vw1 vq)⁻¹ := P0.symm vw1 vq (by decide)
  have s_oa1 : P0.π va1 vo = (P0.π vo va1)⁻¹ := P0.symm vo va1 (by decide)
  have s_a12 : P0.π va2 va1 = (P0.π va1 va2)⁻¹ := P0.symm va1 va2 (by decide)
  have s_a23 : P0.π va3 va2 = (P0.π va2 va3)⁻¹ := P0.symm va2 va3 (by decide)
  have s_a34 : P0.π va4 va3 = (P0.π va3 va4)⁻¹ := P0.symm va3 va4 (by decide)
  have s_a4o : P0.π vo va4 = (P0.π va4 vo)⁻¹ := P0.symm va4 vo (by decide)
  have hx12 : x1 = x2 := by
    have h : x2⁻¹ * x1 = 1 := by
      rw [← hW1]
      simp [walkHol, walkPrefix, walkR1, walkR1List,
        x1, x2, s_osq, s_sqq, s_w1q, s_sww, s_osw]
      group
    exact (eq_of_inv_mul_eq_one h).symm
  have hb12 : b1 = b2 := by
    have h : b2⁻¹ * b1 = 1 := by
      rw [← hW2]
      simp [walkHol, walkPrefix, walkR2, walkR2List,
        b1, b2, s_osq, s_sqq, s_uq, s_suu, s_osu]
      group
    exact (eq_of_inv_mul_eq_one h).symm
  have hconj : a⁻¹ * b1 * (a⁻¹)⁻¹ = x1 := by
    have h : x1⁻¹ * (a⁻¹ * b1 * a) = 1 := by
      rw [← hW3]
      simp [walkHol, walkPrefix, walkR3, walkR3List,
        x1, b1, a, s_osp, s_spp, s_pu, s_suu, s_osu, s_oa1, s_a12, s_a23, s_a34, s_a4o]
      group
    have h' := eq_of_inv_mul_eq_one h
    simpa [inv_inv] using h'.symm
  have hrel : x1 ^ 2 = b1 ^ 3 := by
    have h : (b2 ^ 3)⁻¹ * x1 ^ 2 = 1 := by
      rw [← hW4]
      simp [walkHol, walkPrefix, walkR4, walkR4List,
        x1, b2, pow_succ, pow_zero, s_osq, s_sqq, s_uq, s_suu, s_osu]
      group
    rw [← hb12] at h
    exact (eq_of_inv_mul_eq_one h).symm
  have hcomm : x1 * b1 * x1⁻¹ * b1⁻¹ = 1 := bs23_comm hconj hrel
  have hc4_w1 : c4Hol P0 vp vu vq vw1 = 1 := by
    -- Conjugate c4Hol P0 vp vu vq vw1 by P0.π vo vsp * P0.π vsp vp!
    have hconj_c4 : (P0.π vsp vp * P0.π vo vsp)⁻¹ * c4Hol P0 vp vu vq vw1 *
        (P0.π vsp vp * P0.π vo vsp) = b1⁻¹ * x2⁻¹ * b2 * x1 := by
      unfold c4Hol
      simp only [x1, x2, b1, b2, s_osp, s_spp, s_osq, s_sqq, s_osu, s_suu, s_osw, s_sww,
        s_pw1, s_w1q]
      group
    rw [← hx12, ← hb12] at hconj_c4
    have hcomm' : b1⁻¹ * x1⁻¹ * b1 * x1 = 1 := by
      have hxb : x1 * b1 = b1 * x1 := by
        have := congrArg (· * (b1 * x1)) hcomm
        simpa [mul_assoc] using this
      calc b1⁻¹ * x1⁻¹ * b1 * x1 = b1⁻¹ * x1⁻¹ * (b1 * x1) := by group
        _ = b1⁻¹ * x1⁻¹ * (x1 * b1) := by rw [← hxb]
        _ = 1 := by group
    rw [hcomm'] at hconj_c4
    have := congrArg (fun g => (P0.π vsp vp * P0.π vo vsp) * g * (P0.π vsp vp * P0.π vo vsp)⁻¹) hconj_c4
    simpa [mul_assoc] using this
  -- Transfer from vw1 to vw2 and vw3 via the 4 canonical triangles in baseGraph!
  have hstep12 : c4Hol P0 vp vu vq vw2 = c4Hol P0 vp vu vq vw1 := by
    have ht1 := hcanon0 vp vw1 vw2 (by decide) (by decide) (by decide)
    have ht2 := hcanon0 vq vw1 vw2 (by decide) (by decide) (by decide)
    unfold triHol at ht1 ht2
    have h12 : P0.π vw2 vp * P0.π vq vw2 = P0.π vw1 vp * P0.π vq vw1 := by
      have hs1 := P0.symm vp vw1 (by decide)
      have hs2 := P0.symm vq vw2 (by decide)
      have hp : P0.π vw2 vp = P0.π vw1 vp * (P0.π vw1 vw2)⁻¹ := by
        calc P0.π vw2 vp = (P0.π vw2 vp * P0.π vw1 vw2 * P0.π vp vw1) * (P0.π vp vw1)⁻¹ * (P0.π vw1 vw2)⁻¹ := by group
          _ = P0.π vw1 vp * (P0.π vw1 vw2)⁻¹ := by rw [ht1, one_mul, hs1]
      have hq : P0.π vq vw2 = P0.π vw1 vw2 * P0.π vq vw1 := by
        calc P0.π vq vw2 = (P0.π vw2 vq)⁻¹ * (P0.π vw2 vq * P0.π vw1 vw2 * P0.π vq vw1) *
              (P0.π vw1 vw2 * P0.π vq vw1)⁻¹ * P0.π vq vw2 := by group
          _ = (P0.π vw2 vq)⁻¹ := by rw [hs2]; group
          _ = (P0.π vw2 vq)⁻¹ * (P0.π vw2 vq * P0.π vw1 vw2 * P0.π vq vw1) := by rw [ht2, mul_one]
          _ = P0.π vw1 vw2 * P0.π vq vw1 := by group
      rw [hp, hq]; group
    unfold c4Hol; rw [h12]
  have hstep23 : c4Hol P0 vp vu vq vw3 = c4Hol P0 vp vu vq vw2 := by
    have ht1 := hcanon0 vp vw2 vw3 (by decide) (by decide) (by decide)
    have ht2 := hcanon0 vq vw2 vw3 (by decide) (by decide) (by decide)
    unfold triHol at ht1 ht2
    have h23 : P0.π vw3 vp * P0.π vq vw3 = P0.π vw2 vp * P0.π vq vw2 := by
      have hs1 := P0.symm vp vw2 (by decide)
      have hs2 := P0.symm vq vw3 (by decide)
      have hp : P0.π vw3 vp = P0.π vw2 vp * (P0.π vw2 vw3)⁻¹ := by
        calc P0.π vw3 vp = (P0.π vw3 vp * P0.π vw2 vw3 * P0.π vp vw2) * (P0.π vp vw2)⁻¹ * (P0.π vw2 vw3)⁻¹ := by group
          _ = P0.π vw2 vp * (P0.π vw2 vw3)⁻¹ := by rw [ht1, one_mul, hs1]
      have hq : P0.π vq vw3 = P0.π vw2 vw3 * P0.π vq vw2 := by
        calc P0.π vq vw3 = (P0.π vw3 vq)⁻¹ := by rw [hs2, inv_inv]
          _ = (P0.π vw3 vq)⁻¹ * (P0.π vw3 vq * P0.π vw2 vw3 * P0.π vq vw2) := by rw [ht2, mul_one]
          _ = P0.π vw2 vw3 * P0.π vq vw2 := by group
      rw [hp, hq]; group
    unfold c4Hol; rw [h23]
  intro w hw
  change c4Hol P0 vp vu vq w = 1
  rcases hw with rfl | rfl | rfl
  · exact hc4_w1
  · rw [hstep12, hc4_w1]
  · rw [hstep23, hstep12, hc4_w1]

/-- For sufficiently large `k`, `Pours k` has strictly fewer DP-colorings than EVERY cover
    conducive to `Kfinal`! -/
lemma main_counterexample_step {k : ℕ}
    (hk : 1 ≤ k)
    (hm_big : 12 * (Gfinal.edgeFinset.powerset.card) + 20 ≤ mVal k)
    (H : SimpleGraph (Vfinal × Fin (mVal k))) (hC : IsConducive Gfinal (Kfinal : Set Vfinal) (mVal k) H) :
    numColorings (coverOfAssign (Pours k)) < numColorings H := by
  let P1 : PermAssign Gfinal (mVal k) := assignOfFullCover hC.1
  let P2 : PermAssign Gfinal (mVal k) := Pours k
  have hH_eq : coverOfAssign P1 = H := coverOfAssign_assignOfFullCover hC.1
  rw [← hH_eq]
  have hm1 : 1 ≤ mVal k := by unfold mVal; omega
  have hD2 : totalTriDefect P2 = 2 := totalTriDefect_Pours k
  have hSpec_sub : ∀ S ∈ SpecialSets, S ∈ Gfinal.edgeFinset.powerset ∧
      ∃ a b c d : Vfinal, Gfinal.Adj a b ∧ Gfinal.Adj b c ∧ Gfinal.Adj c d ∧ Gfinal.Adj d a ∧
        a ≠ c ∧ b ≠ d ∧ S = {s(a, b), s(b, c), s(c, d), s(d, a)} ∧
        defect (c4Hol P2 a b c d) = mVal k := by
    intro S hS
    simp only [SpecialSets, mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · refine ⟨?_, embFinal vp, embFinal vu, embFinal vq, embFinal vw1,
        Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide),
        by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
          (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide),
        by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
          (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide),
        rfl, Pours_spec_defect hk vw1 (Or.inl rfl)⟩
      rw [mem_powerset]; intro e he; simp only [specC4, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact mem_edgeFinset_of_adj (Gfinal_adj_emb (by decide))
    · refine ⟨?_, embFinal vp, embFinal vu, embFinal vq, embFinal vw2,
        Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide),
        by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
          (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide),
        by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
          (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide),
        rfl, Pours_spec_defect hk vw2 (Or.inr (Or.inl rfl))⟩
      rw [mem_powerset]; intro e he; simp only [specC4, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact mem_edgeFinset_of_adj (Gfinal_adj_emb (by decide))
    · refine ⟨?_, embFinal vp, embFinal vu, embFinal vq, embFinal vw3,
        Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide), Gfinal_adj_emb (by decide),
        by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
          (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide),
        by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
          (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide),
        rfl, Pours_spec_defect hk vw3 (Or.inr (Or.inr rfl))⟩
      rw [mem_powerset]; intro e he; simp only [specC4, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact mem_edgeFinset_of_adj (Gfinal_adj_emb (by decide))
  have hOtherC4 : ∀ a b c d : Vfinal,
      Gfinal.Adj a b → Gfinal.Adj b c → Gfinal.Adj c d → Gfinal.Adj d a →
      a ≠ c → b ≠ d → {s(a, b), s(b, c), s(c, d), s(d, a)} ∉ SpecialSets →
      defect (c4Hol P1 a b c d) ≤ 4 * totalTriDefect P1 :=
    fun a b c d h1 h2 h3 h4 h5 h6 h7 => Gfinal_other_c4_defect P1 h1 h2 h3 h4 h5 h6 h7
  set n := Fintype.card Vfinal
  set E := Gfinal.edgeFinset.powerset.card
  have hE_pos : 1 ≤ E := Finset.card_pos.2 ⟨∅, mem_powerset.2 (Finset.empty_subset _)⟩
  have hpow_pos : (0 : ℤ) < (mVal k : ℤ) ^ (n - 4) :=
    pow_pos (by unfold mVal; positivity) _
  have hpow3 : (mVal k : ℤ) ^ (n - 3) = (mVal k : ℤ) * (mVal k : ℤ) ^ (n - 4) := by
    have hn5 : 5 ≤ n := Vfinal_card_ge_5
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
  -- Case split: are ALL triangles of G4 canonical under P1?
  by_cases hcore : ∀ x y z : V4, G4.Adj x y → G4.Adj y z → G4.Adj z x →
      triHol (restrictReinforce P1) x y z = 1
  · -- Case 1: All core triangles canonical ⇒ all 3 special 4-cycles have violCount = m^(n-3)!
    have hBonus3 : (3 : ℤ) * (mVal k : ℤ) ^ (n - 3) ≤ ∑ S ∈ SpecialSets, (violCount P1 S : ℤ) := by
      have hterm : ∀ S ∈ SpecialSets, (violCount P1 S : ℤ) = (mVal k : ℤ) ^ (n - 3) := by
        intro S hS
        simp only [SpecialSets, mem_insert, mem_singleton] at hS
        have hn5 : 5 ≤ n := Vfinal_card_ge_5
        rcases hS with rfl | rfl | rfl
        · have h1 := Gfinal_core_canon_spec P1 hcore vw1 (Or.inl rfl)
          rw [specC4, violCount_c4 P1 (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
              (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide))
            (by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
              (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide)),
            h1]
          have hfix : fixCount (1 : Equiv.Perm (Fin (mVal k))) = mVal k := by
            have := fixCount_add_defect (1 : Equiv.Perm (Fin (mVal k))); rw [defect_one] at this; omega
          rw [hfix, show n - 3 = (n - 4) + 1 by omega, pow_succ']; push_cast; rfl
        · have h1 := Gfinal_core_canon_spec P1 hcore vw2 (Or.inr (Or.inl rfl))
          rw [specC4, violCount_c4 P1 (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
              (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide))
            (by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
              (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide)),
            h1]
          have hfix : fixCount (1 : Equiv.Perm (Fin (mVal k))) = mVal k := by
            have := fixCount_add_defect (1 : Equiv.Perm (Fin (mVal k))); rw [defect_one] at this; omega
          rw [hfix, show n - 3 = (n - 4) + 1 by omega, pow_succ']; push_cast; rfl
        · have h1 := Gfinal_core_canon_spec P1 hcore vw3 (Or.inr (Or.inr rfl))
          rw [specC4, violCount_c4 P1 (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (Gfinal_adj_emb (by decide)) (Gfinal_adj_emb (by decide))
            (by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
              (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide))
            (by intro h; have := (Sum.inl_injective.comp (Sum.inl_injective.comp
              (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))) h; exact absurd this (by decide)),
            h1]
          have hfix : fixCount (1 : Equiv.Perm (Fin (mVal k))) = mVal k := by
            have := fixCount_add_defect (1 : Equiv.Perm (Fin (mVal k))); rw [defect_one] at this; omega
          rw [hfix, show n - 3 = (n - 4) + 1 by omega, pow_succ']; push_cast; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, SpecialSets_card, nsmul_eq_mul]
      push_cast; exact le_rfl
    have hdiff := numColorings_diff_lower_bound Vfinal_card_ge_5 hm1 P1 P2 SpecialSets
      hSpec_sub hOtherC4 3 hBonus3
    rw [hD2] at hdiff
    have hpos : (0 : ℤ) < (numColorings (coverOfAssign P1) : ℤ) - (numColorings (coverOfAssign P2) : ℤ) := by
      have hm_z : 12 * (E : ℤ) + 20 ≤ (mVal k : ℤ) := by exact_mod_cast hm_big
      have hD1_nn : (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) := Nat.cast_nonneg _
      have hE_z : (1 : ℤ) ≤ (E : ℤ) := by exact_mod_cast hE_pos
      have hcoef : (0 : ℤ) < ((totalTriDefect P1 : ℤ) + 1) * (mVal k : ℤ) -
          (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7) := by
        have h1 : ((totalTriDefect P1 : ℤ) + 1) * (12 * (E : ℤ) + 20) ≤
            ((totalTriDefect P1 : ℤ) + 1) * (mVal k : ℤ) :=
          mul_le_mul_of_nonneg_left hm_z (by linarith only [hD1_nn])
        have hde : (0 : ℤ) ≤ (totalTriDefect P1 : ℤ) * (E : ℤ) := mul_nonneg hD1_nn (by linarith only [hE_z])
        have h2 : (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7) <
            ((totalTriDefect P1 : ℤ) + 1) * (12 * (E : ℤ) + 20) := by
          have hexp : ((totalTriDefect P1 : ℤ) + 1) * (12 * (E : ℤ) + 20) -
              (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7) =
              8 * ((totalTriDefect P1 : ℤ) * (E : ℤ)) + 20 * (totalTriDefect P1 : ℤ) + 5 * (E : ℤ) + 20 := by ring
          linarith only [hexp, hde, hD1_nn, hE_z]
        linarith only [h1, h2]
      have hlhs : (0 : ℤ) < (((totalTriDefect P1 : ℤ) - 2 + 3) * (mVal k : ℤ) ^ (n - 3) -
          (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * 2 + 1) * (mVal k : ℤ) ^ (n - 4)) := by
        rw [hpow3]
        have : ((totalTriDefect P1 : ℤ) - 2 + 3) * ((mVal k : ℤ) * (mVal k : ℤ) ^ (n - 4)) -
            (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * 2 + 1) * (mVal k : ℤ) ^ (n - 4) =
            (((totalTriDefect P1 : ℤ) + 1) * (mVal k : ℤ) -
              (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7)) * (mVal k : ℤ) ^ (n - 4) := by ring
        rw [this]
        exact mul_pos hcoef hpow_pos
      exact hlhs.trans_le hdiff
    change numColorings (coverOfAssign P2) < numColorings (coverOfAssign P1)
    omega
  · -- Case 2: Some core triangle t of G4 is non-canonical!
    -- Since H is conducive to Kfinal, t ≠ Kcore, so reinforcement gives totalTriDefect P1 ≥ 4!
    push_neg at hcore
    obtain ⟨u, v, w, huv, hvw, hwu, hne1⟩ := hcore
    have hneK : ({u, v, w} : Finset V4) ≠ Kcore := by
      intro heq
      apply hne1
      have huK : (.inl u : Vfinal) ∈ (Kfinal : Set Vfinal) :=
        Finset.mem_coe.2 (Finset.mem_image.2 ⟨u, heq ▸ (by simp), rfl⟩)
      have hvK : (.inl v : Vfinal) ∈ (Kfinal : Set Vfinal) :=
        Finset.mem_coe.2 (Finset.mem_image.2 ⟨v, heq ▸ (by simp), rfl⟩)
      have hwK : (.inl w : Vfinal) ∈ (Kfinal : Set Vfinal) :=
        Finset.mem_coe.2 (Finset.mem_image.2 ⟨w, heq ▸ (by simp), rfl⟩)
      exact assign_conducive_tri hC huK hvK hwK huv hvw hwu
    have hD1_ge4 : 4 ≤ totalTriDefect P1 := reinforce_defect_ge_four P1 huv hvw hwu hneK hne1
    have hBonus0 : (0 : ℤ) * (mVal k : ℤ) ^ (n - 3) ≤ ∑ S ∈ SpecialSets, (violCount P1 S : ℤ) := by
      rw [zero_mul]
      exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hdiff := numColorings_diff_lower_bound Vfinal_card_ge_5 hm1 P1 P2 SpecialSets
      hSpec_sub hOtherC4 0 hBonus0
    rw [hD2] at hdiff
    have hpos : (0 : ℤ) < (numColorings (coverOfAssign P1) : ℤ) - (numColorings (coverOfAssign P2) : ℤ) := by
      have hm_z : 12 * (E : ℤ) + 20 ≤ (mVal k : ℤ) := by exact_mod_cast hm_big
      have hD1_z : (4 : ℤ) ≤ (totalTriDefect P1 : ℤ) := by exact_mod_cast hD1_ge4
      have hE_z : (1 : ℤ) ≤ (E : ℤ) := by exact_mod_cast hE_pos
      have hcoef : (0 : ℤ) < ((totalTriDefect P1 : ℤ) - 2) * (mVal k : ℤ) -
          (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7) := by
        have h1 : ((totalTriDefect P1 : ℤ) - 2) * (12 * (E : ℤ) + 20) ≤
            ((totalTriDefect P1 : ℤ) - 2) * (mVal k : ℤ) :=
          mul_le_mul_of_nonneg_left hm_z (by linarith only [hD1_z])
        have hde : (0 : ℤ) ≤ ((totalTriDefect P1 : ℤ) - 4) * (E : ℤ) :=
          mul_nonneg (by linarith only [hD1_z]) (by linarith only [hE_z])
        have h2 : (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7) <
            ((totalTriDefect P1 : ℤ) - 2) * (12 * (E : ℤ) + 20) := by
          have hexp : ((totalTriDefect P1 : ℤ) - 2) * (12 * (E : ℤ) + 20) -
              (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7) =
              8 * (((totalTriDefect P1 : ℤ) - 4) * (E : ℤ)) + 20 * ((totalTriDefect P1 : ℤ) - 4) +
              (E : ℤ) + 40 := by ring
          linarith only [hexp, hde, hD1_z, hE_z]
        linarith only [h1, h2]
      have hlhs : (0 : ℤ) < (((totalTriDefect P1 : ℤ) - 2 + 0) * (mVal k : ℤ) ^ (n - 3) -
          (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * 2 + 1) * (mVal k : ℤ) ^ (n - 4)) := by
        rw [hpow3]
        have : ((totalTriDefect P1 : ℤ) - 2 + 0) * ((mVal k : ℤ) * (mVal k : ℤ) ^ (n - 4)) -
            (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 3 * 2 + 1) * (mVal k : ℤ) ^ (n - 4) =
            (((totalTriDefect P1 : ℤ) - 2) * (mVal k : ℤ) -
              (E : ℤ) * (4 * (totalTriDefect P1 : ℤ) + 7)) * (mVal k : ℤ) ^ (n - 4) := by ring
        rw [this]
        exact mul_pos hcoef hpow_pos
      exact hlhs.trans_le hdiff
    change numColorings (coverOfAssign P2) < numColorings (coverOfAssign P1)
    omega

end graph_construction

end OMA.P_arxiv_2112_05316_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_05316_c3.main) := by
  intro hconj
  open OMA.S_arxiv_2112_05316_c3 OMA.P_arxiv_2112_05316_c3 in
  obtain ⟨N, _, hN⟩ := hconj Vfinal Gfinal Gfinal_connected Kfinal Kfinal_isClique
    (by rw [Kfinal_card])
  let k : ℕ := max 1 (max N (12 * Gfinal.edgeFinset.powerset.card + 20))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hm_ge_N : N ≤ mVal k := by
    have : N ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    unfold mVal; omega
  have hm_big : 12 * Gfinal.edgeFinset.powerset.card + 20 ≤ mVal k := by
    have : 12 * Gfinal.edgeFinset.powerset.card + 20 ≤ k :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    unfold mVal; omega
  have heq := hN (mVal k) hm_ge_N
  -- Pick a conducive cover H attaining kCanonicalDPColorFn Gfinal Kfinal (mVal k)
  let H_id : SimpleGraph (Vfinal × Fin (mVal k)) :=
    coverOfAssign (G := Gfinal) ⟨fun _ _ => 1, fun _ _ _ => by simp⟩
  have hId_cond : IsConducive Gfinal (Kfinal : Set Vfinal) (mVal k) H_id := by
    refine ⟨coverOfAssign_isFullCover _, fun _ => 1, ?_⟩
    intro u _ v _ huv i j
    simp [H_id, coverOfAssign, huv]
  have hne : (numColorings '' {H : SimpleGraph (Vfinal × Fin (mVal k)) |
      IsConducive Gfinal (Kfinal : Set Vfinal) (mVal k) H}).Nonempty :=
    ⟨_, ⟨H_id, hId_cond, rfl⟩⟩
  obtain ⟨Hopt, hOpt_cond, hOpt_eq⟩ := Nat.sInf_mem hne
  have hlt : numColorings (coverOfAssign (Pours k)) < numColorings Hopt :=
    main_counterexample_step hk1 hm_big Hopt hOpt_cond
  have hdp_le : dpColorFn Gfinal (mVal k) ≤ numColorings (coverOfAssign (Pours k)) :=
    Nat.sInf_le ⟨coverOfAssign (Pours k), (coverOfAssign_isFullCover (Pours k)).1, rfl⟩
  have hk_eq : kCanonicalDPColorFn Gfinal (Kfinal : Set Vfinal) (mVal k) = numColorings Hopt := hOpt_eq.symm
  omega
