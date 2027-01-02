import OMAStatements.S_arxiv_1806_01163_c3
import Mathlib

/-!
Proof of Eberhard's conjecture (Section 4 of https://arxiv.org/abs/1806.01163)
for any two nonempty closed bounded convex sets in a nontrivial real Hilbert
space. The predicate `StronglyExposingProjection` comes from
`arxiv-1806.01163-c2`.

Idea: start from the quadratic functional
`H0 b0 (p, q) = (3/2) * ‖p + q‖ ^ 2 - (1/2) * ‖p - q‖ ^ 2 + 2 * ⟪b0, p + q⟫`
with `‖b0‖ = 3 * R + 1` (where `R` bounds norms on `C₁ ∪ C₂`). Run a
Borwein-Preiss style recursive perturbation subtracting `lam j * ‖p + q - s j‖ ^ 2`
with `∑' j, lam j = 1/2`. Then `s k = p k + q k` is Cauchy; the limit functional
has exact form `‖p + q‖ ^ 2 - (1/2) * ‖p - q‖ ^ 2 + 2 * ⟪b, p + q⟫ - c0`, so the
parallelogram law and convexity of `C₁`, `C₂` make `p k - q k` Cauchy as well.
The limit `(p*, q*) ∈ C₁ × C₂` maximizes the limit functional, and
`x = (3/2) • (p* + q*) + b` strongly exposes `p*` in `C₁` and `q*` in `C₂`
with quadratic exposure margin.
-/

namespace OMA.P_arxiv_1806_01163_c3

open OMA.S_arxiv_1806_01163_c3 Filter Set Metric
open scoped Topology RealInnerProductSpace

lemma stronglyExposingProjection_of_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {x p : E} (hp : p ∈ C) (hx : x ≠ p)
    (h : ∀ y ∈ C, ‖y - p‖ ^ 2 ≤ 4 * (⟪x - p, p⟫ - ⟪x - p, y⟫)) :
    StronglyExposingProjection C x p := by
  refine ⟨hp, hx, ?_, ?_, ?_⟩
  · intro y hy
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) ?_
    have H := h y hy
    have hn := sq_nonneg ‖y - p‖
    have hxy : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
      have : x - y = (x - p) - (y - p) := by abel
      rw [this, norm_sub_sq_real]
    rw [inner_sub_right] at hxy
    linarith
  · intro y hy
    linarith [h y hy, sq_nonneg ‖y - p‖]
  · intro u hu hlim
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have H := hN n hn
    rw [Real.dist_eq, abs_lt] at H
    rw [dist_eq_norm]
    have hq := h (u n) (hu n)
    have hnn := norm_nonneg (u n - p)
    nlinarith

noncomputable def lam (k : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k

noncomputable def del (k : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ k

lemma lam_pos (k : ℕ) : 0 < lam k := by
  unfold lam
  positivity

lemma del_pos (k : ℕ) : 0 < del k := by
  unfold del
  positivity

lemma hasSum_lam : HasSum lam (1 / 2 : ℝ) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have hv : (1 / 4 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hv] at h
  exact h

lemma summable_lam : Summable lam := hasSum_lam.summable

lemma tsum_lam : ∑' k, lam k = (1 / 2 : ℝ) := hasSum_lam.tsum_eq

lemma hasSum_lam_shift (k : ℕ) : HasSum (fun j => lam (k + j)) (2 * lam k) := by
  have h := hasSum_lam.mul_left ((1 / 2 : ℝ) ^ k)
  have hf : (fun j => (1 / 2 : ℝ) ^ k * lam j) = fun j => lam (k + j) := by
    ext j; unfold lam; rw [pow_add]; ring
  have hv : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) = 2 * lam k := by unfold lam; ring
  rwa [hf, hv] at h

lemma hasSum_del : HasSum del (2 / 7 : ℝ) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have hv : (1 / 4 : ℝ) * (1 - 1 / 8 : ℝ)⁻¹ = 2 / 7 := by norm_num
  rw [hv] at h
  exact h

lemma hasSum_del_shift (k : ℕ) : HasSum (fun j => del (k + j)) ((2 / 7 : ℝ) * (1 / 8 : ℝ) ^ k) := by
  have h := hasSum_del.mul_left ((1 / 8 : ℝ) ^ k)
  have hf : (fun j => (1 / 8 : ℝ) ^ k * del j) = fun j => del (k + j) := by
    ext j; unfold del; rw [pow_add]; ring
  have hv : (1 / 8 : ℝ) ^ k * (2 / 7 : ℝ) = (2 / 7 : ℝ) * (1 / 8 : ℝ) ^ k := by ring
  rwa [hf, hv] at h

lemma sum_del_shift_le (k n : ℕ) :
    ∑ j ∈ Finset.range n, del (k + j) ≤ 2 * lam k * (1 / 4 : ℝ) ^ k := by
  have hsum := hasSum_del_shift k
  have hle : ∑ j ∈ Finset.range n, del (k + j) ≤ ∑' j, del (k + j) :=
    hsum.summable.sum_le_tsum (Finset.range n) (fun j _ => (del_pos _).le)
  rw [hsum.tsum_eq] at hle
  have hpow : (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  have hnn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ k := by positivity
  unfold lam
  rw [hpow] at hle hnn
  nlinarith

lemma parallelogram_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 + ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real]
  ring

section MainConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def H0 (b₀ : E) (r : E × E) : ℝ :=
  (3 / 2 : ℝ) * ‖r.1 + r.2‖ ^ 2 - (1 / 2 : ℝ) * ‖r.1 - r.2‖ ^ 2 + 2 * ⟪b₀, r.1 + r.2⟫

noncomputable def Hstep (b₀ : E) (k : ℕ) (f : ℕ → E × E) (r : E × E) : ℝ :=
  H0 b₀ r - ∑ j ∈ Finset.range k, lam j * ‖r.1 + r.2 - ((f j).1 + (f j).2)‖ ^ 2

lemma Hstep_bddAbove {C₁ C₂ : Set E} {R : ℝ} (hR : ∀ y ∈ C₁ ∪ C₂, ‖y‖ ≤ R)
    (b₀ : E) (k : ℕ) (f : ℕ → E × E) :
    BddAbove (Hstep b₀ k f '' (C₁ ×ˢ C₂)) := by
  refine ⟨(3 / 2 : ℝ) * (2 * R) ^ 2 + 2 * (‖b₀‖ * (2 * R)), ?_⟩
  rintro _ ⟨r, ⟨hr₁, hr₂⟩, rfl⟩
  have h1 : ‖r.1‖ ≤ R := hR r.1 (Or.inl hr₁)
  have h2 : ‖r.2‖ ≤ R := hR r.2 (Or.inr hr₂)
  have hsum : ‖r.1 + r.2‖ ≤ 2 * R := by
    calc ‖r.1 + r.2‖ ≤ ‖r.1‖ + ‖r.2‖ := norm_add_le _ _
    _ ≤ R + R := add_le_add h1 h2
    _ = 2 * R := by ring
  have hsq : ‖r.1 + r.2‖ ^ 2 ≤ (2 * R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hin : ⟪b₀, r.1 + r.2⟫ ≤ ‖b₀‖ * (2 * R) := by
    calc ⟪b₀, r.1 + r.2⟫ ≤ ‖b₀‖ * ‖r.1 + r.2‖ := real_inner_le_norm _ _
    _ ≤ ‖b₀‖ * (2 * R) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
  have hpen : 0 ≤ ∑ j ∈ Finset.range k, lam j * ‖r.1 + r.2 - ((f j).1 + (f j).2)‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (lam_pos j).le (sq_nonneg _)
  unfold Hstep H0
  nlinarith [sq_nonneg ‖r.1 - r.2‖]

lemma exists_near_max {C₁ C₂ : Set E} {R : ℝ} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty)
    (_hR : ∀ y ∈ C₁ ∪ C₂, ‖y‖ ≤ R) (b₀ : E) (k : ℕ) (f : ℕ → E × E) :
    ∃ r ∈ C₁ ×ˢ C₂, sSup (Hstep b₀ k f '' (C₁ ×ˢ C₂)) - del k < Hstep b₀ k f r := by
  have hne : (Hstep b₀ k f '' (C₁ ×ˢ C₂)).Nonempty := (h₁.prod h₂).image _
  have hlt : sSup (Hstep b₀ k f '' (C₁ ×ˢ C₂)) - del k < sSup (Hstep b₀ k f '' (C₁ ×ˢ C₂)) := by
    linarith [del_pos k]
  obtain ⟨_, ⟨r, hr, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨r, hr, hgt⟩

noncomputable def nextPair {C₁ C₂ : Set E} {R : ℝ} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty)
    (hR : ∀ y ∈ C₁ ∪ C₂, ‖y‖ ≤ R) (b₀ : E) (k : ℕ) (f : ℕ → E × E) : E × E :=
  Classical.choose (exists_near_max h₁ h₂ hR b₀ k f)

noncomputable def buildSeq {C₁ C₂ : Set E} {R : ℝ} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty)
    (hR : ∀ y ∈ C₁ ∪ C₂, ‖y‖ ≤ R) (b₀ : E) : ℕ → (ℕ → E × E)
  | 0 => fun _ => (h₁.some, h₂.some)
  | k + 1 => Function.update (buildSeq h₁ h₂ hR b₀ k) k
      (nextPair h₁ h₂ hR b₀ k (buildSeq h₁ h₂ hR b₀ k))

lemma buildSeq_stable {C₁ C₂ : Set E} {R : ℝ} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty)
    (hR : ∀ y ∈ C₁ ∪ C₂, ‖y‖ ≤ R) (b₀ : E) {j k m : ℕ} (hjk : j < k) (hkm : k ≤ m) :
    buildSeq h₁ h₂ hR b₀ m j = buildSeq h₁ h₂ hR b₀ k j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; rfl
    · have hkm' : k ≤ m := by omega
      have hjm : j ≠ m := by omega
      rw [buildSeq, Function.update_of_ne hjm, ih hkm']

lemma Hstep_eq_of_eq {b₀ : E} {k : ℕ} {f g : ℕ → E × E} (h : ∀ j < k, f j = g j) (r : E × E) :
    Hstep b₀ k f r = Hstep b₀ k g r := by
  unfold Hstep
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [h j hj]

end MainConstruction

end OMA.P_arxiv_1806_01163_c3

open OMA.S_arxiv_1806_01163_c3 OMA.P_arxiv_1806_01163_c3 Filter Set Metric
open scoped Topology RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_01163_c3.main := by
  intro E _ _ _ _ C₁ C₂ h₁ h₂ hcl₁ hcl₂ hbd₁ hbd₂ hconv₁ hconv₂
  -- Step 1: common norm bound R ≥ 0 and large initial shift b₀
  obtain ⟨R₁, hR₁⟩ := hbd₁.subset_closedBall (0 : E)
  obtain ⟨R₂, hR₂⟩ := hbd₂.subset_closedBall (0 : E)
  let R : ℝ := max 0 (max R₁ R₂)
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hR : ∀ y ∈ C₁ ∪ C₂, ‖y‖ ≤ R := by
    intro y hy
    rcases hy with hy | hy
    · have := hR₁ hy
      rw [mem_closedBall, dist_zero_right] at this
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have := hR₂ hy
      rw [mem_closedBall, dist_zero_right] at this
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let b₀ : E := ((3 * R + 1) / ‖v‖) • v
  have hb₀_norm : ‖b₀‖ = 3 * R + 1 := by
    dsimp [b₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hvn),
      div_mul_cancel₀ _ hvn.ne']
  -- Step 2: recursive Borwein-Preiss sequence
  let F := buildSeq h₁ h₂ hR b₀
  let seq : ℕ → E × E := fun k => F (k + 1) k
  let p : ℕ → E := fun k => (seq k).1
  let q : ℕ → E := fun k => (seq k).2
  let s : ℕ → E := fun k => p k + q k
  let d : ℕ → E := fun k => p k - q k
  have hF_eq : ∀ k j, j < k → F k j = seq j := fun k j hjk =>
    buildSeq_stable h₁ h₂ hR b₀ (Nat.lt_succ_self j) hjk
  have hseq_mem : ∀ k, seq k ∈ C₁ ×ˢ C₂ := fun k => by
    have hspec := Classical.choose_spec (exists_near_max h₁ h₂ hR b₀ k (F k))
    change F (k + 1) k ∈ C₁ ×ˢ C₂
    dsimp [F]
    rw [buildSeq, Function.update_self]
    exact hspec.1
  have hp_mem : ∀ k, p k ∈ C₁ := fun k => (hseq_mem k).1
  have hq_mem : ∀ k, q k ∈ C₂ := fun k => (hseq_mem k).2
  have hs_bound : ∀ k, ‖s k‖ ≤ 2 * R := fun k => by
    calc ‖p k + q k‖ ≤ ‖p k‖ + ‖q k‖ := norm_add_le _ _
    _ ≤ R + R := add_le_add (hR _ (Or.inl (hp_mem k))) (hR _ (Or.inr (hq_mem k)))
    _ = 2 * R := by ring
  let Hk : ℕ → E × E → ℝ := fun k => Hstep b₀ k seq
  let Mk : ℕ → ℝ := fun k => sSup (Hk k '' (C₁ ×ˢ C₂))
  have hHk_eq_F : ∀ k r, Hk k r = Hstep b₀ k (F k) r := fun k r =>
    Hstep_eq_of_eq (fun j hj => (hF_eq k j hj).symm) r
  have hHk_bdd : ∀ k, BddAbove (Hk k '' (C₁ ×ˢ C₂)) := fun k => Hstep_bddAbove hR b₀ k seq
  have hHk_le_Mk : ∀ k r, r ∈ C₁ ×ˢ C₂ → Hk k r ≤ Mk k := fun k r hr =>
    le_csSup (hHk_bdd k) ⟨r, hr, rfl⟩
  have hseq_near : ∀ k, Mk k - del k < Hk k (seq k) := fun k => by
    have hspec := Classical.choose_spec (exists_near_max h₁ h₂ hR b₀ k (F k))
    have hEq : Hk k '' (C₁ ×ˢ C₂) = Hstep b₀ k (F k) '' (C₁ ×ˢ C₂) := by
      ext y; simp [hHk_eq_F]
    have hseq_eq : seq k = nextPair h₁ h₂ hR b₀ k (F k) := by
      change F (k + 1) k = _
      dsimp [F]
      rw [buildSeq, Function.update_self]
    dsimp [Mk]
    rw [hEq, hHk_eq_F, hseq_eq]
    exact hspec.2
  have hHk_succ : ∀ k r, Hk (k + 1) r = Hk k r - lam k * ‖r.1 + r.2 - s k‖ ^ 2 := fun k r => by
    dsimp [Hk, Hstep, s, p, q]
    rw [Finset.sum_range_succ]
    ring
  have hHk_mono : ∀ {k m} r, k ≤ m → Hk m r ≤ Hk k r := by
    intro k m r hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0; exact le_rfl
    | succ m ih =>
      by_cases h : k = m + 1
      · subst h; exact le_rfl
      · have hle : Hk (m + 1) r ≤ Hk m r := by
          rw [hHk_succ]
          have : 0 ≤ lam m * ‖r.1 + r.2 - s m‖ ^ 2 := mul_nonneg (lam_pos m).le (sq_nonneg _)
          linarith
        exact hle.trans (ih (by omega))
  have hMk_step : ∀ k, Mk k - del k < Mk (k + 1) := fun k => by
    have h1 := hseq_near k
    have h2 : Hk (k + 1) (seq k) = Hk k (seq k) := by
      rw [hHk_succ]
      change Hk k (seq k) - lam k * ‖s k - s k‖ ^ 2 = Hk k (seq k)
      rw [sub_self, norm_zero, zero_pow (by norm_num), mul_zero, sub_zero]
    have h3 : Hk (k + 1) (seq k) ≤ Mk (k + 1) := hHk_le_Mk (k + 1) (seq k) (hseq_mem k)
    linarith
  have hMk_gap : ∀ k n, Mk k - Mk (k + n) ≤ ∑ j ∈ Finset.range n, del (k + j) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      have hstep := hMk_step (k + n)
      linarith
  -- Step 3: Cauchy bound for s
  have hs_diff_sq : ∀ k m, k ≤ m → ‖s m - s k‖ ^ 2 ≤ 2 * (1 / 4 : ℝ) ^ k := by
    intro k m hkm
    by_cases heq : k = m
    · subst heq
      rw [sub_self, norm_zero, zero_pow (by norm_num)]
      positivity
    · have hlt : k + 1 ≤ m := by omega
      let n := m - k
      have hm_eq : m = k + n := by omega
      have h1 : Mk k - Mk m ≤ ∑ j ∈ Finset.range n, del (k + j) := by
        rw [hm_eq]; exact hMk_gap k n
      have h2 : Mk m - del m < Hk m (seq m) := hseq_near m
      have h3 : Hk m (seq m) ≤ Hk (k + 1) (seq m) := hHk_mono (seq m) hlt
      have h4 : Hk (k + 1) (seq m) = Hk k (seq m) - lam k * ‖s m - s k‖ ^ 2 := hHk_succ k (seq m)
      have h5 : Hk k (seq m) ≤ Mk k := hHk_le_Mk k (seq m) (hseq_mem m)
      have h6 : (∑ j ∈ Finset.range n, del (k + j)) + del m =
          ∑ j ∈ Finset.range (n + 1), del (k + j) := by
        rw [Finset.sum_range_succ, hm_eq]
      have h7 : ∑ j ∈ Finset.range (n + 1), del (k + j) ≤ 2 * lam k * (1 / 4 : ℝ) ^ k :=
        sum_del_shift_le k (n + 1)
      have h8 : lam k * ‖s m - s k‖ ^ 2 ≤ 2 * lam k * (1 / 4 : ℝ) ^ k := by linarith
      have hlp := lam_pos k
      nlinarith
  have hs_pair_sq : ∀ N n m, N ≤ n → N ≤ m → ‖s n - s m‖ ^ 2 ≤ 8 * (1 / 4 : ℝ) ^ N := by
    intro N n m hn hm
    have htri : ‖s n - s m‖ ≤ ‖s n - s N‖ + ‖s m - s N‖ := by
      calc ‖s n - s m‖ = ‖(s n - s N) - (s m - s N)‖ := by congr 1; abel
      _ ≤ ‖s n - s N‖ + ‖s m - s N‖ := norm_sub_le _ _
    have h1 := hs_diff_sq N n hn
    have h2 := hs_diff_sq N m hm
    have hnn0 := norm_nonneg (s n - s m)
    have hnn1 := norm_nonneg (s n - s N)
    have hnn2 := norm_nonneg (s m - s N)
    nlinarith [sq_nonneg (‖s n - s N‖ - ‖s m - s N‖)]
  -- Step 4: limit functional Hinf and its exact algebraic form
  have hsum_lam_s_norm : Summable (fun j => ‖lam j • s j‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      (summable_lam.mul_right (2 * R))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lam_pos j)]
    exact mul_le_mul_of_nonneg_left (hs_bound j) (lam_pos j).le
  have hsum_lam_s : Summable (fun j => lam j • s j) := hsum_lam_s_norm.of_norm
  have hsum_lam_snorm : Summable (fun j => lam j * ‖s j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (lam_pos j).le (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hs_bound j) 2) (lam_pos j).le)
      (summable_lam.mul_right ((2 * R) ^ 2))
  have hsum_pen : ∀ u : E, Summable (fun j => lam j * ‖u - s j‖ ^ 2) := fun u => by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (lam_pos j).le (sq_nonneg _))
      (fun j => ?_) (summable_lam.mul_right ((‖u‖ + 2 * R) ^ 2))
    refine mul_le_mul_of_nonneg_left ?_ (lam_pos j).le
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖u - s j‖ ≤ ‖u‖ + ‖s j‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + 2 * R := add_le_add le_rfl (hs_bound j)
  let b : E := b₀ + ∑' j, lam j • s j
  let c₀ : ℝ := ∑' j, lam j * ‖s j‖ ^ 2
  let Hinf : E × E → ℝ := fun r => H0 b₀ r - ∑' j, lam j * ‖r.1 + r.2 - s j‖ ^ 2
  have hHinf_eq : ∀ r : E × E,
      Hinf r = ‖r.1 + r.2‖ ^ 2 - (1 / 2 : ℝ) * ‖r.1 - r.2‖ ^ 2 + 2 * ⟪b, r.1 + r.2⟫ - c₀ := by
    intro r
    set u := r.1 + r.2
    have h1 : HasSum (fun j => lam j * ‖u‖ ^ 2) ((1 / 2 : ℝ) * ‖u‖ ^ 2) :=
      hasSum_lam.mul_right (‖u‖ ^ 2)
    have h2 : HasSum (fun j => 2 * (lam j * ⟪u, s j⟫)) (2 * ⟪u, ∑' j, lam j • s j⟫) := by
      have hinner := ((innerSL ℝ u).hasSum hsum_lam_s.hasSum).mul_left (2 : ℝ)
      have hfun : (fun j => 2 * (innerSL ℝ u) (lam j • s j)) = fun j => 2 * (lam j * ⟪u, s j⟫) := by
        ext j; simp
      rwa [hfun] at hinner
    have h3 : HasSum (fun j => lam j * ‖s j‖ ^ 2) c₀ := hsum_lam_snorm.hasSum
    have hcomb : HasSum (fun j => lam j * ‖u - s j‖ ^ 2)
        ((1 / 2 : ℝ) * ‖u‖ ^ 2 - 2 * ⟪u, ∑' j, lam j • s j⟫ + c₀) := by
      have hraw := (h1.sub h2).add h3
      have hfun : (fun j => lam j * ‖u‖ ^ 2 - 2 * (lam j * ⟪u, s j⟫) + lam j * ‖s j‖ ^ 2) =
          fun j => lam j * ‖u - s j‖ ^ 2 := by
        ext j; rw [norm_sub_sq_real]; ring
      rwa [hfun] at hraw
    dsimp [Hinf, H0]
    rw [hcomb.tsum_eq]
    have hinner_b : ⟪b, u⟫ = ⟪b₀, u⟫ + ⟪u, ∑' j, lam j • s j⟫ := by
      dsimp [b]
      rw [inner_add_left b₀ (∑' j, lam j • s j) u, real_inner_comm (∑' j, lam j • s j) u]
    change (3 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖r.1 - r.2‖ ^ 2 + 2 * ⟪b₀, u⟫ -
      ((1 / 2 : ℝ) * ‖u‖ ^ 2 - 2 * ⟪u, ∑' j, lam j • s j⟫ + c₀) =
      ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖r.1 - r.2‖ ^ 2 + 2 * ⟪b, u⟫ - c₀
    rw [hinner_b]
    ring
  -- Step 5: Hinf ≤ Hk, supremum Minf, and maximizing bound for seq
  have hHinf_le_Hk : ∀ k r, Hinf r ≤ Hk k r := fun k r => by
    dsimp [Hinf, Hk, Hstep]
    have hle : ∑ j ∈ Finset.range k, lam j * ‖r.1 + r.2 - s j‖ ^ 2 ≤
        ∑' j, lam j * ‖r.1 + r.2 - s j‖ ^ 2 :=
      (hsum_pen (r.1 + r.2)).sum_le_tsum (Finset.range k)
        (fun j _ => mul_nonneg (lam_pos j).le (sq_nonneg _))
    linarith
  have hHinf_bdd : BddAbove (Hinf '' (C₁ ×ˢ C₂)) := by
    obtain ⟨U, hU⟩ := hHk_bdd 0
    refine ⟨U, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (hHinf_le_Hk 0 r).trans (hU ⟨r, hr, rfl⟩)
  let Minf : ℝ := sSup (Hinf '' (C₁ ×ˢ C₂))
  have hHinf_le_Minf : ∀ r, r ∈ C₁ ×ˢ C₂ → Hinf r ≤ Minf := fun r hr =>
    le_csSup hHinf_bdd ⟨r, hr, rfl⟩
  have hMinf_le_Mk : ∀ k, Minf ≤ Mk k := fun k => by
    refine csSup_le ((h₁.prod h₂).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (hHinf_le_Hk k r).trans (hHk_le_Mk k r hr)
  have hMinf_gap : ∀ k, Minf - Hinf (seq k) ≤ 2 * (1 / 8 : ℝ) ^ k := fun k => by
    have hsplit : ∑ i ∈ Finset.range k, lam i * ‖s k - s i‖ ^ 2 +
        ∑' j, lam (k + j) * ‖s k - s (k + j)‖ ^ 2 = ∑' i, lam i * ‖s k - s i‖ ^ 2 := by
      simpa [Nat.add_comm] using (hsum_pen (s k)).sum_add_tsum_nat_add k
    have hdiff : Hk k (seq k) - Hinf (seq k) =
        ∑' j, lam (k + j) * ‖s k - s (k + j)‖ ^ 2 := by
      change (H0 b₀ (seq k) - ∑ i ∈ Finset.range k, lam i * ‖s k - s i‖ ^ 2) -
        (H0 b₀ (seq k) - ∑' i, lam i * ‖s k - s i‖ ^ 2) = _
      linarith
    have htail_le : ∑' j, lam (k + j) * ‖s k - s (k + j)‖ ^ 2 ≤ (1 / 8 : ℝ) ^ k := by
      have hdom : Summable (fun j => lam (k + j) * (2 * (1 / 4 : ℝ) ^ k)) :=
        (hasSum_lam_shift k).summable.mul_right _
      have hts : ∑' j, lam (k + j) * ‖s k - s (k + j)‖ ^ 2 ≤
          ∑' j, lam (k + j) * (2 * (1 / 4 : ℝ) ^ k) := by
        refine ((hsum_pen (s k)).comp_injective (add_right_injective k)).tsum_le_tsum ?_ hdom
        intro j
        refine mul_le_mul_of_nonneg_left ?_ (lam_pos _).le
        rw [norm_sub_rev]
        exact hs_diff_sq k (k + j) (Nat.le_add_right k j)
      have heval : ∑' j, lam (k + j) * (2 * (1 / 4 : ℝ) ^ k) = (1 / 8 : ℝ) ^ k := by
        rw [tsum_mul_right, (hasSum_lam_shift k).tsum_eq]
        unfold lam
        have hpow : (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 8 : ℝ) ^ k := by
          rw [← mul_pow]; norm_num
        linarith
      linarith
    have hMk_le := hMinf_le_Mk k
    have hnear := hseq_near k
    have hdel : del k = (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ k := rfl
    have hpow_nn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ k := by positivity
    linarith
  -- Step 6: Cauchy bound for d = p - q via convexity and parallelogram law
  have hd_pair_sq : ∀ N n m, N ≤ n → N ≤ m → ‖d n - d m‖ ^ 2 ≤ 32 * (1 / 4 : ℝ) ^ N := by
    intro N n m hn hm
    let pbar : E := (1 / 2 : ℝ) • p n + (1 / 2 : ℝ) • p m
    let qbar : E := (1 / 2 : ℝ) • q n + (1 / 2 : ℝ) • q m
    have hpbar : pbar ∈ C₁ := hconv₁ (hp_mem n) (hp_mem m) (by norm_num) (by norm_num) (by norm_num)
    have hqbar : qbar ∈ C₂ := hconv₂ (hq_mem n) (hq_mem m) (by norm_num) (by norm_num) (by norm_num)
    have hmid_le : Hinf (pbar, qbar) ≤ Minf := hHinf_le_Minf (pbar, qbar) ⟨hpbar, hqbar⟩
    have hsum_mid : pbar + qbar = (1 / 2 : ℝ) • (s n + s m) := by
      dsimp [pbar, qbar, s]; rw [smul_add, smul_add, smul_add]; abel
    have hdif_mid : pbar - qbar = (1 / 2 : ℝ) • (d n + d m) := by
      dsimp [pbar, qbar, d]; rw [smul_add, smul_sub, smul_sub]; abel
    have hpar_s := parallelogram_half (s n) (s m)
    have hpar_d := parallelogram_half (d n) (d m)
    have hhalf_s : ‖(1 / 2 : ℝ) • (s n - s m)‖ ^ 2 = (1 / 4 : ℝ) * ‖s n - s m‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
      ring
    have hhalf_d : ‖(1 / 2 : ℝ) • (d n - d m)‖ ^ 2 = (1 / 4 : ℝ) * ‖d n - d m‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
      ring
    have hHin := hHinf_eq (pbar, qbar)
    have hHn := hHinf_eq (seq n)
    have hHm := hHinf_eq (seq m)
    have hinner_mid : ⟪b, pbar + qbar⟫ = (1 / 2 : ℝ) * (⟪b, s n⟫ + ⟪b, s m⟫) := by
      rw [hsum_mid, real_inner_smul_right, inner_add_right]
    rw [hsum_mid, hdif_mid] at hHin
    have hident : (1 / 8 : ℝ) * ‖d n - d m‖ ^ 2 =
        Hinf (pbar, qbar) - (1 / 2 : ℝ) * Hinf (seq n) - (1 / 2 : ℝ) * Hinf (seq m) +
          (1 / 4 : ℝ) * ‖s n - s m‖ ^ 2 := by
      have hHn' : Hinf (seq n) = ‖s n‖ ^ 2 - (1 / 2 : ℝ) * ‖d n‖ ^ 2 + 2 * ⟪b, s n⟫ - c₀ := hHn
      have hHm' : Hinf (seq m) = ‖s m‖ ^ 2 - (1 / 2 : ℝ) * ‖d m‖ ^ 2 + 2 * ⟪b, s m⟫ - c₀ := hHm
      have hHin' : Hinf (pbar, qbar) =
          ‖(1 / 2 : ℝ) • (s n + s m)‖ ^ 2 - (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (d n + d m)‖ ^ 2 +
            2 * ((1 / 2 : ℝ) * (⟪b, s n⟫ + ⟪b, s m⟫)) - c₀ := by
        rw [hHin, ← hsum_mid, hinner_mid]
      linarith
    have hgn : Minf - Hinf (seq n) ≤ 2 * (1 / 8 : ℝ) ^ N :=
      (hMinf_gap n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num))
    have hgm : Minf - Hinf (seq m) ≤ 2 * (1 / 8 : ℝ) ^ N :=
      (hMinf_gap m).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by norm_num))
    have hsp := hs_pair_sq N n m hn hm
    have h84 : (1 / 8 : ℝ) ^ N ≤ (1 / 4 : ℝ) ^ N :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) N
    linarith
  -- Step 7: convergence of s, d, p, q and attainment of the maximum
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε ^ 2 / 8)
      (by norm_num : (1 / 4 : ℝ) < 1)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hsq := hs_pair_sq N n m hn hm
    have hnn := norm_nonneg (s n - s m)
    nlinarith
  have hd_cauchy : CauchySeq d := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε ^ 2 / 32)
      (by norm_num : (1 / 4 : ℝ) < 1)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hsq := hd_pair_sq N n m hn hm
    have hnn := norm_nonneg (d n - d m)
    nlinarith
  obtain ⟨sStar, hsStar⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  obtain ⟨dStar, hdStar⟩ := cauchySeq_tendsto_of_complete hd_cauchy
  let pStar : E := (1 / 2 : ℝ) • (sStar + dStar)
  let qStar : E := (1 / 2 : ℝ) • (sStar - dStar)
  have hp_tend : Tendsto p atTop (𝓝 pStar) := by
    have h := (hsStar.add hdStar).const_smul (1 / 2 : ℝ)
    refine h.congr fun n => ?_
    dsimp [s, d]
    rw [show p n + q n + (p n - q n) = (2 : ℝ) • p n by rw [two_smul]; abel, smul_smul]
    norm_num
  have hq_tend : Tendsto q atTop (𝓝 qStar) := by
    have h := (hsStar.sub hdStar).const_smul (1 / 2 : ℝ)
    refine h.congr fun n => ?_
    dsimp [s, d]
    rw [show p n + q n - (p n - q n) = (2 : ℝ) • q n by rw [two_smul]; abel, smul_smul]
    norm_num
  have hpStar_mem : pStar ∈ C₁ := hcl₁.mem_of_tendsto hp_tend (Eventually.of_forall hp_mem)
  have hqStar_mem : qStar ∈ C₂ := hcl₂.mem_of_tendsto hq_tend (Eventually.of_forall hq_mem)
  have hHinf_cont : Continuous Hinf := by
    have hfun : Hinf = fun r : E × E =>
        ‖r.1 + r.2‖ ^ 2 - (1 / 2 : ℝ) * ‖r.1 - r.2‖ ^ 2 + 2 * ⟪b, r.1 + r.2⟫ - c₀ :=
      funext hHinf_eq
    rw [hfun]
    fun_prop
  have hHinf_tend1 : Tendsto (fun n => Hinf (seq n)) atTop (𝓝 (Hinf (pStar, qStar))) :=
    (hHinf_cont.tendsto (pStar, qStar)).comp (hp_tend.prodMk_nhds hq_tend)
  have hHinf_tend2 : Tendsto (fun n => Hinf (seq n)) atTop (𝓝 Minf) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => Minf - 2 * (1 / 8 : ℝ) ^ n) (h := fun _ => Minf) ?_ tendsto_const_nhds
      (fun n => by linarith [hMinf_gap n]) (fun n => hHinf_le_Minf (seq n) (hseq_mem n))
    have hpow : Tendsto (fun n => (1 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub (hpow.const_mul (2 : ℝ))
  have hHinf_max_eq : Hinf (pStar, qStar) = Minf := tendsto_nhds_unique hHinf_tend1 hHinf_tend2
  have hHinf_max : ∀ r ∈ C₁ ×ˢ C₂, Hinf r ≤ Hinf (pStar, qStar) := fun r hr => by
    rw [hHinf_max_eq]; exact hHinf_le_Minf r hr
  -- Step 8: construct x and verify StronglyExposingProjection for both sets
  let x : E := (3 / 2 : ℝ) • (pStar + qStar) + b
  have hb_shift_norm : ‖∑' j, lam j • s j‖ ≤ R := by
    calc ‖∑' j, lam j • s j‖ ≤ ∑' j, ‖lam j • s j‖ :=
          norm_tsum_le_tsum_norm hsum_lam_s_norm
    _ ≤ ∑' j, lam j * (2 * R) := by
          refine hsum_lam_s_norm.tsum_le_tsum (fun j => ?_) (summable_lam.mul_right (2 * R))
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lam_pos j)]
          exact mul_le_mul_of_nonneg_left (hs_bound j) (lam_pos j).le
    _ = R := by rw [tsum_mul_right, tsum_lam]; ring
  have hpStar_norm : ‖pStar‖ ≤ R := hR pStar (Or.inl hpStar_mem)
  have hqStar_norm : ‖qStar‖ ≤ R := hR qStar (Or.inr hqStar_mem)
  have hx_sub_p : x - pStar = (1 / 2 : ℝ) • pStar + (3 / 2 : ℝ) • qStar + b := by
    dsimp [x]
    module
  have hx_sub_q : x - qStar = (3 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • qStar + b := by
    dsimp [x]
    module
  have hx_ne_p : x ≠ pStar := by
    intro heq
    have h0 : ‖x - pStar‖ = 0 := by rw [heq, sub_self, norm_zero]
    have htri : ‖b₀‖ ≤ ‖x - pStar‖ + ‖(1 / 2 : ℝ) • pStar + (3 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖ := by
      calc ‖b₀‖ = ‖(x - pStar) - ((1 / 2 : ℝ) • pStar + (3 / 2 : ℝ) • qStar + ∑' j, lam j • s j)‖ := by
            congr 1; rw [hx_sub_p]; dsimp [b]; abel
      _ ≤ ‖x - pStar‖ + ‖(1 / 2 : ℝ) • pStar + (3 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖ :=
            norm_sub_le _ _
    have hrem : ‖(1 / 2 : ℝ) • pStar + (3 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖ ≤ 3 * R := by
      have hs1 : ‖(1 / 2 : ℝ) • pStar‖ = (1 / 2 : ℝ) * ‖pStar‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs2 : ‖(3 / 2 : ℝ) • qStar‖ = (3 / 2 : ℝ) * ‖qStar‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      calc ‖(1 / 2 : ℝ) • pStar + (3 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖
          ≤ ‖(1 / 2 : ℝ) • pStar + (3 / 2 : ℝ) • qStar‖ + ‖∑' j, lam j • s j‖ := norm_add_le _ _
      _ ≤ ‖(1 / 2 : ℝ) • pStar‖ + ‖(3 / 2 : ℝ) • qStar‖ + ‖∑' j, lam j • s j‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ = (1 / 2 : ℝ) * ‖pStar‖ + (3 / 2 : ℝ) * ‖qStar‖ + ‖∑' j, lam j • s j‖ := by
            rw [hs1, hs2]
      _ ≤ 3 * R := by linarith
    linarith
  have hx_ne_q : x ≠ qStar := by
    intro heq
    have h0 : ‖x - qStar‖ = 0 := by rw [heq, sub_self, norm_zero]
    have htri : ‖b₀‖ ≤ ‖x - qStar‖ + ‖(3 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖ := by
      calc ‖b₀‖ = ‖(x - qStar) - ((3 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • qStar + ∑' j, lam j • s j)‖ := by
            congr 1; rw [hx_sub_q]; dsimp [b]; abel
      _ ≤ ‖x - qStar‖ + ‖(3 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖ :=
            norm_sub_le _ _
    have hrem : ‖(3 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖ ≤ 3 * R := by
      have hs1 : ‖(3 / 2 : ℝ) • pStar‖ = (3 / 2 : ℝ) * ‖pStar‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      have hs2 : ‖(1 / 2 : ℝ) • qStar‖ = (1 / 2 : ℝ) * ‖qStar‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc ‖(3 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • qStar + ∑' j, lam j • s j‖
          ≤ ‖(3 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • qStar‖ + ‖∑' j, lam j • s j‖ := norm_add_le _ _
      _ ≤ ‖(3 / 2 : ℝ) • pStar‖ + ‖(1 / 2 : ℝ) • qStar‖ + ‖∑' j, lam j • s j‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ = (3 / 2 : ℝ) * ‖pStar‖ + (1 / 2 : ℝ) * ‖qStar‖ + ‖∑' j, lam j • s j‖ := by
            rw [hs1, hs2]
      _ ≤ 3 * R := by linarith
    linarith
  refine ⟨x, pStar, qStar,
    stronglyExposingProjection_of_quad hpStar_mem hx_ne_p fun y hy => ?_,
    stronglyExposingProjection_of_quad hqStar_mem hx_ne_q fun z hz => ?_⟩
  · have H := hHinf_max (y, qStar) ⟨hy, hqStar_mem⟩
    rw [hHinf_eq (y, qStar), hHinf_eq (pStar, qStar)] at H
    rw [hx_sub_p]
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm qStar y,
      real_inner_comm qStar pStar, real_inner_comm y pStar] at H ⊢
    linarith
  · have H := hHinf_max (pStar, z) ⟨hpStar_mem, hz⟩
    rw [hHinf_eq (pStar, z), hHinf_eq (pStar, qStar)] at H
    rw [hx_sub_q]
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm z qStar] at H ⊢
    linarith
