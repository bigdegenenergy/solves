import OMAStatements.S_arxiv_2007_06325_c3
import Mathlib

/-!
Proof of unrestricted correctness of the approximate double description method
(Algorithm 2 of arXiv:2007.06325) in every dimension `d ≥ 1`.

Reuses the basic `dotL` / `poly_convex` setup style from `arxiv-2007.06325-c2`.
For `d = 1`, correctness follows directly by maintaining lower and upper bounding nodes.
For `d = r + 2 ≥ 2`, we maintain an abstract mod-2 `(r + 1)`-cell cycle `Z` whose
geometric realization is homologous in `ℝ^(r + 2) \ int(P)` to the boundary of the initial
simplex `(1 + ε/2) S`, and conclude via an elementary mod-2 ray-crossing parity argument.
-/

namespace OMA.P_arxiv_2007_06325_c3

open OMA.S_arxiv_2007_06325_c3
open scoped BigOperators

section Basic

variable {d : ℕ}

noncomputable def dotL (a : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := by simp [dotProduct_smul]

theorem poly_convex (A : ℕ → Fin d → ℝ) (n : ℕ) (t : ℝ) : Convex ℝ (Poly A n t) := by
  have h : Poly A n t = ⋂ i : ℕ, ⋂ _ : i < n, {x | dotL (A i) x ≤ t} := by
    ext x; simp only [Set.mem_iInter]; rfl
  rw [h]
  exact convex_iInter fun i => convex_iInter fun _ => convex_halfSpace_le (dotL (A i)).isLinear t

theorem halfspace_ge_convex (a : Fin d → ℝ) (t : ℝ) : Convex ℝ {x : Fin d → ℝ | t ≤ a ⬝ᵥ x} :=
  convex_halfSpace_ge (dotL a).isLinear t

def KSet (A : ℕ → Fin d → ℝ) (I : Finset ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ j ∈ I, 1 ≤ A j ⬝ᵥ x}

theorem KSet_convex (A : ℕ → Fin d → ℝ) (I : Finset ℕ) : Convex ℝ (KSet A I) := by
  have h : KSet A I = ⋂ j ∈ I, {x | 1 ≤ A j ⬝ᵥ x} := by
    ext x; simp [KSet]
  rw [h]
  exact convex_iInter fun j => convex_iInter fun _ => halfspace_ge_convex (A j) 1

theorem KSet_anti {A : ℕ → Fin d → ℝ} {I J : Finset ℕ} (h : I ⊆ J) : KSet A J ⊆ KSet A I :=
  fun _ hx j hj => hx j (h hj)

theorem KSet_insert (A : ℕ → Fin d → ℝ) (i : ℕ) (I : Finset ℕ) :
    KSet A (insert i I) = {x | 1 ≤ A i ⬝ᵥ x} ∩ KSet A I := by
  ext x
  simp [KSet]

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

theorem finsupp_zmod2_add_self {α : Type*} (f : α →₀ ZMod 2) : f + f = 0 := by
  ext a
  simp [zmod2_add_self]

theorem finsupp_zmod2_eq_sum {α : Type*} (f : α →₀ ZMod 2) :
    f = ∑ a ∈ f.support, Finsupp.single a (1 : ZMod 2) := by
  ext a
  rw [Finsupp.finsetSum_apply]
  by_cases h : a ∈ f.support
  · rw [Finset.sum_eq_single a]
    · rw [Finsupp.single_eq_same]
      exact zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.1 h)
    · intro b _ hba; exact Finsupp.single_eq_of_ne hba.symm
    · intro ha; exact absurd h ha
  · rw [Finsupp.notMem_support_iff.1 h]
    symm
    exact Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne (fun hab => h (hab ▸ hb))

theorem sum_zmod2_involution {α β : Type*} [AddCommGroup β] (h2 : ∀ b : β, b + b = 0)
    (s : Finset α) (f : α → β) (g : α → α)
    (hg_mem : ∀ a ∈ s, g a ∈ s) (hg_inv : ∀ a ∈ s, g (g a) = a)
    (hg_ne : ∀ a ∈ s, g a ≠ a) (hg_eq : ∀ a ∈ s, f (g a) = f a) :
    ∑ a ∈ s, f a = 0 := by
  refine Finset.sum_involution (fun a _ => g a) ?_ ?_ hg_mem hg_inv
  · intro a ha; rw [hg_eq a ha]; exact h2 (f a)
  · intro a ha _; exact hg_ne a ha

end Basic

/-! Case `d = 1` -/

section DimOne

theorem dim_one_correct (A : ℕ → Fin 1 → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ n s, Run A ε n s → Correct A ε n s := by
  suffices h : ∀ n s, Run A ε n s →
      (∀ v ∈ s.V, s.coord v ∈ Poly A n (1 + ε)) ∧
      (∀ x ∈ Poly A n 1, (∃ u ∈ s.V, s.coord u 0 ≤ x 0) ∧ (∃ w ∈ s.V, x 0 ≤ s.coord w 0)) by
    intro n s hr
    obtain ⟨hup, hlo⟩ := h n s hr
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨⟨u, hu, hux⟩, ⟨w, hw, hxw⟩⟩ := hlo x hx
      have hseg : x ∈ segment ℝ (s.coord u) (s.coord w) := by
        by_cases heq : s.coord u 0 = s.coord w 0
        · have hx' : x = s.coord u := by
            ext i; fin_cases i; change x 0 = s.coord u 0; linarith
          rw [hx']; exact left_mem_segment ℝ _ _
        · have hlt : s.coord u 0 < s.coord w 0 := lt_of_le_of_ne (le_trans hux hxw) heq
          let t : ℝ := (x 0 - s.coord u 0) / (s.coord w 0 - s.coord u 0)
          refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
          · dsimp [t]
            rw [sub_nonneg, div_le_one (sub_pos.2 hlt)]
            linarith
          · exact div_nonneg (sub_nonneg.2 hux) (sub_nonneg.2 hlt.le)
          · ext i; fin_cases i
            change (1 - t) * s.coord u 0 + t * s.coord w 0 = x 0
            dsimp only [t]
            field_simp [ne_of_gt (sub_pos.2 hlt)]
            ring
      have hsub := (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (show s.coord u ∈ s.coord '' (s.V : Set ℕ) from ⟨u, hu, rfl⟩))
        (subset_convexHull ℝ _ (show s.coord w ∈ s.coord '' (s.V : Set ℕ) from ⟨w, hw, rfl⟩))
      exact hsub hseg
    · refine convexHull_min ?_ (poly_convex A n (1 + ε))
      rintro _ ⟨v, hv, rfl⟩
      exact hup v hv
  intro n s hr
  induction hr with
  | init s hI =>
    obtain ⟨u, -, hS, -, hV, hci⟩ := hI
    have him : s.coord '' (s.V : Set ℕ) = Set.range u := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩
        rw [Finset.mem_coe, hV, Finset.mem_range] at hv
        exact ⟨⟨v, hv⟩, (hci ⟨v, hv⟩).1.symm⟩
      · rintro ⟨j, rfl⟩
        refine ⟨j, ?_, (hci j).1⟩
        rw [Finset.mem_coe, hV, Finset.mem_range]; exact j.2
    refine ⟨?_, ?_⟩
    · intro v hv
      have hv' : s.coord v ∈ Poly A 2 (1 + ε / 2) := by
        rw [hS, ← him]
        exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
      intro i hi; have := hv' i hi; linarith
    · intro x hx
      have hx' : x ∈ convexHull ℝ (s.coord '' (s.V : Set ℕ)) := by
        rw [him, ← hS]
        intro i hi; have := hx i hi; linarith
      obtain ⟨ι, _, w, z, hw0, hw1, hz, hzy⟩ := mem_convexHull_iff_exists_fintype.1 hx'
      constructor
      · by_contra hno
        push Not at hno
        have hlt : ∀ i, w i * x 0 ≤ w i * z i 0 := fun i => by
          obtain ⟨v, hv, hvz⟩ := hz i
          rw [← hvz]
          exact mul_le_mul_of_nonneg_left (hno v hv).le (hw0 i)
        have hne : ∃ i, 0 < w i := by
          by_contra h0
          push Not at h0
          have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw0 i)
          linarith
        obtain ⟨i₀, hi₀⟩ := hne
        obtain ⟨v₀, hv₀, hv₀z⟩ := hz i₀
        have hstrict : w i₀ * x 0 < w i₀ * z i₀ 0 := by
          rw [← hv₀z]; exact mul_lt_mul_of_pos_left (hno v₀ hv₀) hi₀
        have hsum : ∑ i, w i * x 0 < ∑ i, w i * z i 0 :=
          Finset.sum_lt_sum (fun i _ => hlt i) ⟨i₀, Finset.mem_univ _, hstrict⟩
        have h1 : ∑ i, w i * x 0 = x 0 := by rw [← Finset.sum_mul, hw1, one_mul]
        have h2 : ∑ i, w i * z i 0 = x 0 := by
          have := congr_fun hzy 0
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          exact this
        linarith
      · by_contra hno
        push Not at hno
        have hlt : ∀ i, w i * z i 0 ≤ w i * x 0 := fun i => by
          obtain ⟨v, hv, hvz⟩ := hz i
          rw [← hvz]
          exact mul_le_mul_of_nonneg_left (hno v hv).le (hw0 i)
        have hne : ∃ i, 0 < w i := by
          by_contra h0
          push Not at h0
          have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw0 i)
          linarith
        obtain ⟨i₀, hi₀⟩ := hne
        obtain ⟨v₀, hv₀, hv₀z⟩ := hz i₀
        have hstrict : w i₀ * z i₀ 0 < w i₀ * x 0 := by
          rw [← hv₀z]; exact mul_lt_mul_of_pos_left (hno v₀ hv₀) hi₀
        have hsum : ∑ i, w i * z i 0 < ∑ i, w i * x 0 :=
          Finset.sum_lt_sum (fun i _ => hlt i) ⟨i₀, Finset.mem_univ _, hstrict⟩
        have h1 : ∑ i, w i * x 0 = x 0 := by rw [← Finset.sum_mul, hw1, one_mul]
        have h2 : ∑ i, w i * z i 0 = x 0 := by
          have := congr_fun hzy 0
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          exact this
        linarith
  | step n s s' _ hs ih =>
    obtain ⟨hup, hlo⟩ := ih
    obtain ⟨Vm, V0, Vp, newId, hun, _, _, _, hne, hm, hp, h0, hcm, hc0, hcn, hV'⟩ := hs
    have hsplit : ∀ v ∈ s.V, v ∈ Vm ∨ v ∈ V0 ∨ v ∈ Vp := by
      intro v hv; rw [← hun] at hv; simp only [Finset.mem_union] at hv; tauto
    have hmV : ∀ v ∈ Vm, v ∈ s.V := fun v hv => by rw [← hun]; simp [hv]
    have h0V : ∀ v ∈ V0, v ∈ s.V := fun v hv => by rw [← hun]; simp [hv]
    have hpV : ∀ v ∈ Vp, v ∈ s.V := fun v hv => by rw [← hun]; simp [hv]
    refine ⟨?_, ?_⟩
    · intro v hv
      have hext : ∀ y : Fin 1 → ℝ, y ∈ Poly A n (1 + ε) → A n ⬝ᵥ y ≤ 1 + ε →
          y ∈ Poly A (n + 1) (1 + ε) := by
        intro y hy hy' i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact hy i h
        · exact hy'
      rcases (hV' v).1 hv with hv' | hv' | ⟨u, hu, w, hw, hcard, rfl⟩
      · rw [(hcm v hv').1]
        exact hext _ (hup v (hmV v hv')) (by have := hm v hv'; linarith)
      · rw [(hc0 v hv').1]
        exact hext _ (hup v (h0V v hv')) (h0 v hv').2
      · obtain ⟨hseg, -, hle, -⟩ := hcn u hu w hw hcard
        exact hext _ ((poly_convex A n (1 + ε)).segment_subset (hup u (hmV u hu))
          (hup w (hpV w hw)) hseg) hle
    · intro x hx
      have hxn : x ∈ Poly A n 1 := fun i hi => hx i (Nat.lt_succ_of_lt hi)
      have hax : A n 0 * x 0 ≤ 1 := by
        have := hx n (Nat.lt_succ_self n)
        simpa [dotProduct] using this
      obtain ⟨⟨u, hu, hux⟩, ⟨w, hw, hxw⟩⟩ := hlo x hxn
      obtain ⟨v₀, hv₀⟩ := hne
      constructor
      · rcases hsplit u hu with hu' | hu' | hu'
        · exact ⟨u, (hV' u).2 (Or.inl hu'), by rw [(hcm u hu').1]; exact hux⟩
        · exact ⟨u, (hV' u).2 (Or.inr (Or.inl hu')), by rw [(hc0 u hu').1]; exact hux⟩
        · have hcard : 1 - 1 ≤ (s.idx v₀ ∩ s.idx u).card := Nat.zero_le _
          obtain ⟨-, hge, -, -⟩ := hcn v₀ hv₀ u hu' hcard
          have hau : 1 + ε / 2 < A n 0 * s.coord u 0 := by
            have := hp u hu'; simpa [dotProduct] using this
          have ham : 1 ≤ A n 0 * s'.coord (newId v₀ u) 0 := by
            simpa [dotProduct] using hge
          have ha_neg : A n 0 < 0 := by nlinarith
          refine ⟨newId v₀ u, (hV' _).2 (Or.inr (Or.inr ⟨v₀, hv₀, u, hu', hcard, rfl⟩)), ?_⟩
          nlinarith
      · rcases hsplit w hw with hw' | hw' | hw'
        · exact ⟨w, (hV' w).2 (Or.inl hw'), by rw [(hcm w hw').1]; exact hxw⟩
        · exact ⟨w, (hV' w).2 (Or.inr (Or.inl hw')), by rw [(hc0 w hw').1]; exact hxw⟩
        · have hcard : 1 - 1 ≤ (s.idx v₀ ∩ s.idx w).card := Nat.zero_le _
          obtain ⟨-, hge, -, -⟩ := hcn v₀ hv₀ w hw' hcard
          have haw : 1 + ε / 2 < A n 0 * s.coord w 0 := by
            have := hp w hw'; simpa [dotProduct] using this
          have ham : 1 ≤ A n 0 * s'.coord (newId v₀ w) 0 := by
            simpa [dotProduct] using hge
          have ha_pos : 0 < A n 0 := by nlinarith
          refine ⟨newId v₀ w, (hV' _).2 (Or.inr (Or.inr ⟨v₀, hv₀, w, hw', hcard, rfl⟩)), ?_⟩
          nlinarith

end DimOne

/-! Elementary Mod-2 Simplicial Chains and Ray-Crossing Parity -/

section Simplicial

abbrev SimpChain (d k : ℕ) : Type := (Fin (k + 1) → Fin d → ℝ) →₀ ZMod 2

noncomputable def sbdrySimp {d k : ℕ} (σ : Fin (k + 2) → Fin d → ℝ) : SimpChain d k :=
  ∑ j : Fin (k + 2), Finsupp.single (σ ∘ j.succAbove) (1 : ZMod 2)

noncomputable def sbdry {d k : ℕ} : SimpChain d (k + 1) →+ SimpChain d k :=
  Finsupp.liftAddHom fun σ =>
    { toFun := fun c => c • sbdrySimp σ
      map_zero' := by simp
      map_add' := fun a b => add_smul a b _ }

theorem sbdry_single {d k : ℕ} (σ : Fin (k + 2) → Fin d → ℝ) :
    sbdry (Finsupp.single σ (1 : ZMod 2)) = sbdrySimp σ := by
  simp [sbdry]

private theorem val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2
  · rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h1; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h1; omega
  · rfl

private theorem succAbove_comp_succAbove_swap {k : ℕ} (j : Fin (k + 3)) (r : Fin (k + 2)) :
    (if h : r.castSucc < j then
      (r.castSucc).succAbove ∘ (j.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h))).succAbove
    else
      r.succ.succAbove ∘ (j.castPred (ne_of_lt (lt_of_le_of_lt (not_lt.1 h) r.castSucc_lt_last))).succAbove) =
    j.succAbove ∘ r.succAbove := by
  ext x
  split_ifs with h
  · simp only [Function.comp_apply, val_succAbove_eq, Fin.val_castSucc, Fin.val_pred]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    by_cases h1 : (x : ℕ) < (j : ℕ) - 1 <;> by_cases h2 : (x : ℕ) < (r : ℕ) <;>
      simp only [h1, h2, ↓reduceIte] <;> split_ifs <;> omega
  · simp only [Function.comp_apply, val_succAbove_eq, Fin.val_succ, Fin.coe_castPred]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    by_cases h1 : (x : ℕ) < (j : ℕ) <;> by_cases h2 : (x : ℕ) < (r : ℕ) <;>
      simp only [h1, h2, ↓reduceIte] <;> split_ifs <;> omega

theorem sbdry_sbdry {d k : ℕ} (c : SimpChain d (k + 2)) : sbdry (sbdry c) = 0 := by
  rw [finsupp_zmod2_eq_sum c, map_sum, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [sbdry_single, sbdrySimp, map_sum]
  simp_rw [sbdry_single, sbdrySimp]
  rw [← Finset.sum_product']
  let swap : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun p =>
    if h : p.2.castSucc < p.1 then
      (p.2.castSucc, p.1.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)))
    else
      (p.2.succ, p.1.castPred (ne_of_lt (lt_of_le_of_lt (not_lt.1 h) p.2.castSucc_lt_last)))
  refine sum_zmod2_involution finsupp_zmod2_add_self _ _ swap (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ⟨j, r⟩ _
    dsimp only [swap]
    split_ifs with h1 h2 h3
    · exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h1 h2
      omega
    · ext
      · simp only [Fin.val_succ, Fin.val_pred]
        simp only [Fin.lt_def, Fin.val_castSucc] at h1; omega
      · simp only [Fin.coe_castPred, Fin.val_castSucc]
    · ext
      · simp only [Fin.val_castSucc, Fin.coe_castPred]
      · simp only [Fin.val_pred, Fin.val_succ]; omega
    · exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ] at h1 h3
      omega
  · intro ⟨j, r⟩ _ heq
    dsimp only [swap] at heq
    split_ifs at heq with h
    · have h1 := congr_arg Prod.fst heq
      simp only at h1
      rw [h1] at h
      exact lt_irrefl _ h
    · have h1 := congr_arg Prod.fst heq
      simp only [Fin.ext_iff, Fin.val_succ] at h1
      simp only [Fin.lt_def, Fin.val_castSucc] at h
      omega
  · intro ⟨j, r⟩ _
    dsimp only [swap]
    have hcomp := succAbove_comp_succAbove_swap j r
    split_ifs at hcomp ⊢ with h
    · simp only [Function.comp_assoc, hcomp]
    · simp only [Function.comp_assoc, hcomp]

def consPt {d k : ℕ} (p : Fin d → ℝ) (σ : Fin (k + 1) → Fin d → ℝ) : Fin (k + 2) → Fin d → ℝ :=
  Fin.cons (α := fun _ => Fin d → ℝ) p σ

noncomputable def scone {d k : ℕ} (p : Fin d → ℝ) : SimpChain d k →+ SimpChain d (k + 1) :=
  Finsupp.liftAddHom fun σ =>
    { toFun := fun c => c • Finsupp.single (consPt p σ) (1 : ZMod 2)
      map_zero' := by simp
      map_add' := fun a b => add_smul a b _ }

theorem scone_single {d k : ℕ} (p : Fin d → ℝ) (σ : Fin (k + 1) → Fin d → ℝ) :
    scone p (Finsupp.single σ (1 : ZMod 2)) = Finsupp.single (consPt p σ) (1 : ZMod 2) := by
  simp [scone]

theorem sbdry_scone {d k : ℕ} (p : Fin d → ℝ) (c : SimpChain d (k + 1)) :
    sbdry (scone p c) = c + scone p (sbdry c) := by
  rw [finsupp_zmod2_eq_sum c, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [scone_single, sbdry_single, sbdrySimp, Fin.sum_univ_succ]
  refine congr_arg₂ (· + ·) ?_ ?_
  · exact congr_arg (fun f => Finsupp.single f (1 : ZMod 2)) (funext fun x => by simp [consPt])
  · rw [sbdry_single, sbdrySimp, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [scone_single]
    refine congr_arg (fun f => Finsupp.single f (1 : ZMod 2)) (funext fun x => ?_)
    cases x using Fin.cases with
    | zero =>
      simp only [consPt, Function.comp_apply, Fin.cons_zero]
      have h0 : r.succ.succAbove 0 = 0 := by apply Fin.ext; simp
      rw [h0, Fin.cons_zero]
    | succ y =>
      simp only [consPt, Function.comp_apply, Fin.cons_succ]
      have hs : r.succ.succAbove y.succ = (r.succAbove y).succ := by
        apply Fin.ext; simp only [val_succAbove_eq, Fin.val_succ]; split_ifs <;> omega
      rw [hs, Fin.cons_succ]

def ChainIn {d k : ℕ} (S : Set (Fin d → ℝ)) (c : SimpChain d k) : Prop :=
  ∀ σ ∈ c.support, convexHull ℝ (Set.range σ) ⊆ S

theorem chainIn_zero {d k : ℕ} (S : Set (Fin d → ℝ)) : ChainIn S (0 : SimpChain d k) := by
  intro σ hσ; simp at hσ

theorem chainIn_add {d k : ℕ} {S : Set (Fin d → ℝ)} {c₁ c₂ : SimpChain d k}
    (h₁ : ChainIn S c₁) (h₂ : ChainIn S c₂) : ChainIn S (c₁ + c₂) := by
  intro σ hσ
  rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h
  · exact h₂ σ h

theorem chainIn_sum {d k : ℕ} {ι : Type*} {S : Set (Fin d → ℝ)} (t : Finset ι)
    (f : ι → SimpChain d k) (hf : ∀ i ∈ t, ChainIn S (f i)) :
    ChainIn S (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [chainIn_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact chainIn_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem chainIn_mono {d k : ℕ} {S T : Set (Fin d → ℝ)} (hST : S ⊆ T) {c : SimpChain d k}
    (hc : ChainIn S c) : ChainIn T c :=
  fun σ hσ => Set.Subset.trans (hc σ hσ) hST

theorem chainIn_single {d k : ℕ} {S : Set (Fin d → ℝ)} (hS : Convex ℝ S)
    {σ : Fin (k + 1) → Fin d → ℝ} (hσ : ∀ j, σ j ∈ S) :
    ChainIn S (Finsupp.single σ (1 : ZMod 2)) := by
  intro τ hτ
  have hteq : τ = σ := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
  subst hteq
  refine convexHull_min ?_ hS
  rintro _ ⟨j, rfl⟩
  exact hσ j

theorem chainIn_scone {d k : ℕ} {S : Set (Fin d → ℝ)} (hS : Convex ℝ S) {p : Fin d → ℝ}
    (hp : p ∈ S) {c : SimpChain d k} (hc : ChainIn S c) :
    ChainIn S (scone p c) := by
  rw [finsupp_zmod2_eq_sum c, map_sum]
  refine chainIn_sum _ _ fun σ hσ => ?_
  rw [scone_single]
  refine chainIn_single hS fun j => ?_
  cases j using Fin.cases with
  | zero => simpa [consPt] using hp
  | succ r =>
    simp only [consPt, Fin.cons_succ]
    exact hc σ hσ (subset_convexHull ℝ _ ⟨r, rfl⟩)

noncomputable def coneChain {d k : ℕ} (α : SimpChain d (k + 1)) : SimpChain d (k + 2) :=
  if h : α.support.Nonempty then scone (h.choose 0) α else 0

theorem sbdry_coneChain {d k : ℕ} {α : SimpChain d (k + 1)} (hα : sbdry α = 0) :
    sbdry (coneChain α) = α := by
  unfold coneChain
  split_ifs with h
  · rw [sbdry_scone, hα, map_zero, add_zero]
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    rw [h, map_zero]

theorem chainIn_coneChain {d k : ℕ} {S : Set (Fin d → ℝ)} (hS : Convex ℝ S)
    {α : SimpChain d (k + 1)} (hα : ChainIn S α) :
    ChainIn S (coneChain α) := by
  unfold coneChain
  split_ifs with h
  · have hmem : h.choose 0 ∈ S := hα h.choose h.choose_spec (subset_convexHull ℝ _ ⟨0, rfl⟩)
    exact chainIn_scone hS hmem hα
  · exact chainIn_zero S

def ChainOutside {d : ℕ} (A : ℕ → Fin d → ℝ) (n : ℕ) {k : ℕ} (c : SimpChain d k) : Prop :=
  ∀ σ ∈ c.support, ∃ j < n, convexHull ℝ (Set.range σ) ⊆ {x | 1 ≤ A j ⬝ᵥ x}

theorem chainOutside_zero {d : ℕ} (A : ℕ → Fin d → ℝ) (n : ℕ) {k : ℕ} :
    ChainOutside A n (0 : SimpChain d k) := by
  intro σ hσ; simp at hσ

theorem chainOutside_add {d : ℕ} {A : ℕ → Fin d → ℝ} {n k : ℕ} {c₁ c₂ : SimpChain d k}
    (h₁ : ChainOutside A n c₁) (h₂ : ChainOutside A n c₂) : ChainOutside A n (c₁ + c₂) := by
  intro σ hσ
  rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h
  · exact h₂ σ h

theorem chainOutside_sum {d : ℕ} {ι : Type*} {A : ℕ → Fin d → ℝ} {n k : ℕ} (t : Finset ι)
    (f : ι → SimpChain d k) (hf : ∀ i ∈ t, ChainOutside A n (f i)) :
    ChainOutside A n (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [chainOutside_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact chainOutside_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem chainOutside_mono {d : ℕ} {A : ℕ → Fin d → ℝ} {n n' k : ℕ} (hnn : n ≤ n')
    {c : SimpChain d k} (hc : ChainOutside A n c) : ChainOutside A n' c :=
  fun σ hσ => let ⟨j, hj, hsub⟩ := hc σ hσ; ⟨j, lt_of_lt_of_le hj hnn, hsub⟩

theorem chainOutside_of_chainIn_KSet {d : ℕ} {A : ℕ → Fin d → ℝ} {n k : ℕ} {I : Finset ℕ}
    (hIsub : I ⊆ Finset.range n) (hIne : I.Nonempty) {c : SimpChain d k}
    (hc : ChainIn (KSet A I) c) : ChainOutside A n c := by
  obtain ⟨j, hj⟩ := hIne
  intro σ hσ
  refine ⟨j, Finset.mem_range.1 (hIsub hj), fun x hx => hc σ hσ hx j hj⟩

theorem chainIn_ne_of_chainOutside {d : ℕ} {A : ℕ → Fin d → ℝ} {n k : ℕ}
    {y : Fin d → ℝ} (hy : ∀ j < n, A j ⬝ᵥ y < 1) {c : SimpChain d k}
    (hc : ChainOutside A n c) : ChainIn {x | x ≠ y} c := by
  intro σ hσ x hx hxy
  obtain ⟨j, hj, hsub⟩ := hc σ hσ
  have h1 : 1 ≤ A j ⬝ᵥ y := hxy ▸ hsub hx
  linarith [hy j hj]

/-! Ray-Crossing Parity in `ℝ^{m+1}` -/

def hitsRay {m : ℕ} (y v : Fin (m + 1) → ℝ) (σ : Fin (m + 1) → Fin (m + 1) → ℝ) : Prop :=
  ∃ c : Fin (m + 1) → ℝ, (∀ j, 0 < c j) ∧ ∑ j, c j • (σ j - y) = v

open Classical in
noncomputable def rayParity {m : ℕ} (y v : Fin (m + 1) → ℝ) : SimpChain (m + 1) m →+ ZMod 2 :=
  Finsupp.liftAddHom fun σ =>
    { toFun := fun a => if hitsRay y v σ then a else 0
      map_zero' := by simp
      map_add' := fun a b => by split_ifs <;> simp }

open Classical in
theorem rayParity_single {m : ℕ} (y v : Fin (m + 1) → ℝ) (σ : Fin (m + 1) → Fin (m + 1) → ℝ) :
    rayParity y v (Finsupp.single σ (1 : ZMod 2)) = if hitsRay y v σ then 1 else 0 := by
  simp [rayParity]

def Generic {m : ℕ} (y : Fin (m + 1) → ℝ) (P : Finset (Fin (m + 1) → ℝ))
    (v : Fin (m + 1) → ℝ) : Prop :=
  ∀ s : Finset (Fin (m + 1) → ℝ), s ⊆ P → s.card ≤ m →
    v ∉ Submodule.span ℝ ((fun x => x - y) '' (s : Set (Fin (m + 1) → ℝ)))

private theorem exists_not_mem_indexed_submodules {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : Finset ι) (W : ι → Submodule ℝ E) (hW : ∀ i ∈ t, W i ≠ ⊤) :
    ∃ v : E, ∀ i ∈ t, v ∉ W i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s his ih =>
    obtain ⟨a, ha⟩ := ih fun j hj => hW j (Finset.mem_insert_of_mem hj)
    by_cases haW : a ∈ W i
    · have hWne : W i ≠ ⊤ := hW i (Finset.mem_insert_self _ _)
      obtain ⟨b, hbW⟩ : ∃ b : E, b ∉ W i := by
        by_contra hall; push Not at hall
        exact hWne (Submodule.eq_top_iff'.2 hall)
      have hbad : ∀ j ∈ s, Set.Subsingleton {r : ℝ | a + r • b ∈ W j} := by
        intro j hj r₁ hr₁ r₂ hr₂
        by_contra hne
        have hdiff : (r₁ - r₂) • b ∈ W j := by
          have := (W j).sub_mem hr₁ hr₂
          simpa [sub_smul] using this
        have hbU : b ∈ W j := by
          have := (W j).smul_mem (r₁ - r₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
        have haU : a ∈ W j := by
          have := (W j).sub_mem hr₁ ((W j).smul_mem r₁ hbU)
          simpa using this
        exact ha j hj haU
      have hfin : (insert (0 : ℝ) (⋃ j ∈ s, {r : ℝ | a + r • b ∈ W j})).Finite :=
        (Set.Finite.biUnion s.finite_toSet fun j hj => (hbad j hj).finite).insert 0
      obtain ⟨r, hr⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      refine ⟨a + r • b, ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · intro hmem
        have hrb : r • b ∈ W j := by
          have := (W j).sub_mem hmem haW
          simpa using this
        have hr0 : r ≠ 0 := fun h0 => by rw [h0] at hr; exact hr.2 (Set.mem_insert 0 _)
        have hb' : b ∈ W j := by
          have := (W j).smul_mem r⁻¹ hrb
          rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at this
        exact hbW hb'
      · intro hmem
        exact hr.2 (Set.mem_insert_of_mem 0 (Set.mem_biUnion hjs hmem))
    · refine ⟨a, ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact haW
      · exact ha j hjs

theorem exists_generic {m : ℕ} (y : Fin (m + 1) → ℝ) (P : Finset (Fin (m + 1) → ℝ)) :
    ∃ v : Fin (m + 1) → ℝ, Generic y P v := by
  classical
  let T := P.powerset.filter (fun s => s.card ≤ m)
  let W : Finset (Fin (m + 1) → ℝ) → Submodule ℝ (Fin (m + 1) → ℝ) :=
    fun s => Submodule.span ℝ ((fun x => x - y) '' (s : Set (Fin (m + 1) → ℝ)))
  obtain ⟨v, hv⟩ := exists_not_mem_indexed_submodules T W (by
    intro s hs htop
    have hcard : s.card ≤ m := (Finset.mem_filter.1 hs).2
    have hle : Module.finrank ℝ (W s) ≤ m := by
      have hW : W s = Submodule.span ℝ ((s.image (fun x => x - y)) : Set (Fin (m + 1) → ℝ)) := by
        simp [W, Finset.coe_image]
      have h1 : Module.finrank ℝ (W s) ≤ (s.image (fun x => x - y)).card := by
        rw [hW]
        simpa using finrank_span_le_card (R := ℝ) ((s.image (fun x => x - y)) : Set (Fin (m + 1) → ℝ))
      have h2 : (s.image (fun x => x - y)).card ≤ s.card := Finset.card_image_le
      omega
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    omega)
  refine ⟨v, fun s hsP hsc => hv s (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsP, hsc⟩)⟩

private theorem generic_surjective_of_mem_range {m : ℕ} {y v : Fin (m + 1) → ℝ}
    {P : Finset (Fin (m + 1) → ℝ)} (hv : Generic y P v)
    {τ : Fin (m + 2) → Fin (m + 1) → ℝ} (hτ : ∀ j, τ j ∈ P)
    (hmem : v ∈ LinearMap.range (Fintype.linearCombination ℝ (fun j => τ j - y))) :
    LinearMap.range (Fintype.linearCombination ℝ (fun j => τ j - y)) = ⊤ := by
  classical
  let w : Fin (m + 2) → Fin (m + 1) → ℝ := fun j => τ j - y
  let L := Fintype.linearCombination ℝ w
  change LinearMap.range L = ⊤
  by_contra hne
  have hlt : Module.finrank ℝ (LinearMap.range L) < m + 1 := by
    have := Submodule.finrank_lt hne
    simpa [Module.finrank_fin_fun] using this
  have hrange : LinearMap.range L = Submodule.span ℝ (Set.range w) := by
    simp [L, Fintype.range_linearCombination]
  obtain ⟨B, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℝ (Set.range w)
  have hBfin : B.Finite := (Set.finite_range w).subset hBsub
  have : Fintype B := hBfin.fintype
  have hBcard : hBfin.toFinset.card ≤ m := by
    have h1 : hBfin.toFinset.card = Module.finrank ℝ (Submodule.span ℝ B) := by
      have hfr := finrank_span_eq_card hBind
      rw [Subtype.range_coe] at hfr
      rw [hfr, Set.Finite.card_toFinset]
    rw [h1, hBspan, ← hrange]
    omega
  let s : Finset (Fin (m + 1) → ℝ) := hBfin.toFinset.image (fun z => z + y)
  have hsP : s ⊆ P := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj⟩ := hBsub (hBfin.mem_toFinset.1 hz)
    have : z + y = τ j := by rw [← hj]; simp [w]
    rw [this]; exact hτ j
  have hsc : s.card ≤ m := le_trans Finset.card_image_le hBcard
  have hvspan : v ∈ Submodule.span ℝ ((fun x => x - y) '' (s : Set (Fin (m + 1) → ℝ))) := by
    have hBeq : B = (fun x => x - y) '' (s : Set (Fin (m + 1) → ℝ)) := by
      ext z; constructor
      · intro hz
        refine ⟨z + y, ?_, by simp⟩
        rw [Finset.mem_coe]
        exact Finset.mem_image.2 ⟨z, hBfin.mem_toFinset.2 hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rw [Finset.mem_coe] at hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
        simpa using hBfin.mem_toFinset.1 hz
    rw [← hBeq, hBspan, ← hrange]
    exact hmem
  exact hv s hsP hsc hvspan

private theorem generic_no_two_zeros {m : ℕ} {y v : Fin (m + 1) → ℝ}
    {P : Finset (Fin (m + 1) → ℝ)} (hv : Generic y P v)
    {τ : Fin (m + 2) → Fin (m + 1) → ℝ} (hτ : ∀ j, τ j ∈ P)
    {c : Fin (m + 2) → ℝ} (hc : ∑ j, c j • (τ j - y) = v)
    {j₁ j₂ : Fin (m + 2)} (hne : j₁ ≠ j₂) (h1 : c j₁ = 0) (h2 : c j₂ = 0) : False := by
  classical
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase j₁).erase j₂
  have hTcard : T.card = m := by
    have hmem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  let s : Finset (Fin (m + 1) → ℝ) := T.image τ
  have hsP : s ⊆ P := fun x hx => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx; exact hτ j
  have hsc : s.card ≤ m := le_trans Finset.card_image_le hTcard.le
  have hvspan : v ∈ Submodule.span ℝ ((fun x => x - y) '' (s : Set (Fin (m + 1) → ℝ))) := by
    rw [← hc]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj1 : j = j₁
    · rw [hj1, h1, zero_smul]; exact Submodule.zero_mem _
    · by_cases hj2 : j = j₂
      · rw [hj2, h2, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨τ j, ?_, rfl⟩
        rw [Finset.mem_coe]
        exact Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj2, Finset.mem_erase.2 ⟨hj1, Finset.mem_univ _⟩⟩, rfl⟩
  exact hv s hsP hsc hvspan

private theorem ker_eq_span_of_surjective {m : ℕ}
    (L : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
    (hsurj : LinearMap.range L = ⊤) {a : Fin (m + 2) → ℝ}
    (ha : a ∈ LinearMap.ker L) (ha0 : a ≠ 0) :
    ∀ x ∈ LinearMap.ker L, ∃ s : ℝ, x = s • a := by
  have hfk : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  have hspan_ne : Submodule.span ℝ ({a} : Set (Fin (m + 2) → ℝ)) ≤ LinearMap.ker L :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 ha)
  have hfk_span : Module.finrank ℝ (Submodule.span ℝ ({a} : Set (Fin (m + 2) → ℝ))) = 1 :=
    finrank_span_singleton ha0
  have heq : Submodule.span ℝ ({a} : Set (Fin (m + 2) → ℝ)) = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq hspan_ne (by omega)
  intro x hx
  rw [← heq, Submodule.mem_span_singleton] at hx
  obtain ⟨s, rfl⟩ := hx
  exact ⟨s, rfl⟩

theorem rayParity_sbdry_eq_zero {m : ℕ} {y v : Fin (m + 1) → ℝ}
    {P : Finset (Fin (m + 1) → ℝ)} (hv : Generic y P v)
    {τ : Fin (m + 2) → Fin (m + 1) → ℝ} (hτ : ∀ j, τ j ∈ P)
    (hy : y ∉ convexHull ℝ (Set.range τ)) :
    rayParity y v (sbdrySimp τ) = 0 := by
  classical
  rw [sbdrySimp, map_sum]
  simp_rw [rayParity_single]
  let w : Fin (m + 2) → Fin (m + 1) → ℝ := fun j => τ j - y
  let L : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) := Fintype.linearCombination ℝ w
  have hL : ∀ c, L c = ∑ j, c j • w j := fun c => by simp [L, Fintype.linearCombination_apply]
  let Sol : Set (Fin (m + 2) → ℝ) := {c | L c = v ∧ ∀ j, 0 ≤ c j}
  have hhits : ∀ j : Fin (m + 2), hitsRay y v (τ ∘ j.succAbove) ↔ ∃ c ∈ Sol, c j = 0 := by
    intro j; constructor
    · rintro ⟨c', hc'pos, hc'sum⟩
      let c : Fin (m + 2) → ℝ := j.insertNth 0 c'
      refine ⟨c, ⟨?_, ?_⟩, by simp [c]⟩
      · rw [hL]
        have := Fin.sum_univ_succAbove (fun i => c i • w i) j
        rw [this]
        simp only [c, Fin.insertNth_apply_same, zero_smul, zero_add, Fin.insertNth_apply_succAbove]
        exact hc'sum
      · intro i
        by_cases hij : i = j
        · subst hij; simp [c]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [c, (hc'pos r).le]
    · rintro ⟨c, ⟨hLc, hc0⟩, hcj⟩
      refine ⟨c ∘ j.succAbove, fun r => ?_, ?_⟩
      · refine lt_of_le_of_ne (hc0 _) fun h0 => ?_
        exact generic_no_two_zeros hv hτ (hL c ▸ hLc) (j.succAbove_ne r).symm hcj h0.symm
      · rw [← hLc, hL, Fin.sum_univ_succAbove (fun i => c i • w i) j, hcj, zero_smul, zero_add]
        rfl
  by_cases hSol : Sol.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hSol
    have hsurj : LinearMap.range L = ⊤ :=
      generic_surjective_of_mem_range hv hτ ⟨c₀, hc₀.1⟩
    have hfk : Module.finrank ℝ (LinearMap.ker L) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker L
      rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    obtain ⟨a, ha_mem, ha_ne⟩ : ∃ a ∈ LinearMap.ker L, a ≠ 0 := by
      have hne : LinearMap.ker L ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hfk; omega
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨a, ha, ha0⟩
    have hker := ker_eq_span_of_surjective L hsurj ha_mem ha_ne
    have hpos : ∃ j, 0 < a j := by
      by_contra hall; push Not at hall
      have hneg_ne : ∃ j, a j < 0 := by
        by_contra h0; push Not at h0
        exact ha_ne (funext fun j => le_antisymm (hall j) (h0 j))
      let b := fun j => -a j
      have hb0 : ∀ j, 0 ≤ b j := fun j => neg_nonneg.2 (hall j)
      have hbsum : 0 < ∑ j, b j := by
        obtain ⟨j₀, hj₀⟩ := hneg_ne
        exact Finset.sum_pos' (fun j _ => hb0 j) ⟨j₀, Finset.mem_univ _, neg_pos.2 hj₀⟩
      have hya : ∑ j, (b j / ∑ i, b i) • τ j = y := by
        have hLa : ∑ j, a j • (τ j - y) = 0 := by
          have := LinearMap.mem_ker.1 ha_mem; rwa [hL] at this
        have hLb : ∑ j, b j • (τ j - y) = 0 := by
          simp only [b, neg_smul, Finset.sum_neg_distrib, hLa, neg_zero]
        have h1 : ∑ j, b j • τ j = (∑ j, b j) • y := by
          have : ∑ j, b j • τ j - (∑ j, b j) • y = 0 := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            simpa [smul_sub] using hLb
          exact sub_eq_zero.1 this
        calc ∑ j, (b j / ∑ i, b i) • τ j
            = (∑ i, b i)⁻¹ • ∑ j, b j • τ j := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [div_eq_inv_mul, mul_smul]
          _ = (∑ i, b i)⁻¹ • (∑ j, b j) • y := by rw [h1]
          _ = y := by rw [smul_smul, inv_mul_cancel₀ hbsum.ne', one_smul]
      have hyin : y ∈ convexHull ℝ (Set.range τ) := by
        rw [← hya]
        exact (convex_convexHull ℝ _).sum_mem (fun j _ => div_nonneg (hb0 j) hbsum.le)
          (by rw [← Finset.sum_div, div_self hbsum.ne'])
          (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
      exact hy hyin
    have hneg : ∃ j, a j < 0 := by
      by_contra hall; push Not at hall
      have hpos_ne : ∃ j, 0 < a j := by
        by_contra h0; push Not at h0
        exact ha_ne (funext fun j => le_antisymm (h0 j) (hall j))
      have hasum : 0 < ∑ j, a j := by
        obtain ⟨j₀, hj₀⟩ := hpos_ne
        exact Finset.sum_pos' (fun j _ => hall j) ⟨j₀, Finset.mem_univ _, hj₀⟩
      have hya : ∑ j, (a j / ∑ i, a i) • τ j = y := by
        have hLa : ∑ j, a j • (τ j - y) = 0 := by
          have := LinearMap.mem_ker.1 ha_mem; rwa [hL] at this
        have h1 : ∑ j, a j • τ j = (∑ j, a j) • y := by
          have : ∑ j, a j • τ j - (∑ j, a j) • y = 0 := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            simpa [smul_sub] using hLa
          exact sub_eq_zero.1 this
        calc ∑ j, (a j / ∑ i, a i) • τ j
            = (∑ i, a i)⁻¹ • ∑ j, a j • τ j := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [div_eq_inv_mul, mul_smul]
          _ = (∑ i, a i)⁻¹ • (∑ j, a j) • y := by rw [h1]
          _ = y := by rw [smul_smul, inv_mul_cancel₀ hasum.ne', one_smul]
      have hyin : y ∈ convexHull ℝ (Set.range τ) := by
        rw [← hya]
        exact (convex_convexHull ℝ _).sum_mem (fun j _ => div_nonneg (hall j) hasum.le)
          (by rw [← Finset.sum_div, div_self hasum.ne'])
          (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
      exact hy hyin
    let Ppos := Finset.univ.filter (fun j : Fin (m + 2) => 0 < a j)
    let Pneg := Finset.univ.filter (fun j : Fin (m + 2) => a j < 0)
    have hPpos : Ppos.Nonempty := let ⟨j, hj⟩ := hpos; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    have hPneg : Pneg.Nonempty := let ⟨j, hj⟩ := hneg; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j₁, hj₁P, hj₁max⟩ := Finset.exists_max_image Ppos (fun j => -c₀ j / a j) hPpos
    obtain ⟨j₂, hj₂P, hj₂min⟩ := Finset.exists_min_image Pneg (fun j => -c₀ j / a j) hPneg
    have haj₁ : 0 < a j₁ := (Finset.mem_filter.1 hj₁P).2
    have haj₂ : a j₂ < 0 := (Finset.mem_filter.1 hj₂P).2
    have hjne : j₁ ≠ j₂ := fun heq => by rw [heq] at haj₁; linarith
    let smin : ℝ := -c₀ j₁ / a j₁
    let smax : ℝ := -c₀ j₂ / a j₂
    have hsmin_le : smin ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hc₀.2 j₁)) haj₁.le
    have h0_le_smax : 0 ≤ smax := div_nonneg_of_nonpos (neg_nonpos.2 (hc₀.2 j₂)) haj₂.le
    have hline : ∀ s : ℝ, L (c₀ + s • a) = v := fun s => by
      rw [map_add, map_smul, hc₀.1, LinearMap.mem_ker.1 ha_mem, smul_zero, add_zero]
    have hmem_iff : ∀ s : ℝ, (c₀ + s • a) ∈ Sol ↔ smin ≤ s ∧ s ≤ smax := by
      intro s; constructor
      · intro hs
        have h1 : 0 ≤ c₀ j₁ + s * a j₁ := hs.2 j₁
        have h2 : 0 ≤ c₀ j₂ + s * a j₂ := hs.2 j₂
        constructor
        · rw [div_le_iff₀ haj₁]; linarith
        · rw [le_div_iff_of_neg haj₂]; linarith
      · rintro ⟨hlo, hhi⟩
        refine ⟨hline s, fun j => ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases lt_trichotomy (a j) 0 with hj | hj | hj
        · have := hj₂min j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
          have hle : s ≤ -c₀ j / a j := le_trans hhi this
          rw [le_div_iff_of_neg hj] at hle; linarith
        · rw [hj, mul_zero, add_zero]; exact hc₀.2 j
        · have := hj₁max j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
          have hle : -c₀ j / a j ≤ s := le_trans this hlo
          rw [div_le_iff₀ hj] at hle; linarith
    have hsmin_sol : c₀ + smin • a ∈ Sol := (hmem_iff smin).2 ⟨le_rfl, le_trans hsmin_le h0_le_smax⟩
    have hsmax_sol : c₀ + smax • a ∈ Sol := (hmem_iff smax).2 ⟨le_trans hsmin_le h0_le_smax, le_rfl⟩
    have hvan1 : (c₀ + smin • a) j₁ = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smin]
      rw [div_mul_cancel₀ _ haj₁.ne']; ring
    have hvan2 : (c₀ + smax • a) j₂ = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smax]
      rw [div_mul_cancel₀ _ haj₂.ne]; ring
    have hhits_eq : ∀ j : Fin (m + 2), hitsRay y v (τ ∘ j.succAbove) ↔ j = j₁ ∨ j = j₂ := by
      intro j; rw [hhits j]; constructor
      · rintro ⟨c, hcSol, hcj⟩
        obtain ⟨s, hs⟩ := hker (c - c₀) (by rw [LinearMap.mem_ker, map_sub, hcSol.1, hc₀.1, sub_self])
        have hceq : c = c₀ + s • a := eq_add_of_sub_eq' hs
        subst hceq
        obtain ⟨hlo, hhi⟩ := (hmem_iff s).1 hcSol
        rcases eq_or_lt_of_le hlo with rfl | hgt
        · left
          by_contra hne
          exact generic_no_two_zeros hv hτ (hL _ ▸ hsmin_sol.1) hne hcj hvan1
        · rcases eq_or_lt_of_le hhi with rfl | hlt
          · right
            by_contra hne
            exact generic_no_two_zeros hv hτ (hL _ ▸ hsmax_sol.1) hne hcj hvan2
          · exfalso
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcj
            rcases lt_trichotomy (a j) 0 with haj | haj | haj
            · have hle : 0 ≤ c₀ j + smax * a j := hsmax_sol.2 j
              nlinarith
            · have h0' : (c₀ + smin • a) j = 0 := by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, haj, mul_zero, add_zero] at hcj ⊢
                exact hcj
              have hne : j ≠ j₁ := fun heq => by rw [heq] at haj; linarith
              exact generic_no_two_zeros hv hτ (hL _ ▸ hsmin_sol.1) hne h0' hvan1
            · have hle : 0 ≤ c₀ j + smin * a j := hsmin_sol.2 j
              nlinarith
      · rintro (rfl | rfl)
        · exact ⟨c₀ + smin • a, hsmin_sol, hvan1⟩
        · exact ⟨c₀ + smax • a, hsmax_sol, hvan2⟩
    have hsum : ∑ j : Fin (m + 2), (if hitsRay y v (τ ∘ j.succAbove) then (1 : ZMod 2) else 0) =
        ∑ j : Fin (m + 2), (if j = j₁ ∨ j = j₂ then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun j _ => by simp [hhits_eq j]
    rw [hsum, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun j : Fin (m + 2) => j = j₁ ∨ j = j₂) = {j₁, j₂} := by
      ext j; simp
    rw [hfilt, Finset.card_pair hjne]
    decide
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro h
    obtain ⟨c, hc, -⟩ := (hhits j).1 h
    exact hSol ⟨c, hc⟩

theorem rayParity_init_eq_one {m : ℕ} {y v : Fin (m + 1) → ℝ}
    {P : Finset (Fin (m + 1) → ℝ)} (hv : Generic y P v)
    {u : Fin (m + 2) → Fin (m + 1) → ℝ} (huP : ∀ j, u j ∈ P)
    (haff : AffineIndependent ℝ u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ j, 0 < a j) (hasum : ∑ j, a j = 1)
    (hyu : ∑ j, a j • u j = y) :
    rayParity y v (sbdrySimp u) = 1 := by
  classical
  rw [sbdrySimp, map_sum]
  simp_rw [rayParity_single]
  let w : Fin (m + 2) → Fin (m + 1) → ℝ := fun j => u j - y
  let L : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) := Fintype.linearCombination ℝ w
  have hL : ∀ c, L c = ∑ j, c j • w j := fun c => by simp [L, Fintype.linearCombination_apply]
  have ha_ker : a ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, hL]
    simp only [w, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hasum, one_smul, hyu, sub_self]
  have ha_ne : a ≠ 0 := fun h0 => by have := ha 0; rw [h0] at this; exact lt_irrefl _ this
  have hsurj : LinearMap.range L = ⊤ := by
    have hli : LinearIndependent ℝ (fun j : {x : Fin (m + 2) // x ≠ 0} => u j - u 0) := by
      have h1 := affineIndependent_iff_linearIndependent_vsub ℝ u (0 : Fin (m + 2))
      simpa [vsub_eq_sub] using h1.1 haff
    have hsub : Submodule.span ℝ (Set.range (fun j : {x : Fin (m + 2) // x ≠ 0} => u j - u 0)) ≤
        LinearMap.range L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      refine ⟨fun i : Fin (m + 2) => (if i = j then (1 : ℝ) else 0) - (if i = 0 then (1 : ℝ) else 0), ?_⟩
      rw [hL]
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, w]
      abel
    have hcard : Fintype.card {x : Fin (m + 2) // x ≠ 0} = m + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      omega
    have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : {x : Fin (m + 2) // x ≠ 0} => u j - u 0))) = m + 1 := by
      rw [finrank_span_eq_card hli, hcard]
    have hle := Submodule.finrank_mono hsub
    have htop : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (Fin (m + 1) → ℝ) := by
      have h1 := Submodule.finrank_le (LinearMap.range L)
      rw [Module.finrank_fin_fun] at h1 ⊢
      omega
    exact Submodule.eq_top_of_finrank_eq htop
  have hker := ker_eq_span_of_surjective L hsurj ha_ker ha_ne
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, L c₀ = v := by
    have : v ∈ LinearMap.range L := hsurj ▸ Submodule.mem_top
    exact this
  let Sol : Set (Fin (m + 2) → ℝ) := {c | L c = v ∧ ∀ j, 0 ≤ c j}
  have hhits : ∀ j : Fin (m + 2), hitsRay y v (u ∘ j.succAbove) ↔ ∃ c ∈ Sol, c j = 0 := by
    intro j; constructor
    · rintro ⟨c', hc'pos, hc'sum⟩
      let c : Fin (m + 2) → ℝ := j.insertNth 0 c'
      refine ⟨c, ⟨?_, ?_⟩, by simp [c]⟩
      · rw [hL, Fin.sum_univ_succAbove (fun i => c i • w i) j]
        simp only [c, Fin.insertNth_apply_same, zero_smul, zero_add, Fin.insertNth_apply_succAbove]
        exact hc'sum
      · intro i
        by_cases hij : i = j
        · subst hij; simp [c]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [c, (hc'pos r).le]
    · rintro ⟨c, ⟨hLc, hc0⟩, hcj⟩
      refine ⟨c ∘ j.succAbove, fun r => ?_, ?_⟩
      · refine lt_of_le_of_ne (hc0 _) fun h0 => ?_
        exact generic_no_two_zeros hv huP (hL c ▸ hLc) (j.succAbove_ne r).symm hcj h0.symm
      · rw [← hLc, hL, Fin.sum_univ_succAbove (fun i => c i • w i) j, hcj, zero_smul, zero_add]
        rfl
  obtain ⟨j₁, -, hj₁max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 2)))
    (fun j => -c₀ j / a j) Finset.univ_nonempty
  let smin : ℝ := -c₀ j₁ / a j₁
  have hline : ∀ s : ℝ, L (c₀ + s • a) = v := fun s => by
    rw [map_add, map_smul, hc₀, LinearMap.mem_ker.1 ha_ker, smul_zero, add_zero]
  have hmem_iff : ∀ s : ℝ, (c₀ + s • a) ∈ Sol ↔ smin ≤ s := by
    intro s; constructor
    · intro hs
      have h1 : 0 ≤ c₀ j₁ + s * a j₁ := hs.2 j₁
      rw [div_le_iff₀ (ha j₁)]; linarith
    · intro hlo
      refine ⟨hline s, fun j => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hle : -c₀ j / a j ≤ s := le_trans (hj₁max j (Finset.mem_univ _)) hlo
      rw [div_le_iff₀ (ha j)] at hle; linarith
  have hsmin_sol : c₀ + smin • a ∈ Sol := (hmem_iff smin).2 le_rfl
  have hvan1 : (c₀ + smin • a) j₁ = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smin]
    rw [div_mul_cancel₀ _ (ha j₁).ne']; ring
  have hhits_eq : ∀ j : Fin (m + 2), hitsRay y v (u ∘ j.succAbove) ↔ j = j₁ := by
    intro j; rw [hhits j]; constructor
    · rintro ⟨c, hcSol, hcj⟩
      obtain ⟨s, hs⟩ := hker (c - c₀) (by rw [LinearMap.mem_ker, map_sub, hcSol.1, hc₀, sub_self])
      have hceq : c = c₀ + s • a := eq_add_of_sub_eq' hs
      subst hceq
      have hlo : smin ≤ s := (hmem_iff s).1 hcSol
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · by_contra hne
        exact generic_no_two_zeros hv huP (hL _ ▸ hsmin_sol.1) hne hcj hvan1
      · exfalso
        have hle : 0 ≤ c₀ j + smin * a j := hsmin_sol.2 j
        have haj : 0 < a j := ha j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcj
        nlinarith
    · rintro rfl
      exact ⟨c₀ + smin • a, hsmin_sol, hvan1⟩
  have hsum : ∑ j : Fin (m + 2), (if hitsRay y v (u ∘ j.succAbove) then (1 : ZMod 2) else 0) =
      ∑ j : Fin (m + 2), (if j = j₁ then (1 : ZMod 2) else 0) :=
    Finset.sum_congr rfl fun j _ => by simp [hhits_eq j]
  rw [hsum]
  simp

theorem no_null_homology_of_init {r : ℕ}
    {y : Fin (r + 2) → ℝ} {u : Fin (r + 3) → Fin (r + 2) → ℝ}
    (haff : AffineIndependent ℝ u)
    {a : Fin (r + 3) → ℝ} (ha : ∀ j, 0 < a j) (hasum : ∑ j, a j = 1)
    (hyu : ∑ j, a j • u j = y)
    {K : Set (Fin (r + 2) → ℝ)} (hK : Convex ℝ K) (hyK : y ∉ K)
    {c : SimpChain (r + 2) (r + 1)} (hcK : ChainIn K c) (hcb : sbdry c = 0)
    {H : SimpChain (r + 2) (r + 2)} (hH : ChainIn {x | x ≠ y} H)
    (hbdry : sbdry H = sbdrySimp u + c) : False := by
  classical
  let H' : SimpChain (r + 2) (r + 2) := H + coneChain c
  have hH'in : ChainIn {x | x ≠ y} H' := by
    refine chainIn_add hH (chainIn_mono ?_ (chainIn_coneChain hK hcK))
    intro x hx hxy; exact hyK (hxy ▸ hx)
  have hH'bdry : sbdry H' = sbdrySimp u := by
    rw [map_add, hbdry, sbdry_coneChain hcb, add_assoc, finsupp_zmod2_add_self, add_zero]
  let P : Finset (Fin (r + 2) → ℝ) :=
    Finset.univ.image u ∪ H'.support.biUnion (fun τ => Finset.univ.image τ)
  obtain ⟨v, hv⟩ := exists_generic y P
  have huP : ∀ j, u j ∈ P := fun j =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
  have h1 : rayParity y v (sbdrySimp u) = 1 :=
    rayParity_init_eq_one hv huP haff ha hasum hyu
  have h2 : rayParity y v (sbdry H') = 0 := by
    rw [finsupp_zmod2_eq_sum H', map_sum, map_sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [sbdry_single]
    refine rayParity_sbdry_eq_zero hv ?_ ?_
    · intro j
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩)
    · intro hyin
      exact hH'in τ hτ hyin rfl
  rw [hH'bdry] at h2
  rw [h1] at h2
  exact one_ne_zero h2

end Simplicial

/-! Abstract Cell Complex and Iterative Cut for `d = r + 2 ≥ 2` -/

section Cells

abbrev Cell : ℕ → Type
  | 0 => ℕ
  | 1 => ℕ × ℕ
  | k + 2 => Finset ℕ × (Cell (k + 1) →₀ ZMod 2)

noncomputable def cellBdry : ∀ {k : ℕ}, Cell (k + 1) → (Cell k →₀ ZMod 2)
  | 0, e => Finsupp.single e.1 (1 : ZMod 2) + Finsupp.single e.2 (1 : ZMod 2)
  | _ + 1, c => c.2

noncomputable def cbdry {k : ℕ} : (Cell (k + 1) →₀ ZMod 2) →+ (Cell k →₀ ZMod 2) :=
  Finsupp.liftAddHom fun c =>
    { toFun := fun a => a • cellBdry c
      map_zero' := by simp
      map_add' := fun x y => add_smul x y _ }

theorem cbdry_single {k : ℕ} (c : Cell (k + 1)) :
    cbdry (Finsupp.single c (1 : ZMod 2)) = cellBdry c := by
  simp [cbdry]

theorem cbdry_single_one (e : Cell 1) :
    cbdry (k := 0) (Finsupp.single e (1 : ZMod 2)) =
      Finsupp.single e.1 (1 : ZMod 2) + Finsupp.single e.2 (1 : ZMod 2) :=
  cbdry_single (k := 0) e

def cellIdx {d : ℕ} (s : State d) : ∀ {k : ℕ}, Cell k → Finset ℕ
  | 0, v => s.idx v
  | 1, e => s.idx e.1 ∩ s.idx e.2
  | _ + 2, c => c.1

def ValidCell (d n : ℕ) (s : State d) : ∀ {k : ℕ}, Cell k → Prop
  | 0, v => v ∈ s.V
  | 1, e => e.1 ∈ s.V ∧ e.2 ∈ s.V ∧ d - 1 ≤ (s.idx e.1 ∩ s.idx e.2).card
  | k + 2, c =>
      c.1 ⊆ Finset.range n ∧ d - (k + 2) ≤ c.1.card ∧ cbdry c.2 = 0 ∧
      ∀ τ ∈ c.2.support, ValidCell d n s τ ∧ c.1 ⊆ cellIdx s τ

def ValidChain (d n : ℕ) (s : State d) {k : ℕ} (α : Cell k →₀ ZMod 2) : Prop :=
  ∀ τ ∈ α.support, ValidCell d n s τ

theorem validChain_zero (d n : ℕ) (s : State d) {k : ℕ} :
    ValidChain d n s (0 : Cell k →₀ ZMod 2) := by
  intro τ hτ; simp at hτ

theorem validChain_add {d n k : ℕ} {s : State d} {α β : Cell k →₀ ZMod 2}
    (hα : ValidChain d n s α) (hβ : ValidChain d n s β) : ValidChain d n s (α + β) := by
  classical
  intro τ hτ
  rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
  · exact hα τ h
  · exact hβ τ h

theorem validChain_sum {d n k : ℕ} {ι : Type*} {s : State d} (t : Finset ι)
    (f : ι → Cell k →₀ ZMod 2) (hf : ∀ i ∈ t, ValidChain d n s (f i)) :
    ValidChain d n s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [validChain_zero]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact validChain_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem validChain_single {d n k : ℕ} {s : State d} {c : Cell k}
    (hc : ValidCell d n s c) : ValidChain d n s (Finsupp.single c (1 : ZMod 2)) := by
  intro τ hτ
  have heq : τ = c := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
  exact heq ▸ hc

def ChainIdx {d : ℕ} (s : State d) (I : Finset ℕ) {k : ℕ} (α : Cell k →₀ ZMod 2) : Prop :=
  ∀ τ ∈ α.support, I ⊆ cellIdx s τ

theorem chainIdx_zero {d : ℕ} (s : State d) (I : Finset ℕ) {k : ℕ} :
    ChainIdx s I (0 : Cell k →₀ ZMod 2) := by
  intro τ hτ; simp at hτ

theorem chainIdx_add {d k : ℕ} {s : State d} {I : Finset ℕ} {α β : Cell k →₀ ZMod 2}
    (hα : ChainIdx s I α) (hβ : ChainIdx s I β) : ChainIdx s I (α + β) := by
  classical
  intro τ hτ
  rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
  · exact hα τ h
  · exact hβ τ h

theorem chainIdx_sum {d k : ℕ} {ι : Type*} {s : State d} {I : Finset ℕ} (t : Finset ι)
    (f : ι → Cell k →₀ ZMod 2) (hf : ∀ i ∈ t, ChainIdx s I (f i)) :
    ChainIdx s I (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [chainIdx_zero]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact chainIdx_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem chainIdx_mono {d k : ℕ} {s : State d} {I J : Finset ℕ} (h : I ⊆ J)
    {α : Cell k →₀ ZMod 2} (hα : ChainIdx s J α) : ChainIdx s I α :=
  fun τ hτ => Finset.Subset.trans h (hα τ hτ)

/-! Geometric realization of abstract cells -/

noncomputable def realizeCell {d : ℕ} (s : State d) : ∀ {k : ℕ}, Cell k → SimpChain d k
  | 0, v => Finsupp.single (fun _ => s.coord v) (1 : ZMod 2)
  | 1, e => Finsupp.single ![s.coord e.1, s.coord e.2] (1 : ZMod 2)
  | k + 2, c => coneChain (Finsupp.liftAddHom (fun τ =>
      { toFun := fun a => a • realizeCell s (k := k + 1) τ
        map_zero' := by simp
        map_add' := fun x y => add_smul x y _ }) c.2)

noncomputable def realize {d k : ℕ} (s : State d) : (Cell k →₀ ZMod 2) →+ SimpChain d k :=
  Finsupp.liftAddHom fun c =>
    { toFun := fun a => a • realizeCell s c
      map_zero' := by simp
      map_add' := fun x y => add_smul x y _ }

theorem realize_single {d k : ℕ} (s : State d) (c : Cell k) :
    realize s (Finsupp.single c (1 : ZMod 2)) = realizeCell s c := by
  simp [realize]

theorem realize_single_zero {d : ℕ} (s : State d) (v : Cell 0) :
    realize s (k := 0) (Finsupp.single v (1 : ZMod 2)) =
      Finsupp.single (fun _ => s.coord v) (1 : ZMod 2) :=
  realize_single (k := 0) s v

theorem realize_single_one {d : ℕ} (s : State d) (e : Cell 1) :
    realize s (k := 1) (Finsupp.single e (1 : ZMod 2)) =
      Finsupp.single ![s.coord e.1, s.coord e.2] (1 : ZMod 2) :=
  realize_single (k := 1) s e

theorem realizeCell_ge2 {d k : ℕ} (s : State d) (c : Cell (k + 2)) :
    realizeCell s c = coneChain (realize s c.2) := rfl

theorem sbdry_realizeCell {d n : ℕ} (s : State d) :
    ∀ {k : ℕ} (c : Cell (k + 1)), ValidCell d n s c →
      sbdry (realizeCell s c) = realize s (cellBdry c)
  | 0, (u, w), _ => by
    simp only [realizeCell, cellBdry, sbdry_single, sbdrySimp, map_add]
    rw [Fin.sum_univ_two, realize_single_zero, realize_single_zero]
    have h0 : (![s.coord u, s.coord w] ∘ (0 : Fin 2).succAbove) = fun _ => s.coord w := by
      ext i; fin_cases i; simp
    have h1 : (![s.coord u, s.coord w] ∘ (1 : Fin 2).succAbove) = fun _ => s.coord u := by
      ext i; fin_cases i; simp
    rw [h0, h1, add_comm]
  | k + 1, c, hc => by
    rw [realizeCell_ge2]
    refine sbdry_coneChain ?_
    have hb0 : cbdry c.2 = 0 := hc.2.2.1
    have hsub : ∀ τ ∈ c.2.support, ValidCell d n s τ := fun τ hτ => (hc.2.2.2 τ hτ).1
    rw [finsupp_zmod2_eq_sum c.2, map_sum, map_sum]
    have hstep : ∑ τ ∈ c.2.support, sbdry (realize s (Finsupp.single τ 1)) =
        realize s (cbdry c.2) := by
      conv_rhs => rw [finsupp_zmod2_eq_sum c.2, map_sum, map_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [realize_single, cbdry_single]
      exact sbdry_realizeCell s τ (hsub τ hτ)
    rw [hstep, hb0, map_zero]

theorem sbdry_realize {d n k : ℕ} (s : State d) {α : Cell (k + 1) →₀ ZMod 2}
    (hα : ValidChain d n s α) : sbdry (realize s α) = realize s (cbdry α) := by
  rw [finsupp_zmod2_eq_sum α, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [realize_single, cbdry_single]
  exact sbdry_realizeCell s c (hα c hc)

theorem realizeCell_in_convV {d n : ℕ} (s : State d) :
    ∀ {k : ℕ} (c : Cell k), ValidCell d n s c →
      ChainIn (convexHull ℝ (s.coord '' (s.V : Set ℕ))) (realizeCell s c)
  | 0, v, hv =>
    chainIn_single (convex_convexHull ℝ _) fun _ => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  | 1, (u, w), ⟨hu, hw, _⟩ =>
    chainIn_single (convex_convexHull ℝ _) fun j => by
      fin_cases j
      · exact subset_convexHull ℝ _ ⟨u, hu, rfl⟩
      · exact subset_convexHull ℝ _ ⟨w, hw, rfl⟩
  | k + 2, c, hc => by
    rw [realizeCell_ge2]
    refine chainIn_coneChain (convex_convexHull ℝ _) ?_
    rw [finsupp_zmod2_eq_sum c.2, map_sum]
    refine chainIn_sum _ _ fun τ hτ => ?_
    rw [realize_single]
    exact realizeCell_in_convV s τ (hc.2.2.2 τ hτ).1

theorem realize_in_convV {d n k : ℕ} (s : State d) {α : Cell k →₀ ZMod 2}
    (hα : ValidChain d n s α) :
    ChainIn (convexHull ℝ (s.coord '' (s.V : Set ℕ))) (realize s α) := by
  rw [finsupp_zmod2_eq_sum α, map_sum]
  refine chainIn_sum _ _ fun c hc => ?_
  rw [realize_single]
  exact realizeCell_in_convV s c (hα c hc)

theorem realizeCell_in_KSet {d n : ℕ} {A : ℕ → Fin d → ℝ} {s : State d}
    (hge : ∀ v ∈ s.V, ∀ j ∈ s.idx v, 1 ≤ A j ⬝ᵥ s.coord v) :
    ∀ {k : ℕ} (c : Cell k), ValidCell d n s c →
      ChainIn (KSet A (cellIdx s c)) (realizeCell s c)
  | 0, v, hv =>
    chainIn_single (KSet_convex A _) fun _ j hj => hge v hv j hj
  | 1, (u, w), ⟨hu, hw, _⟩ =>
    chainIn_single (KSet_convex A _) fun r j hj => by
      obtain ⟨hju, hjw⟩ := Finset.mem_inter.1 hj
      fin_cases r
      · exact hge u hu j hju
      · exact hge w hw j hjw
  | k + 2, c, hc => by
    rw [realizeCell_ge2]
    refine chainIn_coneChain (KSet_convex A _) ?_
    rw [finsupp_zmod2_eq_sum c.2, map_sum]
    refine chainIn_sum _ _ fun τ hτ => ?_
    rw [realize_single]
    exact chainIn_mono (KSet_anti (hc.2.2.2 τ hτ).2) (realizeCell_in_KSet hge τ (hc.2.2.2 τ hτ).1)

theorem realize_in_KSet {d n k : ℕ} {A : ℕ → Fin d → ℝ} {s : State d}
    (hge : ∀ v ∈ s.V, ∀ j ∈ s.idx v, 1 ≤ A j ⬝ᵥ s.coord v) {I : Finset ℕ}
    {α : Cell k →₀ ZMod 2} (hα : ValidChain d n s α) (hI : ChainIdx s I α) :
    ChainIn (KSet A I) (realize s α) := by
  rw [finsupp_zmod2_eq_sum α, map_sum]
  refine chainIn_sum _ _ fun c hc => ?_
  rw [realize_single]
  exact chainIn_mono (KSet_anti (hI c hc)) (realizeCell_in_KSet hge c (hα c hc))

/-! Cone of a 0-chain with even support -/

noncomputable def cone0 (b : Cell 0 →₀ ZMod 2) : Cell 1 →₀ ZMod 2 :=
  if h : b.support.Nonempty then
    ∑ x ∈ b.support, Finsupp.single (h.choose, x) (1 : ZMod 2)
  else
    0

noncomputable def aug0 : (Cell 0 →₀ ZMod 2) →+ ZMod 2 :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id (ZMod 2)

theorem aug0_cbdry (α : Cell 1 →₀ ZMod 2) : aug0 (cbdry α) = 0 := by
  rw [finsupp_zmod2_eq_sum α, map_sum, map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [cbdry_single_one, map_add]
  simp [aug0, zmod2_add_self]

theorem cbdry_cone0 {b : Cell 0 →₀ ZMod 2} (hb : aug0 b = 0) : cbdry (cone0 b) = b := by
  unfold cone0
  split_ifs with h
  · rw [map_sum]
    have hcongr : ∑ x ∈ b.support, cbdry (k := 0) (Finsupp.single (h.choose, x) (1 : ZMod 2)) =
        ∑ x ∈ b.support, (Finsupp.single h.choose (1 : ZMod 2) + Finsupp.single x (1 : ZMod 2)) :=
      Finset.sum_congr rfl fun x _ => cbdry_single_one (h.choose, x)
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const]
    have hcard : (b.support.card : ZMod 2) = 0 := by
      have haug : aug0 b = (b.support.card : ZMod 2) := by
        conv_lhs => rw [finsupp_zmod2_eq_sum b, map_sum]
        simp [aug0]
      rw [← haug, hb]
    have hzero : b.support.card • Finsupp.single (h.choose : ℕ) (1 : ZMod 2) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), hcard, zero_smul]
    rw [hzero, zero_add]
    exact (finsupp_zmod2_eq_sum b).symm
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    rw [h, map_zero]

theorem cone0_mem {b : Cell 0 →₀ ZMod 2} {e : Cell 1} (he : e ∈ (cone0 b).support) :
    e.1 ∈ b.support ∧ e.2 ∈ b.support := by
  unfold cone0 at he
  split_ifs at he with h
  · obtain ⟨x, hx, hxe⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum he)
    have h1 : e = (h.choose, x) := Finset.mem_singleton.1 (Finsupp.support_single_subset hxe)
    rw [h1]
    exact ⟨h.choose_spec, hx⟩
  · simp at he

/-! Step-by-step Cutting Construction -/

section CutStep

variable {d n : ℕ} {A : ℕ → Fin d → ℝ} {ε : ℝ}

noncomputable def cutMinus0 (Vp : Finset ℕ) (v : Cell 0) : Cell 0 →₀ ZMod 2 :=
  if v ∈ Vp then 0 else Finsupp.single v (1 : ZMod 2)

noncomputable def phiPlus0 (Vp : Finset ℕ) (s : State d) (v : Cell 0) : SimpChain d 0 :=
  if v ∈ Vp then Finsupp.single (fun _ => s.coord v) (1 : ZMod 2) else 0

noncomputable def cutMinus1 (Vm Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (e : Cell 1) : Cell 1 →₀ ZMod 2 :=
  if e.1 ∈ Vm ∧ e.2 ∈ Vp then Finsupp.single (e.1, newId e.1 e.2) (1 : ZMod 2)
  else if e.1 ∈ Vp ∧ e.2 ∈ Vm then Finsupp.single (newId e.2 e.1, e.2) (1 : ZMod 2)
  else if e.1 ∉ Vp ∧ e.2 ∉ Vp then Finsupp.single e (1 : ZMod 2)
  else 0

noncomputable def cutZero1 (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (e : Cell 1) : Cell 0 →₀ ZMod 2 :=
  if e.1 ∈ Vm ∧ e.2 ∈ Vp then Finsupp.single (newId e.1 e.2) (1 : ZMod 2)
  else if e.1 ∈ Vp ∧ e.2 ∈ Vm then Finsupp.single (newId e.2 e.1) (1 : ZMod 2)
  else if e.1 ∈ V0 ∧ e.2 ∈ Vp then Finsupp.single e.1 (1 : ZMod 2)
  else if e.1 ∈ Vp ∧ e.2 ∈ V0 then Finsupp.single e.2 (1 : ZMod 2)
  else 0

noncomputable def phiPlus1 (Vm Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (e : Cell 1) :
    SimpChain d 1 :=
  if e.1 ∈ Vm ∧ e.2 ∈ Vp then Finsupp.single ![s'.coord (newId e.1 e.2), s.coord e.2] (1 : ZMod 2)
  else if e.1 ∈ Vp ∧ e.2 ∈ Vm then Finsupp.single ![s.coord e.1, s'.coord (newId e.2 e.1)] (1 : ZMod 2)
  else if e.1 ∈ Vp ∨ e.2 ∈ Vp then Finsupp.single ![s.coord e.1, s.coord e.2] (1 : ZMod 2)
  else 0

noncomputable def hom1 (Vm Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (e : Cell 1) :
    SimpChain d 2 :=
  if e.1 ∈ Vm ∧ e.2 ∈ Vp then
    Finsupp.single ![s.coord e.1, s'.coord (newId e.1 e.2), s.coord e.2] (1 : ZMod 2)
  else if e.1 ∈ Vp ∧ e.2 ∈ Vm then
    Finsupp.single ![s.coord e.1, s'.coord (newId e.2 e.1), s.coord e.2] (1 : ZMod 2)
  else 0

noncomputable def cutZeroCell (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (i : ℕ) :
    ∀ {k : ℕ}, Cell (k + 1) → (Cell k →₀ ZMod 2)
  | 0, e => cutZero1 Vm V0 Vp newId e
  | 1, c =>
      let b0 := Finsupp.liftAddHom (fun e =>
        { toFun := fun a => a • cutZero1 Vm V0 Vp newId e
          map_zero' := by simp
          map_add' := fun x y => add_smul x y _ }) c.2
      cone0 b0
  | k + 2, c =>
      let b0 := Finsupp.liftAddHom (fun τ =>
        { toFun := fun a => a • cutZeroCell Vm V0 Vp newId i (k := k + 1) τ
          map_zero' := by simp
          map_add' := fun x y => add_smul x y _ }) c.2
      Finsupp.single (insert i c.1, b0) (1 : ZMod 2)

noncomputable def cutZeroLin (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (i : ℕ) {k : ℕ} :
    (Cell (k + 1) →₀ ZMod 2) →+ (Cell k →₀ ZMod 2) :=
  Finsupp.liftAddHom fun c =>
    { toFun := fun a => a • cutZeroCell Vm V0 Vp newId i c
      map_zero' := by simp
      map_add' := fun x y => add_smul x y _ }

noncomputable def cutMinusCell (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (i : ℕ) :
    ∀ {k : ℕ}, Cell k → (Cell k →₀ ZMod 2)
  | 0, v => cutMinus0 Vp v
  | 1, e => cutMinus1 Vm Vp newId e
  | k + 2, c =>
      let bm := Finsupp.liftAddHom (fun τ =>
        { toFun := fun a => a • cutMinusCell Vm V0 Vp newId i (k := k + 1) τ
          map_zero' := by simp
          map_add' := fun x y => add_smul x y _ }) c.2
      Finsupp.single (c.1, bm + cutZeroCell Vm V0 Vp newId i c) (1 : ZMod 2)

noncomputable def cutMinusLin (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (i : ℕ) {k : ℕ} :
    (Cell k →₀ ZMod 2) →+ (Cell k →₀ ZMod 2) :=
  Finsupp.liftAddHom fun c =>
    { toFun := fun a => a • cutMinusCell Vm V0 Vp newId i c
      map_zero' := by simp
      map_add' := fun x y => add_smul x y _ }

noncomputable def phiPlusCell (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (i : ℕ) :
    ∀ {k : ℕ}, Cell k → SimpChain d k
  | 0, v => phiPlus0 Vp s v
  | 1, e => phiPlus1 Vm Vp newId s s' e
  | k + 2, c =>
      let bp := Finsupp.liftAddHom (fun τ =>
        { toFun := fun a => a • phiPlusCell Vm V0 Vp newId s s' i (k := k + 1) τ
          map_zero' := by simp
          map_add' := fun x y => add_smul x y _ }) c.2
      coneChain (bp + realize s' (cutZeroCell Vm V0 Vp newId i c))

noncomputable def phiPlusLin (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (i : ℕ)
    {k : ℕ} : (Cell k →₀ ZMod 2) →+ SimpChain d k :=
  Finsupp.liftAddHom fun c =>
    { toFun := fun a => a • phiPlusCell Vm V0 Vp newId s s' i c
      map_zero' := by simp
      map_add' := fun x y => add_smul x y _ }

noncomputable def homCell (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (i : ℕ) :
    ∀ {k : ℕ}, Cell (k + 1) → SimpChain d (k + 2)
  | 0, e => hom1 Vm Vp newId s s' e
  | k + 1, c =>
      let bh := Finsupp.liftAddHom (fun τ =>
        { toFun := fun a => a • homCell Vm V0 Vp newId s s' i (k := k) τ
          map_zero' := by simp
          map_add' := fun x y => add_smul x y _ }) c.2
      coneChain (realizeCell s c + realize s' (cutMinusCell Vm V0 Vp newId i c) +
        phiPlusCell Vm V0 Vp newId s s' i c + bh)

noncomputable def homLin (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (i : ℕ)
    {k : ℕ} : (Cell (k + 1) →₀ ZMod 2) →+ SimpChain d (k + 2) :=
  Finsupp.liftAddHom fun c =>
    { toFun := fun a => a • homCell Vm V0 Vp newId s s' i c
      map_zero' := by simp
      map_add' := fun x y => add_smul x y _ }

theorem cutZeroLin_single (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (i : ℕ) {k : ℕ}
    (c : Cell (k + 1)) :
    cutZeroLin Vm V0 Vp newId i (Finsupp.single c 1) = cutZeroCell Vm V0 Vp newId i c := by
  simp [cutZeroLin]

theorem cutMinusLin_single (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (i : ℕ) {k : ℕ}
    (c : Cell k) :
    cutMinusLin Vm V0 Vp newId i (Finsupp.single c 1) = cutMinusCell Vm V0 Vp newId i c := by
  simp [cutMinusLin]

theorem cutMinusLin_single_zero (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (i : ℕ) (v : Cell 0) :
    cutMinusLin Vm V0 Vp newId i (k := 0) (Finsupp.single v 1) = cutMinus0 Vp v :=
  cutMinusLin_single Vm V0 Vp newId i (k := 0) v

theorem phiPlusLin_single (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (i : ℕ)
    {k : ℕ} (c : Cell k) :
    phiPlusLin Vm V0 Vp newId s s' i (Finsupp.single c 1) =
      phiPlusCell Vm V0 Vp newId s s' i c := by
  simp [phiPlusLin]

theorem phiPlusLin_single_zero (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (i : ℕ)
    (v : Cell 0) :
    phiPlusLin Vm V0 Vp newId s s' i (k := 0) (Finsupp.single v 1) = phiPlus0 Vp s v :=
  phiPlusLin_single Vm V0 Vp newId s s' i (k := 0) v

theorem homLin_single (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) (s s' : State d) (i : ℕ)
    {k : ℕ} (c : Cell (k + 1)) :
    homLin Vm V0 Vp newId s s' i (Finsupp.single c 1) = homCell Vm V0 Vp newId s s' i c := by
  simp [homLin]

private theorem sbdry_triangle {x y z : Fin d → ℝ} :
    sbdry (Finsupp.single ![x, y, z] (1 : ZMod 2)) =
      Finsupp.single ![y, z] (1 : ZMod 2) + Finsupp.single ![x, z] (1 : ZMod 2) +
      Finsupp.single ![x, y] (1 : ZMod 2) := by
  rw [sbdry_single, sbdrySimp, Fin.sum_univ_three]
  have h0 : (![x, y, z] ∘ (0 : Fin 3).succAbove) = ![y, z] := by
    ext i; fin_cases i <;> simp
  have h1 : (![x, y, z] ∘ (1 : Fin 3).succAbove) = ![x, z] := by
    ext i; fin_cases i <;> simp
  have h2 : (![x, y, z] ∘ (2 : Fin 3).succAbove) = ![x, y] := by
    ext i; fin_cases i
    · rfl
    · rfl
  rw [h0, h1, h2]

private theorem sbdry_edge {x y : Fin d → ℝ} :
    sbdry (Finsupp.single ![x, y] (1 : ZMod 2)) =
      Finsupp.single (fun _ => y) (1 : ZMod 2) + Finsupp.single (fun _ => x) (1 : ZMod 2) := by
  rw [sbdry_single, sbdrySimp, Fin.sum_univ_two]
  have h0 : (![x, y] ∘ (0 : Fin 2).succAbove) = fun _ => y := by
    ext i; fin_cases i; simp
  have h1 : (![x, y] ∘ (1 : Fin 2).succAbove) = fun _ => x := by
    ext i; fin_cases i; simp
  rw [h0, h1]

structure StepData (d n : ℕ) (A : ℕ → Fin d → ℝ) (ε : ℝ) (s s' : State d)
    (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ) : Prop where
  hε : 0 ≤ ε
  hidx_sub : ∀ v ∈ s.V, s.idx v ⊆ Finset.range n
  hge : ∀ v ∈ s.V, ∀ j ∈ s.idx v, 1 ≤ A j ⬝ᵥ s.coord v
  hge' : ∀ v ∈ s'.V, ∀ j ∈ s'.idx v, 1 ≤ A j ⬝ᵥ s'.coord v
  hun : Vm ∪ V0 ∪ Vp = s.V
  hd1 : Disjoint Vm V0
  hd2 : Disjoint Vm Vp
  hd3 : Disjoint V0 Vp
  hm : ∀ v ∈ Vm, A n ⬝ᵥ s.coord v < 1 + ε / 2
  hp : ∀ v ∈ Vp, 1 + ε / 2 < A n ⬝ᵥ s.coord v
  h0 : ∀ v ∈ V0, 1 ≤ A n ⬝ᵥ s.coord v ∧ A n ⬝ᵥ s.coord v ≤ 1 + ε
  hcm : ∀ u ∈ Vm, s'.coord u = s.coord u ∧ s'.idx u = s.idx u
  hc0 : ∀ v ∈ V0, s'.coord v = s.coord v ∧ s'.idx v = insert n (s.idx v)
  hcn : ∀ u ∈ Vm, ∀ w ∈ Vp, d - 1 ≤ (s.idx u ∩ s.idx w).card →
      s'.coord (newId u w) ∈ segment ℝ (s.coord u) (s.coord w) ∧
      1 ≤ A n ⬝ᵥ s'.coord (newId u w) ∧ A n ⬝ᵥ s'.coord (newId u w) ≤ 1 + ε ∧
      s'.idx (newId u w) = insert n (s.idx u ∩ s.idx w)
  hV' : ∀ v, v ∈ s'.V ↔ v ∈ Vm ∨ v ∈ V0 ∨
      ∃ u ∈ Vm, ∃ w ∈ Vp, d - 1 ≤ (s.idx u ∩ s.idx w).card ∧ v = newId u w

private theorem stepData_split {s s' : State d} {Vm V0 Vp : Finset ℕ} {newId : ℕ → ℕ → ℕ}
    {sd : StepData d n A ε s s' Vm V0 Vp newId} {v : ℕ} (hv : v ∈ s.V) :
    v ∈ Vm ∨ v ∈ V0 ∨ v ∈ Vp := by
  rw [← sd.hun] at hv; simp only [Finset.mem_union] at hv; tauto

private theorem stepData_edge_props {s s' : State d} {Vm V0 Vp : Finset ℕ} {newId : ℕ → ℕ → ℕ}
    (sd : StepData d n A ε s s' Vm V0 Vp newId)
    (e : Cell 1) (he : ValidCell d n s e) :
    ValidChain d (n + 1) s' (cutMinus1 Vm Vp newId e) ∧
    ChainIdx s' (cellIdx s e) (cutMinus1 Vm Vp newId e) ∧
    ValidChain d (n + 1) s' (cutZero1 Vm V0 Vp newId e) ∧
    ChainIdx s' (insert n (cellIdx s e)) (cutZero1 Vm V0 Vp newId e) ∧
    cbdry (cutMinus1 Vm Vp newId e) =
      cutMinusLin Vm V0 Vp newId n (cellBdry e) + cutZero1 Vm V0 Vp newId e ∧
    ChainIn (KSet A (insert n (cellIdx s e))) (phiPlus1 Vm Vp newId s s' e) ∧
    sbdry (phiPlus1 Vm Vp newId s s' e) =
      phiPlusLin Vm V0 Vp newId s s' n (cellBdry e) + realize s' (cutZero1 Vm V0 Vp newId e) ∧
    ChainIn (KSet A (cellIdx s e)) (hom1 Vm Vp newId s s' e) ∧
    sbdry (hom1 Vm Vp newId s s' e) =
      realizeCell s e + realize s' (cutMinus1 Vm Vp newId e) + phiPlus1 Vm Vp newId s s' e := by
  rcases e with ⟨u, w⟩
  obtain ⟨huV, hwV, hcard⟩ := he
  have h1 : ∀ x ∈ Vm, x ∉ V0 ∧ x ∉ Vp := fun x hx =>
    ⟨Finset.disjoint_left.1 sd.hd1 hx, Finset.disjoint_left.1 sd.hd2 hx⟩
  have h2 : ∀ x ∈ V0, x ∉ Vm ∧ x ∉ Vp := fun x hx =>
    ⟨Finset.disjoint_right.1 sd.hd1 hx, Finset.disjoint_left.1 sd.hd3 hx⟩
  have h3 : ∀ x ∈ Vp, x ∉ Vm ∧ x ∉ V0 := fun x hx =>
    ⟨Finset.disjoint_right.1 sd.hd2 hx, Finset.disjoint_right.1 sd.hd3 hx⟩
  have hcoord_nonp : ∀ x, x ∈ Vm ∨ x ∈ V0 → s'.coord x = s.coord x ∧ s.idx x ⊆ s'.idx x ∧ x ∈ s'.V := by
    rintro x (hx | hx)
    · exact ⟨(sd.hcm x hx).1, by rw [(sd.hcm x hx).2], (sd.hV' x).2 (Or.inl hx)⟩
    · exact ⟨(sd.hc0 x hx).1, by rw [(sd.hc0 x hx).2]; exact Finset.subset_insert _ _,
        (sd.hV' x).2 (Or.inr (Or.inl hx))⟩
  have hu_ge : ∀ j ∈ s.idx u ∩ s.idx w, 1 ≤ A j ⬝ᵥ s.coord u := fun j hj =>
    sd.hge u huV j (Finset.mem_inter.1 hj).1
  have hw_ge : ∀ j ∈ s.idx u ∩ s.idx w, 1 ≤ A j ⬝ᵥ s.coord w := fun j hj =>
    sd.hge w hwV j (Finset.mem_inter.1 hj).2
  rcases stepData_split (sd := sd) huV with hu | hu | hu <;>
  rcases stepData_split (sd := sd) hwV with hw | hw | hw
  · have hup := (h1 u hu).2; have hwp := (h1 w hw).2
    have hcu := hcoord_nonp u (Or.inl hu); have hcw := hcoord_nonp w (Or.inl hw)
    have hsub : s.idx u ∩ s.idx w ⊆ s'.idx u ∩ s'.idx w := Finset.inter_subset_inter hcu.2.1 hcw.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self]
      exact validChain_single (k := 1) ⟨hcu.2.2, hcw.2.2, le_trans hcard (Finset.card_le_card hsub)⟩
    · intro τ hτ
      simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact hsub
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact validChain_zero _ _ _
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIdx_zero _ _
    · simp only [cutMinus1, cutZero1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true,
        and_self, cbdry, cutMinusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, cellBdry, map_add, cutMinusCell, cutMinus0, add_zero]
    · simp only [phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte]; exact chainIn_zero _
    · simp only [phiPlus1, cutZero1, hup, hwp, and_false, false_and, or_self, ↓reduceIte, map_zero,
        cellBdry, map_add, phiPlusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, phiPlusCell, phiPlus0, add_zero]
    · simp only [hom1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIn_zero _
    · simp only [hom1, cutMinus1, phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte,
        not_false_eq_true, and_self, map_zero, realize, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, realizeCell, hcu.1, hcw.1,
        add_zero, finsupp_zmod2_add_self]
  · have hup := (h1 u hu).2; have hwp := (h2 w hw).2
    have hcu := hcoord_nonp u (Or.inl hu); have hcw := hcoord_nonp w (Or.inr hw)
    have hsub : s.idx u ∩ s.idx w ⊆ s'.idx u ∩ s'.idx w := Finset.inter_subset_inter hcu.2.1 hcw.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self]
      exact validChain_single (k := 1) ⟨hcu.2.2, hcw.2.2, le_trans hcard (Finset.card_le_card hsub)⟩
    · intro τ hτ
      simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact hsub
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact validChain_zero _ _ _
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIdx_zero _ _
    · simp only [cutMinus1, cutZero1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true,
        and_self, cbdry, cutMinusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, cellBdry, map_add, cutMinusCell, cutMinus0, add_zero]
    · simp only [phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte]; exact chainIn_zero _
    · simp only [phiPlus1, cutZero1, hup, hwp, and_false, false_and, or_self, ↓reduceIte, map_zero,
        cellBdry, map_add, phiPlusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, phiPlusCell, phiPlus0, add_zero]
    · simp only [hom1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIn_zero _
    · simp only [hom1, cutMinus1, phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte,
        not_false_eq_true, and_self, map_zero, realize, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, realizeCell, hcu.1, hcw.1,
        add_zero, finsupp_zmod2_add_self]
  · have hup := (h1 u hu).2
    have hcu := hcoord_nonp u (Or.inl hu)
    obtain ⟨hseg, hmn_ge, _, hmn_idx⟩ := sd.hcn u hu w hw hcard
    have hmV' : newId u w ∈ s'.V := (sd.hV' _).2 (Or.inr (Or.inr ⟨u, hu, w, hw, hcard, rfl⟩))
    have hsub : s.idx u ∩ s.idx w ⊆ s'.idx u ∩ s'.idx (newId u w) := by
      rw [hmn_idx, (sd.hcm u hu).2]
      intro j hj; exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hj).1, Finset.mem_insert_of_mem hj⟩
    have hmK : s'.coord (newId u w) ∈ KSet A (s.idx u ∩ s.idx w) :=
      (KSet_convex A _).segment_subset hu_ge hw_ge hseg
    have hwp_ge : 1 ≤ A n ⬝ᵥ s.coord w := by have := sd.hp w hw; have := sd.hε; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hu, hw, and_self, ↓reduceIte]
      exact validChain_single (k := 1) ⟨hcu.2.2, hmV', le_trans hcard (Finset.card_le_card hsub)⟩
    · intro τ hτ
      simp only [cutMinus1, hu, hw, and_self, ↓reduceIte] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact hsub
    · simp only [cutZero1, hu, hw, and_self, ↓reduceIte]; exact validChain_single (k := 0) hmV'
    · intro τ hτ
      simp only [cutZero1, hu, hw, and_self, ↓reduceIte] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; simp only [cellIdx, hmn_idx]; exact Finset.Subset.rfl
    · simp only [cutMinus1, cutZero1, hu, hw, hup, and_self, ↓reduceIte, cbdry, cutMinusLin,
        Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul,
        cellBdry, map_add, cutMinusCell, cutMinus0, add_zero]
    · simp only [phiPlus1, hu, hw, and_self, ↓reduceIte]
      refine chainIn_single (KSet_convex A _) fun r => ?_
      fin_cases r
      · rw [KSet_insert]; exact ⟨hmn_ge, hmK⟩
      · rw [KSet_insert]; exact ⟨hwp_ge, hw_ge⟩
    · simp only [phiPlus1, cutZero1, hu, hw, hup, and_self, ↓reduceIte, cellBdry, map_add,
        phiPlusLin, realize, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        one_smul, phiPlusCell, phiPlus0, zero_add, realizeCell, sbdry_edge]
    · simp only [hom1, hu, hw, and_self, ↓reduceIte]
      refine chainIn_single (KSet_convex A _) fun r => ?_
      fin_cases r
      · exact hu_ge
      · exact hmK
      · exact hw_ge
    · simp only [hom1, cutMinus1, phiPlus1, hu, hw, and_self, ↓reduceIte, realize,
        Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul,
        realizeCell, hcu.1, sbdry_triangle]
      abel
  · have hup := (h2 u hu).2; have hwp := (h1 w hw).2
    have hcu := hcoord_nonp u (Or.inr hu); have hcw := hcoord_nonp w (Or.inl hw)
    have hsub : s.idx u ∩ s.idx w ⊆ s'.idx u ∩ s'.idx w := Finset.inter_subset_inter hcu.2.1 hcw.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self]
      exact validChain_single (k := 1) ⟨hcu.2.2, hcw.2.2, le_trans hcard (Finset.card_le_card hsub)⟩
    · intro τ hτ
      simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact hsub
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact validChain_zero _ _ _
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIdx_zero _ _
    · simp only [cutMinus1, cutZero1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true,
        and_self, cbdry, cutMinusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, cellBdry, map_add, cutMinusCell, cutMinus0, add_zero]
    · simp only [phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte]; exact chainIn_zero _
    · simp only [phiPlus1, cutZero1, hup, hwp, and_false, false_and, or_self, ↓reduceIte, map_zero,
        cellBdry, map_add, phiPlusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, phiPlusCell, phiPlus0, add_zero]
    · simp only [hom1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIn_zero _
    · simp only [hom1, cutMinus1, phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte,
        not_false_eq_true, and_self, map_zero, realize, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, realizeCell, hcu.1, hcw.1,
        add_zero, finsupp_zmod2_add_self]
  · have hup := (h2 u hu).2; have hwp := (h2 w hw).2
    have hcu := hcoord_nonp u (Or.inr hu); have hcw := hcoord_nonp w (Or.inr hw)
    have hsub : s.idx u ∩ s.idx w ⊆ s'.idx u ∩ s'.idx w := Finset.inter_subset_inter hcu.2.1 hcw.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self]
      exact validChain_single (k := 1) ⟨hcu.2.2, hcw.2.2, le_trans hcard (Finset.card_le_card hsub)⟩
    · intro τ hτ
      simp only [cutMinus1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true, and_self] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact hsub
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact validChain_zero _ _ _
    · simp only [cutZero1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIdx_zero _ _
    · simp only [cutMinus1, cutZero1, hup, hwp, and_false, false_and, ↓reduceIte, not_false_eq_true,
        and_self, cbdry, cutMinusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, cellBdry, map_add, cutMinusCell, cutMinus0, add_zero]
    · simp only [phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte]; exact chainIn_zero _
    · simp only [phiPlus1, cutZero1, hup, hwp, and_false, false_and, or_self, ↓reduceIte, map_zero,
        cellBdry, map_add, phiPlusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, phiPlusCell, phiPlus0, add_zero]
    · simp only [hom1, hup, hwp, and_false, false_and, ↓reduceIte]; exact chainIn_zero _
    · simp only [hom1, cutMinus1, phiPlus1, hup, hwp, and_false, false_and, or_self, ↓reduceIte,
        not_false_eq_true, and_self, map_zero, realize, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, realizeCell, hcu.1, hcw.1,
        add_zero, finsupp_zmod2_add_self]
  · have hum := (h2 u hu).1; have hup := (h2 u hu).2
    have hcu := hcoord_nonp u (Or.inr hu)
    have hwp_ge : 1 ≤ A n ⬝ᵥ s.coord w := by have := sd.hp w hw; have := sd.hε; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hum, hup, hw, false_and, and_false, not_true_eq_false, ↓reduceIte]
      exact validChain_zero _ _ _
    · simp only [cutMinus1, hum, hup, hw, false_and, and_false, not_true_eq_false, ↓reduceIte]
      exact chainIdx_zero _ _
    · simp only [cutZero1, hum, hup, hu, hw, false_and, and_self, ↓reduceIte]
      exact validChain_single (k := 0) hcu.2.2
    · intro τ hτ
      simp only [cutZero1, hum, hup, hu, hw, false_and, and_self, ↓reduceIte] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      rw [heq]; simp only [cellIdx, (sd.hc0 u hu).2]
      exact Finset.insert_subset_insert n Finset.inter_subset_left
    · simp only [cutMinus1, cutZero1, hum, hup, hu, hw, false_and, and_false, not_true_eq_false,
        and_self, ↓reduceIte, map_zero, cellBdry, map_add, cutMinusLin,
        Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul,
        cutMinusCell, cutMinus0, add_zero, finsupp_zmod2_add_self]
    · simp only [phiPlus1, hum, hup, hw, false_and, or_true, ↓reduceIte]
      refine chainIn_single (KSet_convex A _) fun r => ?_
      fin_cases r
      · rw [KSet_insert]; exact ⟨(sd.h0 u hu).1, hu_ge⟩
      · rw [KSet_insert]; exact ⟨hwp_ge, hw_ge⟩
    · simp only [phiPlus1, cutZero1, hum, hup, hu, hw, false_and, or_true, and_self, ↓reduceIte,
        cellBdry, map_add, phiPlusLin, realize, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, phiPlusCell, phiPlus0, zero_add,
        realizeCell, hcu.1, sbdry_edge]
    · simp only [hom1, hum, hup, false_and, ↓reduceIte]; exact chainIn_zero _
    · simp only [hom1, cutMinus1, phiPlus1, hum, hup, hw, false_and, and_false, not_true_eq_false,
        or_true, ↓reduceIte, map_zero, realizeCell, add_zero, finsupp_zmod2_add_self]
  · have hum := (h3 u hu).1; have hwp := (h1 w hw).2
    have hcw := hcoord_nonp w (Or.inl hw)
    have hcard' : d - 1 ≤ (s.idx w ∩ s.idx u).card := by rwa [Finset.inter_comm]
    obtain ⟨hseg, hmn_ge, _, hmn_idx⟩ := sd.hcn w hw u hu hcard'
    have hmV' : newId w u ∈ s'.V := (sd.hV' _).2 (Or.inr (Or.inr ⟨w, hw, u, hu, hcard', rfl⟩))
    have hsub : s.idx u ∩ s.idx w ⊆ s'.idx (newId w u) ∩ s'.idx w := by
      rw [hmn_idx, (sd.hcm w hw).2, Finset.inter_comm (s.idx w)]
      intro j hj; exact Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem hj, (Finset.mem_inter.1 hj).2⟩
    have hmK : s'.coord (newId w u) ∈ KSet A (s.idx u ∩ s.idx w) :=
      (KSet_convex A _).segment_subset hw_ge hu_ge hseg
    have hup_ge : 1 ≤ A n ⬝ᵥ s.coord u := by have := sd.hp u hu; have := sd.hε; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hum, hwp, hu, hw, and_self, ↓reduceIte]
      exact validChain_single (k := 1) ⟨hmV', hcw.2.2, le_trans hcard (Finset.card_le_card hsub)⟩
    · intro τ hτ
      simp only [cutMinus1, hum, hwp, hu, hw, and_self, ↓reduceIte] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact hsub
    · simp only [cutZero1, hum, hwp, hu, hw, and_self, ↓reduceIte]
      exact validChain_single (k := 0) hmV'
    · intro τ hτ
      simp only [cutZero1, hum, hwp, hu, hw, and_self, ↓reduceIte] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; simp only [cellIdx, hmn_idx, Finset.inter_comm]; exact Finset.Subset.rfl
    · simp only [cutMinus1, cutZero1, hum, hwp, hu, hw, and_self, ↓reduceIte,
        cbdry, cutMinusLin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        one_smul, cellBdry, map_add, cutMinusCell, cutMinus0]
      abel
    · simp only [phiPlus1, hum, hwp, hu, hw, and_self, ↓reduceIte]
      refine chainIn_single (KSet_convex A _) fun r => ?_
      fin_cases r
      · rw [KSet_insert]; exact ⟨hup_ge, hu_ge⟩
      · rw [KSet_insert]; exact ⟨hmn_ge, hmK⟩
    · simp only [phiPlus1, cutZero1, hum, hwp, hu, hw, and_self, ↓reduceIte, cellBdry,
        map_add, phiPlusLin, realize, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, one_smul, phiPlusCell, phiPlus0, add_zero, realizeCell, sbdry_edge,
        add_comm]
    · simp only [hom1, hum, hwp, hu, hw, and_self, ↓reduceIte]
      refine chainIn_single (KSet_convex A _) fun r => ?_
      fin_cases r
      · exact hu_ge
      · exact hmK
      · exact hw_ge
    · simp only [hom1, cutMinus1, phiPlus1, hum, hwp, hu, hw, and_self, ↓reduceIte,
        realize, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul,
        realizeCell, hcw.1, sbdry_triangle]
      abel
  · have hum := (h3 u hu).1; have hu0 := (h3 u hu).2; have hwm := (h2 w hw).1; have hwp := (h2 w hw).2
    have hcw := hcoord_nonp w (Or.inr hw)
    have hup_ge : 1 ≤ A n ⬝ᵥ s.coord u := by have := sd.hp u hu; have := sd.hε; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hum, hwm, hu, false_and, and_false, not_true_eq_false, ↓reduceIte]
      exact validChain_zero _ _ _
    · simp only [cutMinus1, hum, hwm, hu, false_and, and_false, not_true_eq_false, ↓reduceIte]
      exact chainIdx_zero _ _
    · simp only [cutZero1, hum, hu0, hwm, hu, hw, false_and, and_false, and_self, ↓reduceIte]
      exact validChain_single (k := 0) hcw.2.2
    · intro τ hτ
      simp only [cutZero1, hum, hu0, hwm, hu, hw, false_and, and_false, and_self, ↓reduceIte] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      rw [heq]; simp only [cellIdx, (sd.hc0 w hw).2]
      exact Finset.insert_subset_insert n Finset.inter_subset_right
    · simp only [cutMinus1, cutZero1, hum, hu0, hwm, hwp, hu, hw, false_and, and_false,
        not_true_eq_false, and_self, ↓reduceIte, map_zero, cellBdry, map_add, cutMinusLin,
        Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul,
        cutMinusCell, cutMinus0, zero_add, finsupp_zmod2_add_self]
    · simp only [phiPlus1, hum, hwm, hu, false_and, and_false, true_or, ↓reduceIte]
      refine chainIn_single (KSet_convex A _) fun r => ?_
      fin_cases r
      · rw [KSet_insert]; exact ⟨hup_ge, hu_ge⟩
      · rw [KSet_insert]; exact ⟨(sd.h0 w hw).1, hw_ge⟩
    · simp only [phiPlus1, cutZero1, hum, hu0, hwm, hwp, hu, hw, and_false, true_or,
        and_self, ↓reduceIte, cellBdry, map_add, phiPlusLin, realize,
        Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul,
        phiPlusCell, phiPlus0, add_zero, realizeCell, hcw.1, sbdry_edge, add_comm]
    · simp only [hom1, hum, hwm, false_and, and_false, ↓reduceIte]; exact chainIn_zero _
    · simp only [hom1, cutMinus1, phiPlus1, hum, hwm, hu, false_and, and_false, not_true_eq_false,
        true_or, ↓reduceIte, map_zero, realizeCell, add_zero, finsupp_zmod2_add_self]
  · have hum := (h3 u hu).1; have hu0 := (h3 u hu).2; have hwm := (h3 w hw).1; have hw0 := (h3 w hw).2
    have hup_ge : 1 ≤ A n ⬝ᵥ s.coord u := by have := sd.hp u hu; have := sd.hε; linarith
    have hwp_ge : 1 ≤ A n ⬝ᵥ s.coord w := by have := sd.hp w hw; have := sd.hε; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cutMinus1, hum, hwm, hu, false_and, and_false, not_true_eq_false, ↓reduceIte]
      exact validChain_zero _ _ _
    · simp only [cutMinus1, hum, hwm, hu, false_and, and_false, not_true_eq_false, ↓reduceIte]
      exact chainIdx_zero _ _
    · simp only [cutZero1, hum, hu0, hwm, hw0, false_and, and_false, ↓reduceIte]
      exact validChain_zero _ _ _
    · simp only [cutZero1, hum, hu0, hwm, hw0, false_and, and_false, ↓reduceIte]
      exact chainIdx_zero _ _
    · simp only [cutMinus1, cutZero1, hum, hu0, hwm, hw0, hu, hw, false_and, and_false,
        not_true_eq_false, ↓reduceIte, map_zero, cellBdry, map_add, cutMinusLin,
        Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul,
        cutMinusCell, cutMinus0, add_zero]
    · simp only [phiPlus1, hum, hwm, hu, false_and, and_false, true_or, ↓reduceIte]
      refine chainIn_single (KSet_convex A _) fun r => ?_
      fin_cases r
      · rw [KSet_insert]; exact ⟨hup_ge, hu_ge⟩
      · rw [KSet_insert]; exact ⟨hwp_ge, hw_ge⟩
    · simp only [phiPlus1, cutZero1, hum, hu0, hwm, hw0, hu, hw, false_and, and_false, true_or,
        ↓reduceIte, cellBdry, map_add, phiPlusLin, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, phiPlusCell, phiPlus0, map_zero, add_zero,
        sbdry_edge, add_comm]
    · simp only [hom1, hum, hwm, false_and, and_false, ↓reduceIte]; exact chainIn_zero _
    · simp only [hom1, cutMinus1, phiPlus1, hum, hwm, hu, false_and, and_false, not_true_eq_false,
        true_or, ↓reduceIte, map_zero, realizeCell, add_zero, finsupp_zmod2_add_self]

/-! Inductive theorem for all `k ≥ 1` -/

theorem cutCell_props {s s' : State d} {Vm V0 Vp : Finset ℕ} {newId : ℕ → ℕ → ℕ}
    (sd : StepData d n A ε s s' Vm V0 Vp newId) :
    ∀ {k : ℕ} (c : Cell (k + 1)), ValidCell d n s c →
      ValidChain d (n + 1) s' (cutMinusCell Vm V0 Vp newId n c) ∧
      ChainIdx s' (cellIdx s c) (cutMinusCell Vm V0 Vp newId n c) ∧
      ValidChain d (n + 1) s' (cutZeroCell Vm V0 Vp newId n c) ∧
      ChainIdx s' (insert n (cellIdx s c)) (cutZeroCell Vm V0 Vp newId n c) ∧
      cbdry (cutMinusCell Vm V0 Vp newId n c) =
        cutMinusLin Vm V0 Vp newId n (cellBdry c) + cutZeroCell Vm V0 Vp newId n c ∧
      (match k, c with
       | 0, _ => True
       | _ + 1, c => cbdry (cutZeroCell Vm V0 Vp newId n c) = cutZeroLin Vm V0 Vp newId n c.2) ∧
      ChainIn (KSet A (insert n (cellIdx s c))) (phiPlusCell Vm V0 Vp newId s s' n c) ∧
      sbdry (phiPlusCell Vm V0 Vp newId s s' n c) =
        phiPlusLin Vm V0 Vp newId s s' n (cellBdry c) + realize s' (cutZeroCell Vm V0 Vp newId n c) ∧
      ChainIn (KSet A (cellIdx s c)) (homCell Vm V0 Vp newId s s' n c) ∧
      sbdry (homCell Vm V0 Vp newId s s' n c) =
        realizeCell s c + realize s' (cutMinusCell Vm V0 Vp newId n c) +
        phiPlusCell Vm V0 Vp newId s s' n c +
        (match k, c with
         | 0, _ => 0
         | _ + 1, c => homLin Vm V0 Vp newId s s' n c.2)
  | 0, e, he => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := stepData_edge_props sd e he
    refine ⟨h1, h2, h3, h4, h5, trivial, h6, h7, h8, ?_⟩
    change sbdry (hom1 Vm Vp newId s s' e) =
      realizeCell s e + realize s' (cutMinus1 Vm Vp newId e) + phiPlus1 Vm Vp newId s s' e + 0
    rw [add_zero]
    exact h9
  | 1, c, hc => by
    rcases c with ⟨idx, b⟩
    obtain ⟨hidx_sub, hidx_card, hb0, hsub⟩ := hc
    simp only at hidx_sub hidx_card hb0 hsub
    have hnotmem : n ∉ idx := fun h => by
      have := Finset.mem_range.1 (hidx_sub h); omega
    have hcard_ins : d - 1 ≤ (insert n idx).card := by
      rw [Finset.card_insert_of_notMem hnotmem]; omega
    let bm := cutMinusLin Vm V0 Vp newId n b
    let b0 := cutZeroLin Vm V0 Vp newId n b
    have hbm_val : ValidChain d (n + 1) s' bm := by
      dsimp only [bm]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine validChain_sum _ _ fun e he => ?_
      rw [cutMinusLin_single]
      exact (stepData_edge_props sd e (hsub e he).1).1
    have hbm_idx : ChainIdx s' idx bm := by
      dsimp only [bm]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIdx_sum _ _ fun e he => ?_
      rw [cutMinusLin_single]
      exact chainIdx_mono (hsub e he).2 (stepData_edge_props sd e (hsub e he).1).2.1
    have hb0_val : ValidChain d (n + 1) s' b0 := by
      dsimp only [b0]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine validChain_sum _ _ fun e he => ?_
      rw [cutZeroLin_single]
      exact (stepData_edge_props sd e (hsub e he).1).2.2.1
    have hb0_idx : ChainIdx s' (insert n idx) b0 := by
      dsimp only [b0]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIdx_sum _ _ fun e he => ?_
      rw [cutZeroLin_single]
      exact chainIdx_mono (Finset.insert_subset_insert n (hsub e he).2)
        (stepData_edge_props sd e (hsub e he).1).2.2.2.1
    have hcbm : cbdry bm = b0 := by
      have hsum : cbdry bm = cutMinusLin Vm V0 Vp newId n (cbdry b) + b0 := by
        dsimp only [bm, b0]
        rw [finsupp_zmod2_eq_sum b, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [cutMinusLin_single, cutZeroLin_single, cbdry_single]
        exact (stepData_edge_props sd e (hsub e he).1).2.2.2.2.1
      rw [hsum, hb0, map_zero, zero_add]
    have haug : aug0 b0 = 0 := by rw [← hcbm]; exact aug0_cbdry bm
    have hc0_eq : cutZeroCell Vm V0 Vp newId n (k := 1) (idx, b) = cone0 b0 := rfl
    have hc0_bdry : cbdry (cone0 b0) = b0 := cbdry_cone0 haug
    have hc0_val : ValidChain d (n + 1) s' (cone0 b0) := by
      intro e he
      obtain ⟨he1, he2⟩ := cone0_mem he
      have hinter : insert n idx ⊆ s'.idx e.1 ∩ s'.idx e.2 :=
        Finset.subset_inter (hb0_idx e.1 he1) (hb0_idx e.2 he2)
      exact ⟨hb0_val e.1 he1, hb0_val e.2 he2, le_trans hcard_ins (Finset.card_le_card hinter)⟩
    have hc0_idx : ChainIdx s' (insert n idx) (cone0 b0) := by
      intro e he
      obtain ⟨he1, he2⟩ := cone0_mem he
      exact Finset.subset_inter (hb0_idx e.1 he1) (hb0_idx e.2 he2)
    have hcm_cell : ValidCell d (n + 1) s' (k := 2) (idx, bm + cone0 b0) := by
      refine ⟨Finset.Subset.trans hidx_sub (Finset.range_mono (Nat.le_succ n)), hidx_card, ?_, ?_⟩
      · rw [map_add, hcbm, hc0_bdry, finsupp_zmod2_add_self]
      · intro e he
        exact ⟨validChain_add hbm_val hc0_val e he,
          chainIdx_add hbm_idx (chainIdx_mono (Finset.subset_insert n idx) hc0_idx) e he⟩
    have hcm_eq : cutMinusCell Vm V0 Vp newId n (k := 2) (idx, b) =
        Finsupp.single (idx, bm + cone0 b0) (1 : ZMod 2) := rfl
    have hbp_in : ChainIn (KSet A (insert n idx)) (phiPlusLin Vm V0 Vp newId s s' n b) := by
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIn_sum _ _ fun e he => ?_
      rw [phiPlusLin_single]
      exact chainIn_mono (KSet_anti (Finset.insert_subset_insert n (hsub e he).2))
        (stepData_edge_props sd e (hsub e he).1).2.2.2.2.2.1
    have hbp_bdry : sbdry (phiPlusLin Vm V0 Vp newId s s' n b) = realize s' b0 := by
      have hsum : sbdry (phiPlusLin Vm V0 Vp newId s s' n b) =
          phiPlusLin Vm V0 Vp newId s s' n (cbdry b) + realize s' b0 := by
        dsimp only [b0]
        rw [finsupp_zmod2_eq_sum b, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [phiPlusLin_single, cbdry_single, cutZeroLin_single]
        exact (stepData_edge_props sd e (hsub e he).1).2.2.2.2.2.2.1
      rw [hsum, hb0, map_zero, zero_add]
    have halpha_bdry : sbdry (phiPlusLin Vm V0 Vp newId s s' n b + realize s' (cone0 b0)) = 0 := by
      rw [map_add, hbp_bdry, sbdry_realize s' hc0_val, hc0_bdry, finsupp_zmod2_add_self]
    have halpha_in : ChainIn (KSet A (insert n idx))
        (phiPlusLin Vm V0 Vp newId s s' n b + realize s' (cone0 b0)) :=
      chainIn_add hbp_in (realize_in_KSet sd.hge' hc0_val hc0_idx)
    have hpp_eq : phiPlusCell Vm V0 Vp newId s s' n (k := 2) (idx, b) =
        coneChain (phiPlusLin Vm V0 Vp newId s s' n b + realize s' (cone0 b0)) := rfl
    have hpp_in : ChainIn (KSet A (insert n idx)) (phiPlusCell Vm V0 Vp newId s s' n (k := 2) (idx, b)) :=
      hpp_eq ▸ chainIn_coneChain (KSet_convex A _) halpha_in
    have hpp_bdry : sbdry (phiPlusCell Vm V0 Vp newId s s' n (k := 2) (idx, b)) =
        phiPlusLin Vm V0 Vp newId s s' n b + realize s' (cone0 b0) :=
      hpp_eq ▸ sbdry_coneChain halpha_bdry
    have hbh_in : ChainIn (KSet A idx) (homLin Vm V0 Vp newId s s' n b) := by
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIn_sum _ _ fun e he => ?_
      rw [homLin_single]
      exact chainIn_mono (KSet_anti (hsub e he).2)
        (stepData_edge_props sd e (hsub e he).1).2.2.2.2.2.2.2.1
    have hbh_bdry : sbdry (homLin Vm V0 Vp newId s s' n b) =
        realize s b + realize s' bm + phiPlusLin Vm V0 Vp newId s s' n b := by
      dsimp only [bm]
      rw [finsupp_zmod2_eq_sum b, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [homLin_single, realize_single, cutMinusLin_single, phiPlusLin_single]
      exact (stepData_edge_props sd e (hsub e he).1).2.2.2.2.2.2.2.2
    have hcm_real_bdry : sbdry (realize s' (cutMinusCell Vm V0 Vp newId n (k := 2) (idx, b))) =
        realize s' bm + realize s' (cone0 b0) := by
      rw [hcm_eq, realize_single (k := 2), sbdry_realizeCell s' (k := 1) (idx, bm + cone0 b0) hcm_cell]
      exact map_add (realize s') bm (cone0 b0)
    have hbeta_bdry : sbdry (realizeCell s (k := 2) (idx, b) +
        realize s' (cutMinusCell Vm V0 Vp newId n (k := 2) (idx, b)) +
        phiPlusCell Vm V0 Vp newId s s' n (k := 2) (idx, b) +
        homLin Vm V0 Vp newId s s' n b) = 0 := by
      rw [map_add, map_add, map_add,
        sbdry_realizeCell s (k := 1) (idx, b) ⟨hidx_sub, hidx_card, hb0, hsub⟩,
        hcm_real_bdry, hpp_bdry, hbh_bdry]
      simp only [cellBdry]
      have hcanc : ∀ x y z w : SimpChain d 1, (x + (y + w) + (z + w) + (x + y + z)) = 0 := by
        intro x y z w
        calc x + (y + w) + (z + w) + (x + y + z)
            = (x + x) + (y + y) + (z + z) + (w + w) := by abel
          _ = 0 := by simp [finsupp_zmod2_add_self]
      exact hcanc _ _ _ _
    have hbeta_in : ChainIn (KSet A idx) (realizeCell s (k := 2) (idx, b) +
        realize s' (cutMinusCell Vm V0 Vp newId n (k := 2) (idx, b)) +
        phiPlusCell Vm V0 Vp newId s s' n (k := 2) (idx, b) +
        homLin Vm V0 Vp newId s s' n b) := by
      refine chainIn_add (chainIn_add (chainIn_add ?_ ?_) ?_) hbh_in
      · exact realizeCell_in_KSet sd.hge (k := 2) (idx, b) ⟨hidx_sub, hidx_card, hb0, hsub⟩
      · rw [hcm_eq]
        exact realize_in_KSet sd.hge' (validChain_single (k := 2) hcm_cell) (fun τ hτ => by
          have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
          subst heq; exact Finset.Subset.rfl)
      · exact chainIn_mono (KSet_anti (Finset.subset_insert n idx)) hpp_in
    refine ⟨hcm_eq ▸ validChain_single (k := 2) hcm_cell, ?_, hc0_val, hc0_idx, ?_, hc0_bdry, hpp_in,
      hpp_bdry, chainIn_coneChain (KSet_convex A _) hbeta_in, sbdry_coneChain hbeta_bdry⟩
    · intro τ hτ
      rw [hcm_eq] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact Finset.Subset.rfl
    · rw [hcm_eq, cbdry_single (k := 1)]; rfl
  | r + 2, c, hc => by
    rcases c with ⟨idx, b⟩
    obtain ⟨hidx_sub, hidx_card, hb0, hsub⟩ := hc
    simp only at hidx_sub hidx_card hb0 hsub
    have hnotmem : n ∉ idx := fun h => by
      have := Finset.mem_range.1 (hidx_sub h); omega
    have hcard_ins : d - (r + 2) ≤ (insert n idx).card := by
      rw [Finset.card_insert_of_notMem hnotmem]; omega
    let bm := cutMinusLin Vm V0 Vp newId n b
    let b0 := cutZeroLin Vm V0 Vp newId n b
    have ih_sub : ∀ τ ∈ b.support, _ := fun τ hτ =>
      cutCell_props sd (k := r + 1) τ (hsub τ hτ).1
    have hbm_val : ValidChain d (n + 1) s' bm := by
      dsimp only [bm]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine validChain_sum _ _ fun τ hτ => ?_
      rw [cutMinusLin_single]; exact (ih_sub τ hτ).1
    have hbm_idx : ChainIdx s' idx bm := by
      dsimp only [bm]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIdx_sum _ _ fun τ hτ => ?_
      rw [cutMinusLin_single]
      exact chainIdx_mono (hsub τ hτ).2 (ih_sub τ hτ).2.1
    have hb0_val : ValidChain d (n + 1) s' b0 := by
      dsimp only [b0]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine validChain_sum _ _ fun τ hτ => ?_
      rw [cutZeroLin_single]; exact (ih_sub τ hτ).2.2.1
    have hb0_idx : ChainIdx s' (insert n idx) b0 := by
      dsimp only [b0]
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIdx_sum _ _ fun τ hτ => ?_
      rw [cutZeroLin_single]
      exact chainIdx_mono (Finset.insert_subset_insert n (hsub τ hτ).2) (ih_sub τ hτ).2.2.2.1
    have hb0_bdry : cbdry b0 = 0 := by
      have hsum : cbdry b0 = cutZeroLin Vm V0 Vp newId n (cbdry b) := by
        dsimp only [b0]
        rw [finsupp_zmod2_eq_sum b, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [cutZeroLin_single, cbdry_single]
        exact (ih_sub τ hτ).2.2.2.2.2.1
      rw [hsum, hb0, map_zero]
    have hc0_cell : ValidCell d (n + 1) s' (k := r + 2) (insert n idx, b0) := by
      refine ⟨Finset.insert_subset (Finset.mem_range.2 (Nat.lt_succ_self n))
        (Finset.Subset.trans hidx_sub (Finset.range_mono (Nat.le_succ n))),
        hcard_ins, hb0_bdry, fun τ hτ => ⟨hb0_val τ hτ, hb0_idx τ hτ⟩⟩
    have hc0_eq : cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b) =
        Finsupp.single (insert n idx, b0) 1 := rfl
    have hc0_val : ValidChain d (n + 1) s' (cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b)) :=
      hc0_eq ▸ validChain_single (k := r + 2) hc0_cell
    have hc0_idx : ChainIdx s' (insert n idx) (cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b)) := by
      intro τ hτ
      rw [hc0_eq] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact Finset.Subset.rfl
    have hcbm : cbdry bm = b0 := by
      have hsum : cbdry bm = cutMinusLin Vm V0 Vp newId n (cbdry b) + b0 := by
        dsimp only [bm, b0]
        rw [finsupp_zmod2_eq_sum b, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [cutMinusLin_single, cutZeroLin_single, cbdry_single]
        exact (ih_sub τ hτ).2.2.2.2.1
      rw [hsum, hb0, map_zero, zero_add]
    have hcm_cell : ValidCell d (n + 1) s' (k := r + 3)
        (idx, bm + cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b)) := by
      refine ⟨Finset.Subset.trans hidx_sub (Finset.range_mono (Nat.le_succ n)), hidx_card, ?_, ?_⟩
      · rw [map_add, hcbm, hc0_eq, cbdry_single (k := r + 1), cellBdry, finsupp_zmod2_add_self]
      · intro τ hτ
        exact ⟨validChain_add hbm_val hc0_val τ hτ,
          chainIdx_add hbm_idx (chainIdx_mono (Finset.subset_insert n idx) hc0_idx) τ hτ⟩
    have hcm_eq : cutMinusCell Vm V0 Vp newId n (k := r + 3) (idx, b) =
        Finsupp.single (idx, bm + cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b)) 1 := rfl
    have hbp_in : ChainIn (KSet A (insert n idx)) (phiPlusLin Vm V0 Vp newId s s' n b) := by
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIn_sum _ _ fun τ hτ => ?_
      rw [phiPlusLin_single]
      exact chainIn_mono (KSet_anti (Finset.insert_subset_insert n (hsub τ hτ).2))
        (ih_sub τ hτ).2.2.2.2.2.2.1
    have hbp_bdry : sbdry (phiPlusLin Vm V0 Vp newId s s' n b) = realize s' b0 := by
      have hsum : sbdry (phiPlusLin Vm V0 Vp newId s s' n b) =
          phiPlusLin Vm V0 Vp newId s s' n (cbdry b) + realize s' b0 := by
        dsimp only [b0]
        rw [finsupp_zmod2_eq_sum b, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [phiPlusLin_single, cbdry_single, cutZeroLin_single]
        exact (ih_sub τ hτ).2.2.2.2.2.2.2.1
      rw [hsum, hb0, map_zero, zero_add]
    have halpha_bdry : sbdry (phiPlusLin Vm V0 Vp newId s s' n b +
        realize s' (cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b))) = 0 := by
      rw [map_add, hbp_bdry, sbdry_realize s' hc0_val, hc0_eq, cbdry_single (k := r + 1),
        cellBdry, finsupp_zmod2_add_self]
    have halpha_in : ChainIn (KSet A (insert n idx))
        (phiPlusLin Vm V0 Vp newId s s' n b +
          realize s' (cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b))) :=
      chainIn_add hbp_in (realize_in_KSet sd.hge' hc0_val hc0_idx)
    have hpp_eq : phiPlusCell Vm V0 Vp newId s s' n (k := r + 3) (idx, b) =
        coneChain (phiPlusLin Vm V0 Vp newId s s' n b +
          realize s' (cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b))) := rfl
    have hpp_in : ChainIn (KSet A (insert n idx))
        (phiPlusCell Vm V0 Vp newId s s' n (k := r + 3) (idx, b)) :=
      hpp_eq ▸ chainIn_coneChain (KSet_convex A _) halpha_in
    have hpp_bdry : sbdry (phiPlusCell Vm V0 Vp newId s s' n (k := r + 3) (idx, b)) =
        phiPlusLin Vm V0 Vp newId s s' n b +
          realize s' (cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b)) :=
      hpp_eq ▸ sbdry_coneChain halpha_bdry
    have hbh_in : ChainIn (KSet A idx) (homLin Vm V0 Vp newId s s' n b) := by
      rw [finsupp_zmod2_eq_sum b, map_sum]
      refine chainIn_sum _ _ fun τ hτ => ?_
      rw [homLin_single]
      exact chainIn_mono (KSet_anti (hsub τ hτ).2) (ih_sub τ hτ).2.2.2.2.2.2.2.2.1
    have hbh_bdry : sbdry (homLin Vm V0 Vp newId s s' n b) =
        realize s b + realize s' bm + phiPlusLin Vm V0 Vp newId s s' n b := by
      have hsum : sbdry (homLin Vm V0 Vp newId s s' n b) =
          realize s b + realize s' bm + phiPlusLin Vm V0 Vp newId s s' n b +
          homLin Vm V0 Vp newId s s' n (cbdry b) := by
        dsimp only [bm]
        rw [finsupp_zmod2_eq_sum b]
        simp only [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [homLin_single, realize_single, cutMinusLin_single, phiPlusLin_single, cbdry_single]
        exact (ih_sub τ hτ).2.2.2.2.2.2.2.2.2
      rw [hsum, hb0, map_zero, add_zero]
    have hcm_real_bdry : sbdry (realize s' (cutMinusCell Vm V0 Vp newId n (k := r + 3) (idx, b))) =
        realize s' bm + realize s' (cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b)) := by
      rw [hcm_eq, realize_single (k := r + 3),
        sbdry_realizeCell s' (k := r + 2) (idx, bm + cutZeroCell Vm V0 Vp newId n (k := r + 2) (idx, b)) hcm_cell]
      exact map_add (realize s') bm _
    have hbeta_bdry : sbdry (realizeCell s (k := r + 3) (idx, b) +
        realize s' (cutMinusCell Vm V0 Vp newId n (k := r + 3) (idx, b)) +
        phiPlusCell Vm V0 Vp newId s s' n (k := r + 3) (idx, b) +
        homLin Vm V0 Vp newId s s' n b) = 0 := by
      rw [map_add, map_add, map_add,
        sbdry_realizeCell s (k := r + 2) (idx, b) ⟨hidx_sub, hidx_card, hb0, hsub⟩,
        hcm_real_bdry, hpp_bdry, hbh_bdry]
      simp only [cellBdry]
      have hcanc : ∀ x y z w : SimpChain d (r + 2), (x + (y + w) + (z + w) + (x + y + z)) = 0 := by
        intro x y z w
        calc x + (y + w) + (z + w) + (x + y + z)
            = (x + x) + (y + y) + (z + z) + (w + w) := by abel
          _ = 0 := by simp [finsupp_zmod2_add_self]
      exact hcanc _ _ _ _
    have hbeta_in : ChainIn (KSet A idx) (realizeCell s (k := r + 3) (idx, b) +
        realize s' (cutMinusCell Vm V0 Vp newId n (k := r + 3) (idx, b)) +
        phiPlusCell Vm V0 Vp newId s s' n (k := r + 3) (idx, b) +
        homLin Vm V0 Vp newId s s' n b) := by
      refine chainIn_add (chainIn_add (chainIn_add ?_ ?_) ?_) hbh_in
      · exact realizeCell_in_KSet sd.hge (k := r + 3) (idx, b) ⟨hidx_sub, hidx_card, hb0, hsub⟩
      · rw [hcm_eq]
        exact realize_in_KSet sd.hge' (validChain_single (k := r + 3) hcm_cell) (fun τ hτ => by
          have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
          subst heq; exact Finset.Subset.rfl)
      · exact chainIn_mono (KSet_anti (Finset.subset_insert n idx)) hpp_in
    refine ⟨hcm_eq ▸ validChain_single (k := r + 3) hcm_cell, ?_, hc0_val, hc0_idx, ?_, ?_, hpp_in,
      hpp_bdry, chainIn_coneChain (KSet_convex A _) hbeta_in, sbdry_coneChain hbeta_bdry⟩
    · intro τ hτ
      rw [hcm_eq] at hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact Finset.Subset.rfl
    · rw [hcm_eq, cbdry_single (k := r + 2)]; rfl
    · dsimp only; rw [hc0_eq, cbdry_single (k := r + 1)]; rfl

/-! Top-level cycle update for `d = r + 2` -/

theorem cutCycle_step {r n : ℕ} {A : ℕ → Fin (r + 2) → ℝ} {ε : ℝ}
    {s s' : State (r + 2)} {Vm V0 Vp : Finset ℕ} {newId : ℕ → ℕ → ℕ}
    (sd : StepData (r + 2) n A ε s s' Vm V0 Vp newId)
    {Z : Cell (r + 1) →₀ ZMod 2} (hZ : ValidChain (r + 2) n s Z) (hZb : cbdry Z = 0) :
    ∃ (Z' : Cell (r + 1) →₀ ZMod 2) (Hstep : SimpChain (r + 2) (r + 2)),
      ValidChain (r + 2) (n + 1) s' Z' ∧
      cbdry Z' = 0 ∧
      ChainOutside A (n + 1) Hstep ∧
      sbdry Hstep = realize s Z + realize s' Z' := by
  let Zm := cutMinusLin Vm V0 Vp newId n Z
  let Z0 := cutZeroLin Vm V0 Vp newId n Z
  have hZm_val : ValidChain (r + 2) (n + 1) s' Zm := by
    dsimp only [Zm]
    rw [finsupp_zmod2_eq_sum Z, map_sum]
    refine validChain_sum _ _ fun F hF => ?_
    rw [cutMinusLin_single]; exact (cutCell_props sd F (hZ F hF)).1
  have hZ0_val : ValidChain (r + 2) (n + 1) s' Z0 := by
    dsimp only [Z0]
    rw [finsupp_zmod2_eq_sum Z, map_sum]
    refine validChain_sum _ _ fun F hF => ?_
    rw [cutZeroLin_single]; exact (cutCell_props sd F (hZ F hF)).2.2.1
  have hZ0_idx : ChainIdx s' {n} Z0 := by
    dsimp only [Z0]
    rw [finsupp_zmod2_eq_sum Z, map_sum]
    refine chainIdx_sum _ _ fun F hF => ?_
    rw [cutZeroLin_single]
    exact chainIdx_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self n _))
      (cutCell_props sd F (hZ F hF)).2.2.2.1
  have hcZm : cbdry Zm = Z0 := by
    have hsum : cbdry Zm = cutMinusLin Vm V0 Vp newId n (cbdry Z) + Z0 := by
      dsimp only [Zm, Z0]
      rw [finsupp_zmod2_eq_sum Z]
      simp only [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [cutMinusLin_single, cutZeroLin_single, cbdry_single]
      exact (cutCell_props sd F (hZ F hF)).2.2.2.2.1
    rw [hsum, hZb, map_zero, zero_add]
  have hZp_in : ChainIn (KSet A {n}) (phiPlusLin Vm V0 Vp newId s s' n Z) := by
    rw [finsupp_zmod2_eq_sum Z, map_sum]
    refine chainIn_sum _ _ fun F hF => ?_
    rw [phiPlusLin_single]
    exact chainIn_mono (KSet_anti (Finset.singleton_subset_iff.2 (Finset.mem_insert_self n _)))
      (cutCell_props sd F (hZ F hF)).2.2.2.2.2.2.1
  have hZp_bdry : sbdry (phiPlusLin Vm V0 Vp newId s s' n Z) = realize s' Z0 := by
    have hsum : sbdry (phiPlusLin Vm V0 Vp newId s s' n Z) =
        phiPlusLin Vm V0 Vp newId s s' n (cbdry Z) + realize s' Z0 := by
      dsimp only [Z0]
      rw [finsupp_zmod2_eq_sum Z]
      simp only [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [phiPlusLin_single, cbdry_single, cutZeroLin_single]
      exact (cutCell_props sd F (hZ F hF)).2.2.2.2.2.2.2.1
    rw [hsum, hZb, map_zero, zero_add]
  have hHold_out : ChainOutside A (n + 1) (homLin Vm V0 Vp newId s s' n Z) := by
    rw [finsupp_zmod2_eq_sum Z, map_sum]
    refine chainOutside_sum _ _ fun F hF => ?_
    rw [homLin_single]
    have hFin := (cutCell_props sd F (hZ F hF)).2.2.2.2.2.2.2.2.1
    have hFcard : 1 ≤ (cellIdx s F).card := by
      cases r with
      | zero => exact (hZ F hF).2.2
      | succ r' =>
        have h1 := (hZ F hF).2.1
        dsimp only [cellIdx]
        omega
    have hFsub : cellIdx s F ⊆ Finset.range n := by
      cases r with
      | zero => exact Finset.Subset.trans Finset.inter_subset_left (sd.hidx_sub F.1 (hZ F hF).1)
      | succ r' => exact (hZ F hF).1
    exact chainOutside_mono (Nat.le_succ n)
      (chainOutside_of_chainIn_KSet hFsub (Finset.card_pos.1 hFcard) hFin)
  have hHold_bdry : sbdry (homLin Vm V0 Vp newId s s' n Z) =
      realize s Z + realize s' Zm + phiPlusLin Vm V0 Vp newId s s' n Z := by
    cases r with
    | zero =>
      dsimp only [Zm]
      rw [finsupp_zmod2_eq_sum Z]
      simp only [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [homLin_single, realize_single, cutMinusLin_single, phiPlusLin_single]
      simpa using (cutCell_props sd F (hZ F hF)).2.2.2.2.2.2.2.2.2
    | succ r' =>
      have hsum : sbdry (homLin Vm V0 Vp newId s s' n Z) =
          realize s Z + realize s' Zm + phiPlusLin Vm V0 Vp newId s s' n Z +
          homLin Vm V0 Vp newId s s' n (cbdry Z) := by
        dsimp only [Zm]
        rw [finsupp_zmod2_eq_sum Z]
        simp only [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [homLin_single, realize_single, cutMinusLin_single, phiPlusLin_single, cbdry_single]
        exact (cutCell_props sd F (hZ F hF)).2.2.2.2.2.2.2.2.2
      rw [hsum, hZb, map_zero, add_zero]
  obtain ⟨Fnew, hFnew_val, hFnew_idx, hFnew_bdry⟩ :
      ∃ Fnew : Cell (r + 1) →₀ ZMod 2,
        ValidChain (r + 2) (n + 1) s' Fnew ∧
        ChainIdx s' {n} Fnew ∧
        cbdry Fnew = Z0 := by
    cases r with
    | zero =>
      have haug : aug0 Z0 = 0 := by rw [← hcZm]; exact aug0_cbdry Zm
      refine ⟨cone0 Z0, ?_, ?_, cbdry_cone0 haug⟩
      · intro e he
        obtain ⟨he1, he2⟩ := cone0_mem he
        have hsub : {n} ⊆ s'.idx e.1 ∩ s'.idx e.2 :=
          Finset.subset_inter (hZ0_idx e.1 he1) (hZ0_idx e.2 he2)
        exact ⟨hZ0_val e.1 he1, hZ0_val e.2 he2, le_trans (by simp) (Finset.card_le_card hsub)⟩
      · intro e he
        obtain ⟨he1, he2⟩ := cone0_mem he
        exact Finset.subset_inter (hZ0_idx e.1 he1) (hZ0_idx e.2 he2)
    | succ r' =>
      have hZ0b : cbdry Z0 = 0 := by
        have hsum : cbdry Z0 = cutZeroLin Vm V0 Vp newId n (cbdry Z) := by
          dsimp only [Z0]
          rw [finsupp_zmod2_eq_sum Z]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun F hF => ?_
          rw [cutZeroLin_single, cbdry_single]
          exact (cutCell_props sd F (hZ F hF)).2.2.2.2.2.1
        rw [hsum, hZb, map_zero]
      have hcell : ValidCell (r' + 3) (n + 1) s' (k := r' + 2) ({n}, Z0) :=
        ⟨Finset.singleton_subset_iff.2 (Finset.mem_range.2 (Nat.lt_succ_self n)),
         by simp, hZ0b, fun τ hτ => ⟨hZ0_val τ hτ, hZ0_idx τ hτ⟩⟩
      refine ⟨Finsupp.single ({n}, Z0) 1, validChain_single (k := r' + 2) hcell, ?_,
        by rw [cbdry_single (k := r' + 1)]; rfl⟩
      intro τ hτ
      have heq := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
      subst heq; exact Finset.Subset.rfl
  let Z' : Cell (r + 1) →₀ ZMod 2 := Zm + Fnew
  have hZ'_val : ValidChain (r + 2) (n + 1) s' Z' := validChain_add hZm_val hFnew_val
  have hZ'_bdry : cbdry Z' = 0 := by
    rw [map_add, hcZm, hFnew_bdry, finsupp_zmod2_add_self]
  let Hnew : SimpChain (r + 2) (r + 2) :=
    coneChain (phiPlusLin Vm V0 Vp newId s s' n Z + realize s' Fnew)
  have hHnew_bdry : sbdry Hnew = phiPlusLin Vm V0 Vp newId s s' n Z + realize s' Fnew := by
    refine sbdry_coneChain ?_
    rw [map_add, hZp_bdry, sbdry_realize s' hFnew_val, hFnew_bdry, finsupp_zmod2_add_self]
  have hHnew_out : ChainOutside A (n + 1) Hnew := by
    refine chainOutside_of_chainIn_KSet
      (Finset.singleton_subset_iff.2 (Finset.mem_range.2 (Nat.lt_succ_self n)))
      (Finset.singleton_nonempty n) ?_
    refine chainIn_coneChain (KSet_convex A _) ?_
    exact chainIn_add hZp_in (realize_in_KSet sd.hge' hFnew_val hFnew_idx)
  refine ⟨Z', homLin Vm V0 Vp newId s s' n Z + Hnew, hZ'_val, hZ'_bdry,
    chainOutside_add hHold_out hHnew_out, ?_⟩
  rw [map_add, hHold_bdry, hHnew_bdry]
  have h1 : realize s' Z' = realize s' Zm + realize s' Fnew := map_add _ _ _
  rw [h1]
  calc realize s Z + realize s' Zm + phiPlusLin Vm V0 Vp newId s s' n Z +
        (phiPlusLin Vm V0 Vp newId s s' n Z + realize s' Fnew)
      = realize s Z + (realize s' Zm + realize s' Fnew) +
        (phiPlusLin Vm V0 Vp newId s s' n Z + phiPlusLin Vm V0 Vp newId s s' n Z) := by abel
    _ = realize s Z + (realize s' Zm + realize s' Fnew) := by
        rw [finsupp_zmod2_add_self, add_zero]

end CutStep

/-! Initial Simplex Cycle and Homology for `d = r + 2 ≥ 2` -/

section InitSimplex

variable {m : ℕ}

noncomputable def simplexCell (m : ℕ) : ∀ (k : ℕ), Finset (Fin (m + 2)) → Cell k
  | 0, S => if h : S.Nonempty then (S.min' h : ℕ) else 0
  | 1, S => if h : S.Nonempty then ((S.min' h : ℕ), (S.max' h : ℕ)) else (0, 0)
  | k + 2, S =>
      ((Finset.range (m + 2)) \ S.image Fin.val,
       ∑ j ∈ S, Finsupp.single (simplexCell m (k + 1) (S.erase j)) (1 : ZMod 2))

private theorem cbdry_simplexCell_one (S : Finset (Fin (m + 2))) (hS : S.card = 2) :
    cellBdry (simplexCell m 1 S) = ∑ j ∈ S, Finsupp.single (j : ℕ) (1 : ZMod 2) := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  simp only [simplexCell, hne, ↓reduceDIte, cellBdry]
  have hlt : S.min' hne < S.max' hne := by
    by_contra hge
    have heq : S.min' hne = S.max' hne := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem S hne)) (not_lt.1 hge)
    have hsub : S ⊆ {S.min' hne} := fun x hx => Finset.mem_singleton.2 (le_antisymm
      (heq ▸ Finset.le_max' S x hx) (Finset.min'_le S x hx))
    have := Finset.card_le_card hsub
    simp at this; omega
  have hSeq : S = {S.min' hne, S.max' hne} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.min'_mem S hne
      · exact Finset.max'_mem S hne
    · rw [Finset.card_pair hlt.ne, hS]
  conv_rhs => rw [hSeq, Finset.sum_pair hlt.ne]

private theorem sum_erase_involution {α β : Type*} [DecidableEq α] [AddCommGroup β]
    (h2 : ∀ b : β, b + b = 0) (S : Finset α) (f : Finset α → β) :
    ∑ j ∈ S, ∑ l ∈ S.erase j, f ((S.erase j).erase l) = 0 := by
  have hsum : ∑ j ∈ S, ∑ l ∈ S.erase j, f ((S.erase j).erase l) =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), f ((S.erase p.1).erase p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext l
    simp only [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]
  rw [hsum]
  refine sum_zmod2_involution h2 _ _ (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro ⟨a, b⟩ _; rfl
  · intro ⟨a, b⟩ hp heq
    simp only [Finset.mem_filter] at hp
    exact hp.2 (congr_arg Prod.fst heq).symm
  · intro ⟨a, b⟩ _
    congr 1
    exact Finset.erase_right_comm

private theorem cbdry_simplexCell_sum :
    ∀ (k : ℕ) (S : Finset (Fin (m + 2))), S.card = k + 3 →
      cbdry (∑ j ∈ S, Finsupp.single (simplexCell m (k + 1) (S.erase j)) (1 : ZMod 2)) = 0
  | 0, S, hS => by
    rw [map_sum]
    have h1 : ∀ j ∈ S, cbdry (Finsupp.single (simplexCell m 1 (S.erase j)) (1 : ZMod 2)) =
        ∑ l ∈ S.erase j, Finsupp.single (l : ℕ) (1 : ZMod 2) := fun j hj => by
      rw [cbdry_single]
      exact cbdry_simplexCell_one (S.erase j) (by rw [Finset.card_erase_of_mem hj, hS])
    rw [Finset.sum_congr rfl h1]
    have hsum : ∑ j ∈ S, ∑ l ∈ S.erase j, Finsupp.single (l : ℕ) (1 : ZMod 2) =
        ∑ l ∈ S, (S.erase l).card • Finsupp.single (l : ℕ) (1 : ZMod 2) := by
      have hswap : ∀ j ∈ S, ∑ l ∈ S.erase j, Finsupp.single (l : ℕ) (1 : ZMod 2) =
          ∑ l ∈ S, if l ≠ j then Finsupp.single (l : ℕ) (1 : ZMod 2) else 0 := fun j _ => by
        rw [← Finset.sum_filter]
        congr 1; ext l; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const]
      congr 2; ext j; simp only [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]
    rw [hsum]
    refine Finset.sum_eq_zero fun l hl => ?_
    have h2 : (S.erase l).card = 2 := by rw [Finset.card_erase_of_mem hl, hS]
    rw [h2, two_nsmul, finsupp_zmod2_add_self]
  | k + 1, S, hS => by
    rw [map_sum]
    have h1 : ∀ j ∈ S,
        cbdry (Finsupp.single (simplexCell m (k + 2) (S.erase j)) (1 : ZMod 2)) =
        ∑ l ∈ S.erase j, Finsupp.single (simplexCell m (k + 1) ((S.erase j).erase l)) (1 : ZMod 2) :=
      fun j _ => by rw [cbdry_single]; rfl
    rw [Finset.sum_congr rfl h1]
    exact sum_erase_involution finsupp_zmod2_add_self S
      (fun T => Finsupp.single (simplexCell m (k + 1) T) (1 : ZMod 2))

private theorem simplexCell_valid {s : State (m + 1)}
    (hV : s.V = Finset.range (m + 2))
    (hidx : ∀ j : Fin (m + 2), s.idx j = (Finset.range (m + 2)).erase j) :
    ∀ (k : ℕ) (S : Finset (Fin (m + 2))), S.card = k + 2 →
      ValidCell (m + 1) (m + 2) s (simplexCell m (k + 1) S) ∧
      (Finset.range (m + 2)) \ S.image Fin.val ⊆ cellIdx s (simplexCell m (k + 1) S)
  | 0, S, hS => by
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    simp only [simplexCell, hne, ↓reduceDIte, ValidCell, cellIdx]
    have h1 : (S.min' hne : ℕ) ∈ s.V := by rw [hV, Finset.mem_range]; exact (S.min' hne).2
    have h2 : (S.max' hne : ℕ) ∈ s.V := by rw [hV, Finset.mem_range]; exact (S.max' hne).2
    have hsub : (Finset.range (m + 2)) \ S.image Fin.val ⊆
        s.idx (S.min' hne : ℕ) ∩ s.idx (S.max' hne : ℕ) := by
      rw [hidx (S.min' hne), hidx (S.max' hne)]
      intro x hx
      obtain ⟨hxr, hxnot⟩ := Finset.mem_sdiff.1 hx
      refine Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨?_, hxr⟩, Finset.mem_erase.2 ⟨?_, hxr⟩⟩
      · intro heq; exact hxnot (Finset.mem_image.2 ⟨S.min' hne, Finset.min'_mem S hne, heq.symm⟩)
      · intro heq; exact hxnot (Finset.mem_image.2 ⟨S.max' hne, Finset.max'_mem S hne, heq.symm⟩)
    have hcard : m ≤ ((Finset.range (m + 2)) \ S.image Fin.val).card := by
      have him_sub : S.image Fin.val ⊆ Finset.range (m + 2) := fun x hx => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 j.2
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 him_sub, Finset.card_range,
        Finset.card_image_of_injective S Fin.val_injective, hS]
      omega
    exact ⟨⟨h1, h2, by simpa using le_trans hcard (Finset.card_le_card hsub)⟩, hsub⟩
  | k + 1, S, hS => by
    classical
    simp only [simplexCell, ValidCell, cellIdx]
    have him_sub : S.image Fin.val ⊆ Finset.range (m + 2) := fun x hx => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 j.2
    have hcard : (m + 1) - (k + 2) ≤ ((Finset.range (m + 2)) \ S.image Fin.val).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 him_sub, Finset.card_range,
        Finset.card_image_of_injective S Fin.val_injective, hS]
      omega
    refine ⟨⟨Finset.sdiff_subset, hcard, cbdry_simplexCell_sum k S hS, ?_⟩, Finset.Subset.rfl⟩
    intro τ hτ
    obtain ⟨j, hj, hτj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    have heq : τ = simplexCell m (k + 1) (S.erase j) :=
      Finset.mem_singleton.1 (Finsupp.support_single_subset hτj)
    subst heq
    have hScard : (S.erase j).card = k + 2 := by rw [Finset.card_erase_of_mem hj, hS]; omega
    have ih := simplexCell_valid hV hidx k (S.erase j) hScard
    refine ⟨ih.1, Finset.Subset.trans ?_ ih.2⟩
    exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.image_subset_image (Finset.erase_subset j S))

noncomputable def stdSimplex (u : Fin (m + 2) → Fin (m + 1) → ℝ) {k : ℕ}
    (S : Finset (Fin (m + 2))) (hS : S.card = k + 1) : SimpChain (m + 1) k :=
  Finsupp.single (u ∘ S.orderEmbOfFin hS) (1 : ZMod 2)

private theorem sbdry_stdSimplex (u : Fin (m + 2) → Fin (m + 1) → ℝ) {k : ℕ}
    (S : Finset (Fin (m + 2))) (hS : S.card = k + 2) :
    sbdry (stdSimplex u S hS) =
      ∑ j : S, stdSimplex u (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega) := by
  rw [stdSimplex, sbdry_single, sbdrySimp]
  let e : Fin (k + 2) ≃ S :=
    Equiv.ofBijective (fun r => ⟨S.orderEmbOfFin hS r, Finset.orderEmbOfFin_mem S hS r⟩)
      ⟨fun a b hab => (S.orderEmbOfFin hS).injective (congr_arg Subtype.val hab),
       fun ⟨x, hx⟩ => by
         have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := by
           rw [Finset.range_orderEmbOfFin]; exact hx
         obtain ⟨r, hr⟩ := hx'
         exact ⟨r, Subtype.ext hr⟩⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [e, Equiv.ofBijective_apply, stdSimplex]
  congr 1
  have hcard : (S.erase (S.orderEmbOfFin hS r)).card = k + 1 := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS r), hS]; omega
  have hemb : ⇑((Fin.succAboveOrderEmb r).trans (S.orderEmbOfFin hS)) =
      ⇑((S.erase (S.orderEmbOfFin hS r)).orderEmbOfFin hcard) := by
    refine Finset.orderEmbOfFin_unique hcard ?_ (OrderEmbedding.strictMono _)
    intro x
    simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem S hS _⟩
    intro heq
    exact (r.succAbove_ne x) ((S.orderEmbOfFin hS).injective heq)
  exact congr_arg (fun f => u ∘ f) hemb

private theorem stdSimplex_univ_eq (u : Fin (m + 2) → Fin (m + 1) → ℝ) :
    sbdrySimp u =
      ∑ j : Fin (m + 2), stdSimplex u (Finset.univ.erase j)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega) := by
  have huniv : (Finset.univ : Finset (Fin (m + 2))).card = m + 2 := Finset.card_fin _
  have hemb : (id : Fin (m + 2) → Fin (m + 2)) =
      ⇑((Finset.univ : Finset (Fin (m + 2))).orderEmbOfFin huniv) :=
    Finset.orderEmbOfFin_unique huniv (fun _ => Finset.mem_univ _) strictMono_id
  have h1 : sbdrySimp u = sbdry (stdSimplex u Finset.univ huniv) := by
    rw [stdSimplex, sbdry_single, ← hemb]; rfl
  rw [h1, sbdry_stdSimplex u Finset.univ huniv]
  symm
  exact Finset.sum_subtype (Finset.univ : Finset (Fin (m + 2))) (fun _ => by simp)
    (fun j => stdSimplex u (Finset.univ.erase j)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega))

private theorem stdSimplex_in_KSet {A : ℕ → Fin (m + 1) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {u : Fin (m + 2) → Fin (m + 1) → ℝ}
    (hface : ∀ (j : Fin (m + 2)) (i : ℕ), i < m + 2 → i ≠ j → A i ⬝ᵥ u j = 1 + ε / 2)
    {k : ℕ} (S : Finset (Fin (m + 2))) (hS : S.card = k + 1) :
    ChainIn (KSet A ((Finset.range (m + 2)) \ S.image Fin.val)) (stdSimplex u S hS) := by
  refine chainIn_single (KSet_convex A _) fun r i hi => ?_
  obtain ⟨hir, hinot⟩ := Finset.mem_sdiff.1 hi
  have hjmem : S.orderEmbOfFin hS r ∈ S := Finset.orderEmbOfFin_mem S hS r
  have hne : i ≠ (S.orderEmbOfFin hS r : ℕ) := fun heq =>
    hinot (Finset.mem_image.2 ⟨S.orderEmbOfFin hS r, hjmem, heq.symm⟩)
  have heq := hface (S.orderEmbOfFin hS r) i (Finset.mem_range.1 hir) hne
  simp only [Function.comp_apply]
  linarith

noncomputable def diffHom (u : Fin (m + 2) → Fin (m + 1) → ℝ) (s : State (m + 1)) :
    ∀ (k : ℕ) (S : Finset (Fin (m + 2))), S.card = k + 2 → SimpChain (m + 1) (k + 2)
  | 0, _, _ => 0
  | k + 1, S, hS =>
      coneChain (realizeCell s (simplexCell m (k + 2) S) + stdSimplex u S hS +
        ∑ j : S, diffHom u s k (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega))

private theorem diffHom_props {A : ℕ → Fin (m + 1) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {s : State (m + 1)} {u : Fin (m + 2) → Fin (m + 1) → ℝ}
    (hface : ∀ (j : Fin (m + 2)) (i : ℕ), i < m + 2 → i ≠ j → A i ⬝ᵥ u j = 1 + ε / 2)
    (hV : s.V = Finset.range (m + 2))
    (hci : ∀ j : Fin (m + 2), s.coord j = u j ∧ s.idx j = (Finset.range (m + 2)).erase j)
    (hge : ∀ v ∈ s.V, ∀ j ∈ s.idx v, 1 ≤ A j ⬝ᵥ s.coord v) :
    ∀ (k : ℕ) (S : Finset (Fin (m + 2))) (hS : S.card = k + 2),
      ChainIn (KSet A ((Finset.range (m + 2)) \ S.image Fin.val)) (diffHom u s k S hS) ∧
      sbdry (diffHom u s k S hS) =
        realizeCell s (simplexCell m (k + 1) S) + stdSimplex u S hS +
        (match k, hS with
         | 0, _ => 0
         | r + 1, hS =>
           ∑ j : S, diffHom u s r (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega))
  | 0, S, hS => by
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨chainIn_zero _, ?_⟩
    simp only [diffHom, map_zero, add_zero]
    have h0 : S.orderEmbOfFin hS 0 = S.min' hne := by
      refine le_antisymm ?_ (Finset.min'_le _ _ (Finset.orderEmbOfFin_mem S hS 0))
      have hmem : S.min' hne ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.min'_mem S hne
      obtain ⟨r, hr⟩ := hmem
      rw [← hr]
      exact (S.orderEmbOfFin hS).monotone (Fin.zero_le r)
    have h1 : S.orderEmbOfFin hS 1 = S.max' hne := by
      refine le_antisymm (Finset.le_max' _ _ (Finset.orderEmbOfFin_mem S hS 1)) ?_
      have hmem : S.max' hne ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.max'_mem S hne
      obtain ⟨r, hr⟩ := hmem
      rw [← hr]
      exact (S.orderEmbOfFin hS).monotone (by fin_cases r <;> decide)
    have hfun : ![s.coord (S.min' hne : ℕ), s.coord (S.max' hne : ℕ)] = u ∘ S.orderEmbOfFin hS := by
      ext r
      fin_cases r
      · simp [h0, (hci (S.min' hne)).1]
      · simp [h1, (hci (S.max' hne)).1]
    simp only [simplexCell, hne, ↓reduceDIte, realizeCell, stdSimplex, hfun, finsupp_zmod2_add_self]
  | k + 1, S, hS => by
    have hidx : ∀ j : Fin (m + 2), s.idx j = (Finset.range (m + 2)).erase j := fun j => (hci j).2
    have hval := simplexCell_valid hV hidx (k + 1) S hS
    have hih : ∀ j : S, _ := fun j =>
      diffHom_props hε hface hV hci hge k (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega)
    have hsub_K : ∀ j : S,
        KSet A ((Finset.range (m + 2)) \ (S.erase j.1).image Fin.val) ⊆
        KSet A ((Finset.range (m + 2)) \ S.image Fin.val) := fun j =>
      KSet_anti (Finset.sdiff_subset_sdiff Finset.Subset.rfl
        (Finset.image_subset_image (Finset.erase_subset j.1 S)))
    have hbeta_in : ChainIn (KSet A ((Finset.range (m + 2)) \ S.image Fin.val))
        (realizeCell s (simplexCell m (k + 2) S) + stdSimplex u S hS +
          ∑ j : S, diffHom u s k (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega)) := by
      refine chainIn_add (chainIn_add ?_ (stdSimplex_in_KSet hε hface S hS)) ?_
      · exact chainIn_mono (KSet_anti hval.2) (realizeCell_in_KSet hge _ hval.1)
      · refine chainIn_sum _ _ fun j _ => chainIn_mono (hsub_K j) (hih j).1
    have hbeta_bdry : sbdry (realizeCell s (simplexCell m (k + 2) S) + stdSimplex u S hS +
          ∑ j : S, diffHom u s k (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega)) = 0 := by
      rw [map_add, map_add, sbdry_realizeCell s _ hval.1, sbdry_stdSimplex u S hS, map_sum]
      have hreal : realize s (cellBdry (simplexCell m (k + 2) S)) =
          ∑ j : S, realizeCell s (simplexCell m (k + 1) (S.erase j.1)) := by
        simp only [simplexCell, cellBdry, map_sum, realize_single]
        exact Finset.sum_subtype S (fun _ => Iff.rfl) (fun j => realizeCell s (simplexCell m (k + 1) (S.erase j)))
      rw [hreal]
      have hDsum : ∑ j : S, sbdry (diffHom u s k (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega)) =
          ∑ j : S, (realizeCell s (simplexCell m (k + 1) (S.erase j.1)) +
            stdSimplex u (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega)) := by
        cases k with
        | zero =>
          refine Finset.sum_congr rfl fun j _ => ?_
          simpa using (hih j).2
        | succ r =>
          have h1 : ∀ j : S,
              sbdry (diffHom u s (r + 1) (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega)) =
              (realizeCell s (simplexCell m (r + 2) (S.erase j.1)) +
                stdSimplex u (S.erase j.1) (by rw [Finset.card_erase_of_mem j.2, hS]; omega)) +
              ∑ l ∈ S.erase j.1, (if hl : ((S.erase j.1).erase l).card = r + 2 then
                diffHom u s r ((S.erase j.1).erase l) hl else 0) := fun j => by
            rw [(hih j).2]
            congr 1
            rw [Finset.sum_subtype (S.erase j.1) (fun _ => Iff.rfl)]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hl : ((S.erase j.1).erase l.1).card = r + 2 := by
              rw [Finset.card_erase_of_mem l.2, Finset.card_erase_of_mem j.2, hS]; omega
            simp [hl]
          rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
          have hzero : ∑ j : S, ∑ l ∈ S.erase j.1,
              (if hl : ((S.erase j.1).erase l).card = r + 2 then
                diffHom u s r ((S.erase j.1).erase l) hl else 0) = 0 := by
            rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun j => ∑ l ∈ S.erase j,
              (if hl : ((S.erase j).erase l).card = r + 2 then
                diffHom u s r ((S.erase j).erase l) hl else 0))]
            exact sum_erase_involution finsupp_zmod2_add_self S
              (fun T => if hl : T.card = r + 2 then diffHom u s r T hl else 0)
          rw [hzero, add_zero]
      rw [hDsum, Finset.sum_add_distrib]
      exact finsupp_zmod2_add_self _
    exact ⟨chainIn_coneChain (KSet_convex A _) hbeta_in, sbdry_coneChain hbeta_bdry⟩

theorem init_cycle {r : ℕ} {A : ℕ → Fin (r + 2) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {s : State (r + 2)} (hI : Init A ε s) :
    ∃ (u : Fin (r + 3) → Fin (r + 2) → ℝ) (Z : Cell (r + 1) →₀ ZMod 2)
      (H : SimpChain (r + 2) (r + 2)),
      AffineIndependent ℝ u ∧
      Poly A (r + 3) (1 + ε / 2) = convexHull ℝ (Set.range u) ∧
      (∀ (j : Fin (r + 3)) (i : ℕ), i < r + 3 → i ≠ j → A i ⬝ᵥ u j = 1 + ε / 2) ∧
      (∀ v ∈ s.V, s.coord v ∈ Poly A (r + 3) (1 + ε)) ∧
      (∀ v ∈ s.V, s.idx v ⊆ Finset.range (r + 3)) ∧
      (∀ v ∈ s.V, ∀ j ∈ s.idx v, 1 ≤ A j ⬝ᵥ s.coord v) ∧
      ValidChain (r + 2) (r + 3) s Z ∧
      cbdry Z = 0 ∧
      ChainOutside A (r + 3) H ∧
      sbdry H = sbdrySimp u + realize s Z := by
  obtain ⟨u, haff, hS, hface, hV, hci⟩ := hI
  have hidx : ∀ j : Fin (r + 3), s.idx j = (Finset.range (r + 3)).erase j := fun j => (hci j).2
  have hup : ∀ v ∈ s.V, s.coord v ∈ Poly A (r + 3) (1 + ε) := by
    intro v hv
    rw [hV, Finset.mem_range] at hv
    have hv' : s.coord v ∈ Poly A (r + 3) (1 + ε / 2) := by
      rw [hS, (hci ⟨v, hv⟩).1]
      exact subset_convexHull ℝ _ ⟨⟨v, hv⟩, rfl⟩
    intro i hi; have := hv' i hi; linarith
  have hidx_sub : ∀ v ∈ s.V, s.idx v ⊆ Finset.range (r + 3) := by
    intro v hv
    rw [hV, Finset.mem_range] at hv
    rw [hidx ⟨v, hv⟩]; exact Finset.erase_subset _ _
  have hge : ∀ v ∈ s.V, ∀ j ∈ s.idx v, 1 ≤ A j ⬝ᵥ s.coord v := by
    intro v hv j hj
    rw [hV, Finset.mem_range] at hv
    rw [(hci ⟨v, hv⟩).1]
    rw [hidx ⟨v, hv⟩, Finset.mem_erase] at hj
    have := hface ⟨v, hv⟩ j (Finset.mem_range.1 hj.2) hj.1
    linarith
  let Z : Cell (r + 1) →₀ ZMod 2 :=
    ∑ j : Fin (r + 3), Finsupp.single (simplexCell (r + 1) (r + 1) (Finset.univ.erase j)) (1 : ZMod 2)
  have hZ_val : ValidChain (r + 2) (r + 3) s Z := by
    refine validChain_sum _ _ fun j _ => validChain_single ?_
    have hcard : (Finset.univ.erase j : Finset (Fin (r + 3))).card = r + 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    exact (simplexCell_valid hV hidx r (Finset.univ.erase j) hcard).1
  have hZb : cbdry Z = 0 :=
    cbdry_simplexCell_sum r Finset.univ (Finset.card_fin _)
  let H : SimpChain (r + 2) (r + 2) :=
    ∑ j : Fin (r + 3), diffHom u s r (Finset.univ.erase j)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
  have hH_out : ChainOutside A (r + 3) H := by
    refine chainOutside_sum _ _ fun j _ => ?_
    have hcard : (Finset.univ.erase j : Finset (Fin (r + 3))).card = r + 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    have hIn := (diffHom_props hε hface hV hci hge r (Finset.univ.erase j) hcard).1
    have hjmem : (j : ℕ) ∈ (Finset.range (r + 3)) \ (Finset.univ.erase j).image Fin.val := by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_range.2 j.2, ?_⟩
      intro hmem
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hmem
      exact (Finset.mem_erase.1 hk).1 (Fin.ext hkj)
    exact chainOutside_of_chainIn_KSet Finset.sdiff_subset ⟨(j : ℕ), hjmem⟩ hIn
  have hH_bdry : sbdry H = sbdrySimp u + realize s Z := by
    dsimp only [H, Z]
    rw [map_sum, stdSimplex_univ_eq u, map_sum]
    simp_rw [realize_single]
    have hterm : ∑ j : Fin (r + 3), sbdry (diffHom u s r (Finset.univ.erase j)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)) =
        ∑ j : Fin (r + 3), (realizeCell s (simplexCell (r + 1) (r + 1) (Finset.univ.erase j)) +
          stdSimplex u (Finset.univ.erase j)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)) := by
      cases r with
      | zero =>
        refine Finset.sum_congr rfl fun j _ => ?_
        simpa using (diffHom_props hε hface hV hci hge 0 (Finset.univ.erase j)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])).2
      | succ r' =>
        have h1 : ∀ j : Fin (r' + 4),
            sbdry (diffHom u s (r' + 1) (Finset.univ.erase j)
              (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)) =
            (realizeCell s (simplexCell (r' + 2) (r' + 2) (Finset.univ.erase j)) +
              stdSimplex u (Finset.univ.erase j)
                (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)) +
            ∑ l ∈ Finset.univ.erase j,
              (if hl : ((Finset.univ.erase j).erase l).card = r' + 2 then
                diffHom u s r' ((Finset.univ.erase j).erase l) hl else 0) := fun j => by
          rw [(diffHom_props hε hface hV hci hge (r' + 1) (Finset.univ.erase j)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)).2]
          congr 1
          rw [Finset.sum_subtype (Finset.univ.erase j) (fun _ => Iff.rfl)]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hl : ((Finset.univ.erase j).erase l.1).card = r' + 2 := by
            rw [Finset.card_erase_of_mem l.2, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin]; omega
          simp [hl]
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
        have hzero : ∑ j : Fin (r' + 4), ∑ l ∈ Finset.univ.erase j,
            (if hl : ((Finset.univ.erase j).erase l).card = r' + 2 then
              diffHom u s r' ((Finset.univ.erase j).erase l) hl else 0) = 0 :=
          sum_erase_involution finsupp_zmod2_add_self Finset.univ
            (fun T => if hl : T.card = r' + 2 then diffHom u s r' T hl else 0)
        rw [hzero, add_zero]
    rw [hterm, Finset.sum_add_distrib]
    exact add_comm _ _
  exact ⟨u, Z, H, haff, hS, hface, hup, hidx_sub, hge, hZ_val, hZb, hH_out, hH_bdry⟩

end InitSimplex

end Cells

/-! Full Proof for `d = r + 2 ≥ 2` -/

section DimGeTwo

private theorem strict_interior_barycentric {m : ℕ} {A : ℕ → Fin (m + 1) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {u : Fin (m + 2) → Fin (m + 1) → ℝ}
    (hS : Poly A (m + 2) (1 + ε / 2) = convexHull ℝ (Set.range u))
    (hface : ∀ (j : Fin (m + 2)) (i : ℕ), i < m + 2 → i ≠ j → A i ⬝ᵥ u j = 1 + ε / 2)
    {y : Fin (m + 1) → ℝ} (hy : ∀ i < m + 2, A i ⬝ᵥ y < 1) :
    ∃ a : Fin (m + 2) → ℝ, (∀ j, 0 < a j) ∧ ∑ j, a j = 1 ∧ ∑ j, a j • u j = y := by
  have hyS : y ∈ convexHull ℝ (Set.range u) := by
    rw [← hS]; intro i hi; have := hy i hi; linarith
  rw [convexHull_range_eq_exists_affineCombination] at hyS
  obtain ⟨s, w, hw0, hw1, hwy⟩ := hyS
  let a : Fin (m + 2) → ℝ := fun j => if j ∈ s then w j else 0
  have ha0 : ∀ j, 0 ≤ a j := fun j => by
    dsimp [a]; split_ifs with hj
    · exact hw0 j hj
    · exact le_rfl
  have hasum : ∑ j, a j = 1 := by
    dsimp [a]; rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
    rw [hfilt]; exact hw1
  have hay : ∑ j, a j • u j = y := by
    rw [← hwy, Finset.affineCombination_eq_linear_combination s u w hw1]
    dsimp [a]
    simp_rw [ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
    rw [hfilt]
  refine ⟨a, ?_, hasum, hay⟩
  intro k
  refine lt_of_le_of_ne (ha0 k) fun h0 => ?_
  have hdot : A k ⬝ᵥ y = ∑ j, a j * (A k ⬝ᵥ u j) := by
    rw [← hay, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
  have heq : ∑ j, a j * (A k ⬝ᵥ u j) = 1 + ε / 2 := by
    have h1 : ∀ j : Fin (m + 2), a j * (A k ⬝ᵥ u j) = a j * (1 + ε / 2) := fun j => by
      by_cases hjk : j = k
      · rw [hjk, ← h0, zero_mul, zero_mul]
      · rw [hface j k k.2 (fun heq => hjk (Fin.ext heq.symm))]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.sum_mul, hasum, one_mul]
  have hlt := hy k k.2
  linarith

theorem run_invariant {r : ℕ} {A : ℕ → Fin (r + 2) → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ {n : ℕ} {s : State (r + 2)}, Run A ε n s →
      ∃ (u : Fin (r + 3) → Fin (r + 2) → ℝ) (Z : Cell (r + 1) →₀ ZMod 2)
        (H : SimpChain (r + 2) (r + 2)),
        AffineIndependent ℝ u ∧
        Poly A (r + 3) (1 + ε / 2) = convexHull ℝ (Set.range u) ∧
        (∀ (j : Fin (r + 3)) (i : ℕ), i < r + 3 → i ≠ j → A i ⬝ᵥ u j = 1 + ε / 2) ∧
        (∀ v ∈ s.V, s.coord v ∈ Poly A n (1 + ε)) ∧
        (∀ v ∈ s.V, s.idx v ⊆ Finset.range n) ∧
        (∀ v ∈ s.V, ∀ j ∈ s.idx v, 1 ≤ A j ⬝ᵥ s.coord v) ∧
        ValidChain (r + 2) n s Z ∧
        cbdry Z = 0 ∧
        ChainOutside A n H ∧
        sbdry H = sbdrySimp u + realize s Z := by
  intro n s hr
  induction hr with
  | init s hI => exact init_cycle hε hI
  | step n s s' _ hs ih =>
    obtain ⟨u, Z, H, haff, hS, hface, hup, hidx_sub, hge, hZ_val, hZb, hH_out, hH_bdry⟩ := ih
    obtain ⟨Vm, V0, Vp, newId, hun, hd1, hd2, hd3, _, hm_lt, hp_gt, h0_bd, hcm, hc0, hcn, hV'⟩ := hs
    have hmV : ∀ v ∈ Vm, v ∈ s.V := fun v hv => by rw [← hun]; simp [hv]
    have h0V : ∀ v ∈ V0, v ∈ s.V := fun v hv => by rw [← hun]; simp [hv]
    have hpV : ∀ v ∈ Vp, v ∈ s.V := fun v hv => by rw [← hun]; simp [hv]
    have hup' : ∀ v ∈ s'.V, s'.coord v ∈ Poly A (n + 1) (1 + ε) := by
      intro v hv
      have hext : ∀ y : Fin (r + 2) → ℝ, y ∈ Poly A n (1 + ε) → A n ⬝ᵥ y ≤ 1 + ε →
          y ∈ Poly A (n + 1) (1 + ε) := fun y hy hy' i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact hy i h
        · exact hy'
      rcases (hV' v).1 hv with hv' | hv' | ⟨a, ha, b, hb, hcard, rfl⟩
      · rw [(hcm v hv').1]
        exact hext _ (hup v (hmV v hv')) (by have := hm_lt v hv'; linarith)
      · rw [(hc0 v hv').1]
        exact hext _ (hup v (h0V v hv')) (h0_bd v hv').2
      · obtain ⟨hseg, -, hle, -⟩ := hcn a ha b hb hcard
        exact hext _ ((poly_convex A n (1 + ε)).segment_subset
          (hup a (hmV a ha)) (hup b (hpV b hb)) hseg) hle
    have hidx_sub' : ∀ v ∈ s'.V, s'.idx v ⊆ Finset.range (n + 1) := by
      intro v hv
      rcases (hV' v).1 hv with hv' | hv' | ⟨a, ha, b, hb, hcard, rfl⟩
      · rw [(hcm v hv').2]
        exact Finset.Subset.trans (hidx_sub v (hmV v hv')) (Finset.range_mono (Nat.le_succ n))
      · rw [(hc0 v hv').2]
        exact Finset.insert_subset (Finset.mem_range.2 (Nat.lt_succ_self n))
          (Finset.Subset.trans (hidx_sub v (h0V v hv')) (Finset.range_mono (Nat.le_succ n)))
      · rw [(hcn a ha b hb hcard).2.2.2]
        exact Finset.insert_subset (Finset.mem_range.2 (Nat.lt_succ_self n))
          (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left
            (hidx_sub a (hmV a ha))) (Finset.range_mono (Nat.le_succ n)))
    have hge' : ∀ v ∈ s'.V, ∀ j ∈ s'.idx v, 1 ≤ A j ⬝ᵥ s'.coord v := by
      intro v hv j hj
      rcases (hV' v).1 hv with hv' | hv' | ⟨a, ha, b, hb, hcard, rfl⟩
      · rw [(hcm v hv').1]; rw [(hcm v hv').2] at hj
        exact hge v (hmV v hv') j hj
      · rw [(hc0 v hv').1]; rw [(hc0 v hv').2, Finset.mem_insert] at hj
        rcases hj with rfl | hj'
        · exact (h0_bd v hv').1
        · exact hge v (h0V v hv') j hj'
      · obtain ⟨hseg, hge_n, -, hidx_n⟩ := hcn a ha b hb hcard
        rw [hidx_n, Finset.mem_insert] at hj
        rcases hj with rfl | hj'
        · exact hge_n
        · obtain ⟨hja, hjb⟩ := Finset.mem_inter.1 hj'
          exact (halfspace_ge_convex (A j) 1).segment_subset
            (hge a (hmV a ha) j hja) (hge b (hpV b hb) j hjb) hseg
    have sd : StepData (r + 2) n A ε s s' Vm V0 Vp newId :=
      ⟨hε, hidx_sub, hge, hge', hun, hd1, hd2, hd3, hm_lt, hp_gt, h0_bd, hcm, hc0, hcn, hV'⟩
    obtain ⟨Z', Hstep, hZ'_val, hZ'b, hHstep_out, hHstep_bdry⟩ :=
      cutCycle_step sd hZ_val hZb
    refine ⟨u, Z', H + Hstep, haff, hS, hface, hup', hidx_sub', hge', hZ'_val, hZ'b,
      chainOutside_add (chainOutside_mono (Nat.le_succ n) hH_out) hHstep_out, ?_⟩
    rw [map_add, hH_bdry, hHstep_bdry]
    calc sbdrySimp u + realize s Z + (realize s Z + realize s' Z')
        = sbdrySimp u + (realize s Z + realize s Z) + realize s' Z' := by abel
      _ = sbdrySimp u + realize s' Z' := by rw [finsupp_zmod2_add_self, add_zero]

theorem run_ge_init {d : ℕ} {A : ℕ → Fin d → ℝ} {ε : ℝ} {n : ℕ} {s : State d}
    (hr : Run A ε n s) : d + 1 ≤ n := by
  induction hr with
  | init => exact le_rfl
  | step _ _ _ _ _ ih => exact Nat.le_succ_of_le ih

theorem dim_ge_two_correct {r : ℕ} (A : ℕ → Fin (r + 2) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) (s : State (r + 2)) (hr : Run A ε n s) : Correct A ε n s := by
  obtain ⟨u, Z, H, haff, hS, hface, hup, -, -, hZ_val, hZb, hH_out, hH_bdry⟩ :=
    run_invariant hε hr
  have hn_ge : r + 3 ≤ n := run_ge_init hr
  refine ⟨?_, ?_⟩
  · intro x hx
    let K : Set (Fin (r + 2) → ℝ) := convexHull ℝ (s.coord '' (s.V : Set ℕ))
    have hKclosed : IsClosed K := (s.V.finite_toSet.image s.coord).isClosed_convexHull ℝ
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    have hstrict : ∀ y : Fin (r + 2) → ℝ, (∀ j < n, A j ⬝ᵥ y < 1) → y ∈ K := by
      intro y hy
      by_contra hyK
      obtain ⟨a, ha, hasum, hay⟩ :=
        strict_interior_barycentric hε hS hface (fun i hi => hy i (lt_of_lt_of_le hi hn_ge))
      have hZb_real : sbdry (realize s Z) = 0 := by
        rw [sbdry_realize s hZ_val, hZb, map_zero]
      exact no_null_homology_of_init haff ha hasum hay hKconv hyK
        (realize_in_convV s hZ_val) hZb_real
        (chainIn_ne_of_chainOutside hy hH_out) hH_bdry
    let seq : ℕ → Fin (r + 2) → ℝ := fun k => (1 - ((k + 2 : ℕ) : ℝ)⁻¹) • x
    have hseq_mem : ∀ k, seq k ∈ K := by
      intro k
      refine hstrict (seq k) fun j hj => ?_
      have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hinv_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹ := inv_pos.2 hkpos
      have hinv_lt : ((k + 2 : ℕ) : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; norm_cast; omega
      have hcoeff_nn : 0 ≤ 1 - ((k + 2 : ℕ) : ℝ)⁻¹ := by linarith
      have hdot : A j ⬝ᵥ seq k = (1 - ((k + 2 : ℕ) : ℝ)⁻¹) * (A j ⬝ᵥ x) := by
        simp [seq, dotProduct_smul]
      have hxj : A j ⬝ᵥ x ≤ 1 := hx j hj
      rw [hdot]
      nlinarith
    have htend : Filter.Tendsto seq Filter.atTop (nhds x) := by
      have hinv : Filter.Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat 2)
      have hsub : Filter.Tendsto (fun k : ℕ => 1 - ((k + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simpa [seq] using hsub.smul_const x
    exact hKclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)
  · refine convexHull_min ?_ (poly_convex A n (1 + ε))
    rintro _ ⟨v, hv, rfl⟩
    exact hup v hv

end DimGeTwo

end OMA.P_arxiv_2007_06325_c3

open OMA.P_arxiv_2007_06325_c3 OMA.S_arxiv_2007_06325_c3 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06325_c3.main := by
  intro d hd A ε hε n s hr
  rcases Nat.eq_or_lt_of_le hd with rfl | hgt
  · exact dim_one_correct A ε hε n s hr
  · obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact dim_ge_two_correct A ε hε n s hr
