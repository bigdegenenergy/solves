import OMAStatements.S_oeis_a356799_c2
import Mathlib

open OMA.S_oeis_a356799_c2

namespace OMA.P_oeis_a356799_c2

section pA
open Set Filter Topology

def Cl {ι : Type} [DecidableEq ι] (L : ι → ℂ → ℝ) (X : Set ℂ) (S : Finset ι) : Set (Finset ι) :=
  {T | ∃ z ∈ X, (∀ i ∈ S, L i z ≠ 0) ∧ T = S.filter (fun i => 0 < L i z)}

section cells
variable {ι : Type} [DecidableEq ι] {L : ι → ℂ → ℝ}

theorem Cl_fin (X : Set ℂ) (S : Finset ι) : (Cl L X S).Finite := by
  refine (S.powerset.finite_toSet).subset ?_
  rintro T ⟨z, -, -, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))

theorem Cl_perturb (hA : ∀ i (z w : ℂ) (t : ℝ), L i (z + t • w) = (1 - t) * L i z + t * L i (z + w))
    {X : Set ℂ} {S : Finset ι} {e : ι} {z : ℂ} (hz : L e z = 0) (hS : ∀ i ∈ S, L i z ≠ 0)
    {v : ℂ} (hv : 0 < L e (z + v)) (hX : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ X) :
    S.filter (fun i => 0 < L i z) ∈ Cl L (X ∩ {z | L e z < 0}) S ∧
    S.filter (fun i => 0 < L i z) ∈ Cl L (X ∩ {z | 0 < L e z}) S := by
  have h1 : ∀ i ∈ S, ∀ᶠ t : ℝ in 𝓝 0, 0 < L i (z + t • v) * L i z := by
    intro i hi
    have hc : Continuous (fun t : ℝ => L i (z + t • v) * L i z) := by
      simp only [hA]; fun_prop
    refine hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds ?_)
    simp only [zero_smul, add_zero, mem_Ioi]
    exact mul_self_pos.2 (hS i hi)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ S, 0 < L i (z + t • v) * L i z :=
    (Filter.eventually_all_finset S).2 h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h2.and hX)
  have key : ∀ t : ℝ, |t| < ε → (∀ i ∈ S, L i (z + t • v) ≠ 0) ∧
      S.filter (fun i => 0 < L i z) = S.filter (fun i => 0 < L i (z + t • v)) ∧ z + t • v ∈ X := by
    intro t ht
    obtain ⟨h3, h4⟩ := hb (by simpa [Real.dist_eq] using ht : dist t 0 < ε)
    refine ⟨fun i hi h0 => ?_, ?_, h4⟩
    · have := h3 i hi; rw [h0] at this; simp at this
    · refine Finset.filter_congr fun i hi => ?_
      have := h3 i hi
      constructor
      · intro h; exact pos_of_mul_pos_left this h.le
      · intro h; exact pos_of_mul_pos_right this h.le
  constructor
  · obtain ⟨a, b, c⟩ := key (-(ε/2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
    refine ⟨_, ⟨c, ?_⟩, a, b⟩
    simp only [mem_setOf_eq, hA, hz]; nlinarith
  · obtain ⟨a, b, c⟩ := key (ε/2) (by rw [abs_of_pos] <;> linarith)
    refine ⟨_, ⟨c, ?_⟩, a, b⟩
    simp only [mem_setOf_eq, hA, hz]; nlinarith

theorem seg_sign (hA : ∀ i (z w : ℂ) (t : ℝ), L i (z + t • w) = (1 - t) * L i z + t * L i (z + w))
    {S : Finset ι} {z w : ℂ} (hz : ∀ i ∈ S, L i z ≠ 0) (hw : ∀ i ∈ S, L i w ≠ 0)
    (h : S.filter (fun i => 0 < L i z) = S.filter (fun i => 0 < L i w)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∀ i ∈ S, L i (z + t • (w - z)) ≠ 0) ∧
    S.filter (fun i => 0 < L i z) = S.filter (fun i => 0 < L i (z + t • (w - z))) := by
  have key : ∀ i ∈ S, L i (z + t • (w - z)) ≠ 0 ∧ (0 < L i z ↔ 0 < L i (z + t • (w - z))) := by
    intro i hi
    have e1 : (0 < L i z ↔ 0 < L i w) := by
      have := Finset.ext_iff.1 h i
      simpa [hi] using this
    have e2 := hA i z (w - z) t
    rw [add_sub_cancel] at e2
    rcases lt_or_gt_of_ne (hz i hi) with h3 | h3
    · have h4 : L i w < 0 := lt_of_le_of_ne (not_lt.1 (fun h => absurd (e1.2 h) h3.le.not_gt)) (hw i hi)
      have h5 : L i (z + t • (w - z)) < 0 := by
        rw [e2]
        rcases h0.eq_or_lt with rfl | h0
        · simpa using h3
        · nlinarith [mul_neg_of_pos_of_neg h0 h4, mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h3.le)]
      exact ⟨h5.ne, ⟨fun h => absurd h h3.le.not_gt, fun h => absurd h h5.le.not_gt⟩⟩
    · have h4 := e1.1 h3
      have h5 : 0 < L i (z + t • (w - z)) := by
        rw [e2]
        rcases h0.eq_or_lt with rfl | h0
        · simpa using h3
        · nlinarith [mul_pos h0 h4, mul_nonneg (sub_nonneg.2 h1) h3.le]
      exact ⟨h5.ne', ⟨fun _ => h5, fun _ => h3⟩⟩
  exact ⟨fun i hi => (key i hi).1, Finset.filter_congr fun i hi => (key i hi).2⟩

theorem Cl_split (hA : ∀ i (z w : ℂ) (t : ℝ), L i (z + t • w) = (1 - t) * L i z + t * L i (z + w))
    {X : Set ℂ} (hX : Convex ℝ X) {S : Finset ι} {e : ι} (he : e ∉ S)
    (ho : ∀ z ∈ X, L e z = 0 → ∃ v, 0 < L e (z + v) ∧ ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ X) :
    (Cl L X (insert e S)).ncard = (Cl L X S).ncard + (Cl L (X ∩ {z | L e z = 0}) S).ncard := by
  set A := Cl L (X ∩ {z | L e z < 0}) S with hAd
  set B := Cl L (X ∩ {z | 0 < L e z}) S with hBd
  have hp : Cl L (X ∩ {z | L e z = 0}) S ⊆ A ∩ B := by
    rintro T ⟨z, ⟨hz, hz0⟩, hS, rfl⟩
    obtain ⟨v, hv, hv'⟩ := ho z hz hz0
    exact Cl_perturb hA hz0 hS hv hv'
  have hmono : ∀ Y : Set ℂ, Cl L (X ∩ Y) S ⊆ Cl L X S := by
    rintro Y T ⟨z, hz, h⟩
    exact ⟨z, hz.1, h⟩
  have hU : A ∪ B = Cl L X S := by
    apply Subset.antisymm (union_subset (hmono _) (hmono _))
    rintro T ⟨z, hz, hS, rfl⟩
    rcases lt_trichotomy (L e z) 0 with h | h | h
    · exact Or.inl ⟨z, ⟨hz, h⟩, hS, rfl⟩
    · exact Or.inl (hp ⟨z, ⟨hz, h⟩, hS, rfl⟩).1
    · exact Or.inr ⟨z, ⟨hz, h⟩, hS, rfl⟩
  have hI : A ∩ B = Cl L (X ∩ {z | L e z = 0}) S := by
    apply Subset.antisymm _ hp
    rintro T ⟨⟨z, ⟨hz, hz0⟩, hS, rfl⟩, ⟨w, ⟨hw, hw0⟩, hS', h⟩⟩
    simp only [mem_setOf_eq] at hz0 hw0
    set t := L e z / (L e z - L e w) with ht
    have hd : L e z - L e w < 0 := by linarith
    have h0 : 0 ≤ t := div_nonneg_of_nonpos hz0.le hd.le
    have h1 : t ≤ 1 := by rw [ht, div_le_one_of_neg hd]; linarith
    obtain ⟨a, b⟩ := seg_sign hA hS hS' h h0 h1
    refine ⟨z + t • (w - z), ⟨hX.add_smul_sub_mem hz hw ⟨h0, h1⟩, ?_⟩, a, b⟩
    simp only [mem_setOf_eq, hA, add_sub_cancel]
    rw [ht]
    have hd' := hd.ne
    field_simp
    ring
  have hnot : ∀ Y, ∀ T ∈ Cl L Y S, e ∉ T := by
    rintro Y T ⟨z, -, -, rfl⟩ h
    exact he (Finset.mem_filter.1 h).1
  have hE : Cl L X (insert e S) = A ∪ (insert e) '' B := by
    ext T
    constructor
    · rintro ⟨z, hz, hS, rfl⟩
      have h1 : ∀ i ∈ S, L i z ≠ 0 := fun i hi => hS i (Finset.mem_insert_of_mem hi)
      rcases lt_or_gt_of_ne (hS e (Finset.mem_insert_self _ _)) with h | h
      · left
        exact ⟨z, ⟨hz, h⟩, h1, by rw [Finset.filter_insert, if_neg h.le.not_gt]⟩
      · right
        exact ⟨_, ⟨z, ⟨hz, h⟩, h1, rfl⟩, by rw [Finset.filter_insert, if_pos (show 0 < L e z from h)]⟩
    · rintro (⟨z, ⟨hz, h⟩, h1, rfl⟩ | ⟨_, ⟨z, ⟨hz, h⟩, h1, rfl⟩, rfl⟩)
      · refine ⟨z, hz, ?_, by rw [Finset.filter_insert, if_neg (not_lt.2 (le_of_lt h))]⟩
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ne_of_lt h
        · exact h1 i hi
      · refine ⟨z, hz, ?_, by rw [Finset.filter_insert, if_pos (show 0 < L e z from h)]⟩
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ne_of_gt h
        · exact h1 i hi
  have hdis : Disjoint A ((insert e) '' B) := by
    rw [Set.disjoint_left]
    rintro T hT ⟨T', -, rfl⟩
    exact hnot _ _ hT (Finset.mem_insert_self _ _)
  have hinj : InjOn (insert e) B := by
    intro T hT T' hT' h
    have := congrArg (fun U => Finset.erase U e) h
    simpa [Finset.erase_insert (hnot _ _ hT), Finset.erase_insert (hnot _ _ hT')] using this
  rw [hE, ncard_union_eq hdis (Cl_fin _ _) ((Cl_fin _ _).image _), ncard_image_of_injOn hinj,
    ← ncard_union_add_ncard_inter A B (Cl_fin _ _) (Cl_fin _ _), hU, hI]

theorem line_count (hA : ∀ i (z w : ℂ) (t : ℝ), L i (z + t • w) = (1 - t) * L i z + t * L i (z + w))
    (ρ : ι → ℕ) {X : Set ℂ} (hX : Convex ℝ X) (hne : X.Nonempty) (S : Finset ι)
    (hρ : Set.InjOn ρ S)
    (ho : ∀ e ∈ S, ∀ z ∈ X, L e z = 0 → ∃ v, 0 < L e (z + v) ∧ ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ X)
    (hu : ∀ e ∈ S, ∀ z ∈ X, ∀ w ∈ X, L e z = 0 → L e w = 0 → z = w) :
    (Cl L X S).ncard = 1 + Nat.card {i // i ∈ S ∧ ∃ x ∈ X, L i x = 0 ∧ ∀ j ∈ S, ρ j < ρ i → L j x ≠ 0} := by
  classical
  have conv : ∀ S' : Finset ι, Nat.card {i // i ∈ S' ∧ ∃ x ∈ X, L i x = 0 ∧ ∀ j ∈ S', ρ j < ρ i → L j x ≠ 0}
      = (S'.filter (fun i => ∃ x ∈ X, L i x = 0 ∧ ∀ j ∈ S', ρ j < ρ i → L j x ≠ 0)).card := by
    intro S'
    exact Nat.subtype_card _ (fun x => by simp)
  rw [conv]
  clear conv
  induction S using Finset.induction_on_max_value ρ with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    have : Cl L X ∅ = {∅} := by
      ext T; simp only [Cl, mem_setOf_eq, mem_singleton_iff]
      constructor
      · rintro ⟨z, -, -, rfl⟩; simp
      · rintro rfl; exact ⟨x, hx, by simp, by simp⟩
    rw [this]; simp
  | insert a s ha hmax ih =>
    have hlt : ∀ j ∈ s, ρ j < ρ a := by
      intro j hj
      refine lt_of_le_of_ne (hmax j hj) fun h => ha ?_
      have := hρ (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) h
      exact this ▸ hj
    rw [Cl_split hA hX ha (ho a (Finset.mem_insert_self _ _)),
      ih (hρ.mono (by simp)) (fun e he => ho e (Finset.mem_insert_of_mem he))
        (fun e he => hu e (Finset.mem_insert_of_mem he)), Finset.filter_insert]
    have h1 : s.filter (fun i => ∃ x ∈ X, L i x = 0 ∧ ∀ j ∈ insert a s, ρ j < ρ i → L j x ≠ 0)
        = s.filter (fun i => ∃ x ∈ X, L i x = 0 ∧ ∀ j ∈ s, ρ j < ρ i → L j x ≠ 0) := by
      refine Finset.filter_congr fun i hi => ?_
      refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro h j hj; exact h j (Finset.mem_insert_of_mem hj)
      · intro h j hj hji
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd hji (hlt i hi).le.not_gt
        · exact h j hj hji
    rw [h1]
    split_ifs with hc
    · obtain ⟨x, hx, hx0, hxj⟩ := hc
      have : Cl L (X ∩ {z | L a z = 0}) s = {s.filter (fun i => 0 < L i x)} := by
        ext T; simp only [Cl, mem_setOf_eq, mem_singleton_iff]
        constructor
        · rintro ⟨z, ⟨hz, hz0⟩, -, rfl⟩
          rw [hu a (Finset.mem_insert_self _ _) z hz x hx hz0 hx0]
        · rintro rfl
          exact ⟨x, ⟨hx, hx0⟩, fun i hi => hxj i (Finset.mem_insert_of_mem hi) (hlt i hi), rfl⟩
      rw [this, ncard_singleton, Finset.card_insert_of_notMem (by simp [ha])]; ring
    · have : Cl L (X ∩ {z | L a z = 0}) s = ∅ := by
        ext T; simp only [Cl, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨z, ⟨hz, hz0⟩, h, -⟩
        refine hc ⟨z, hz, hz0, fun j hj hja => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd hja (lt_irrefl _)
        · exact h j hj
      rw [this, ncard_empty]; rfl

theorem plane_count (hA : ∀ i (z w : ℂ) (t : ℝ), L i (z + t • w) = (1 - t) * L i z + t * L i (z + w))
    (ρ : ι → ℕ) {P : Set ℂ} (hP : Convex ℝ P) (hPo : IsOpen P) (hne : P.Nonempty) (S : Finset ι)
    (hρ : Set.InjOn ρ S)
    (hme : ∀ e ∈ S, ∃ z ∈ P, L e z = 0)
    (ho : ∀ e ∈ S, ∀ z, L e z = 0 → ∃ v, 0 < L e (z + v))
    (ho2 : ∀ e ∈ S, ∀ a ∈ S, e ≠ a → ∀ z, L e z = 0 → L a z = 0 → ∃ v, L e (z + v) = 0 ∧ 0 < L a (z + v))
    (hu : ∀ e ∈ S, ∀ a ∈ S, e ≠ a → ∀ z w, L e z = 0 → L a z = 0 → L e w = 0 → L a w = 0 → z = w) :
    (Cl L P S).ncard = 1 + ∑ e ∈ S, (1 + Nat.card {i // i ∈ S ∧ ρ i < ρ e ∧
      ∃ x ∈ P, L e x = 0 ∧ L i x = 0 ∧ ∀ j ∈ S, ρ j < ρ i → L j x ≠ 0}) := by
  classical
  have hev : ∀ z ∈ P, ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ P := by
    intro z hz v
    have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    exact hc.continuousAt.eventually_mem (hPo.mem_nhds (by simpa using hz))
  induction S using Finset.induction_on_max_value ρ with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    have : Cl L P ∅ = {∅} := by
      ext T; simp only [Cl, mem_setOf_eq, mem_singleton_iff]
      constructor
      · rintro ⟨z, -, -, rfl⟩; simp
      · rintro rfl; exact ⟨x, hx, by simp, by simp⟩
    rw [this]; simp
  | insert a s ha hmax ih =>
    have hlt : ∀ j ∈ s, ρ j < ρ a := by
      intro j hj
      refine lt_of_le_of_ne (hmax j hj) fun h => ha ?_
      have := hρ (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) h
      exact this ▸ hj
    have has := Finset.mem_insert_self a s
    have hms : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have hnea : ∀ i ∈ s, a ≠ i := fun i hi h => ha (h ▸ hi)
    have hcv : Convex ℝ (P ∩ {z | L a z = 0}) := by
      intro z hz w hw p q hp hq hpq
      refine ⟨hP hz.1 hw.1 hp hq hpq, ?_⟩
      have h1 := hA a z (w - z) q
      have h2 : z + q • (w - z) = p • z + q • w := by
        have : p = 1 - q := by linarith
        subst this; module
      simp only [mem_setOf_eq]
      rw [← h2, h1, add_sub_cancel, hz.2, hw.2]; ring
    have hl := line_count hA ρ hcv (by obtain ⟨z, h1, h2⟩ := hme a has; exact ⟨z, h1, h2⟩) s
      (hρ.mono (by simp))
      (by
        rintro e he z ⟨hz, hz0⟩ hze
        obtain ⟨v, h1, h2⟩ := ho2 a has e (hms e he) (hnea e he) z hz0 hze
        refine ⟨v, h2, (hev z hz v).mono fun t ht => ⟨ht, ?_⟩⟩
        simp only [mem_setOf_eq] at hz0 ⊢
        rw [hA, hz0, h1]; ring)
      (by
        rintro e he z ⟨hz, hz0⟩ w ⟨hw, hw0⟩ h1 h2
        exact hu a has e (hms e he) (hnea e he) z w hz0 h1 hw0 h2)
    rw [Cl_split hA hP ha (fun z hz hz0 => by
        obtain ⟨v, hv⟩ := ho a has z hz0
        exact ⟨v, hv, hev z hz v⟩), hl,
      ih (hρ.mono (by simp)) (fun e he => hme e (hms e he)) (fun e he => ho e (hms e he))
        (fun e he b hb => ho2 e (hms e he) b (hms b hb)) (fun e he b hb => hu e (hms e he) b (hms b hb)),
      Finset.sum_insert ha]
    have e1 : ∀ e ∈ s, Nat.card {i // i ∈ insert a s ∧ ρ i < ρ e ∧
        ∃ x ∈ P, L e x = 0 ∧ L i x = 0 ∧ ∀ j ∈ insert a s, ρ j < ρ i → L j x ≠ 0} =
        Nat.card {i // i ∈ s ∧ ρ i < ρ e ∧
        ∃ x ∈ P, L e x = 0 ∧ L i x = 0 ∧ ∀ j ∈ s, ρ j < ρ i → L j x ≠ 0} := by
      intro e he
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      constructor
      · rintro ⟨h1, h2, x, h3, h4, h5, h6⟩
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd h2 (hlt e he).le.not_gt
        · exact ⟨h1, h2, x, h3, h4, h5, fun j hj => h6 j (hms j hj)⟩
      · rintro ⟨h1, h2, x, h3, h4, h5, h6⟩
        refine ⟨hms i h1, h2, x, h3, h4, h5, fun j hj hji => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd hji (hlt i h1).le.not_gt
        · exact h6 j hj hji
    have e2 : Nat.card {i // i ∈ insert a s ∧ ρ i < ρ a ∧
        ∃ x ∈ P, L a x = 0 ∧ L i x = 0 ∧ ∀ j ∈ insert a s, ρ j < ρ i → L j x ≠ 0} =
        Nat.card {i // i ∈ s ∧ ∃ x ∈ P ∩ {z | L a z = 0}, L i x = 0 ∧ ∀ j ∈ s, ρ j < ρ i → L j x ≠ 0} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      constructor
      · rintro ⟨h1, h2, x, h3, h4, h5, h6⟩
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd h2 (lt_irrefl _)
        · exact ⟨h1, x, ⟨h3, h4⟩, h5, fun j hj => h6 j (hms j hj)⟩
      · rintro ⟨h1, x, ⟨h3, h4⟩, h5, h6⟩
        refine ⟨hms i h1, hlt i h1, x, h3, h4, h5, fun j hj hji => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd hji (hlt i h1).le.not_gt
        · exact h6 j hj hji
    rw [Finset.sum_congr rfl (fun e he => congrArg (fun m => 1 + m) (e1 e he)), e2]
    ring

theorem comp_count (hA : ∀ i (z w : ℂ) (t : ℝ), L i (z + t • w) = (1 - t) * L i z + t * L i (z + w))
    (hC : ∀ i, Continuous (L i)) {P C : Set ℂ} (hP : Convex ℝ P) (S : Finset ι)
    (hPC : ∀ z ∈ P, z ∈ C ↔ ∃ i ∈ S, L i z = 0) :
    Nat.card (ConnectedComponents ↥(P \ C)) = (Cl L P S).ncard := by
  classical
  have hU : ∀ z : ↥(P \ C), ∀ i ∈ S, L i z ≠ 0 := fun z i hi h =>
    z.2.2 ((hPC z z.2.1).2 ⟨i, hi, h⟩)
  letI : TopologicalSpace (Finset ι) := ⊥
  haveI : DiscreteTopology (Finset ι) := ⟨rfl⟩
  let σ : ↥(P \ C) → Finset ι := fun z => S.filter (fun i => 0 < L i z)
  have hσ : Continuous σ := by
    rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
    intro z
    have h1 : ∀ i ∈ S, ∀ᶠ w : ↥(P \ C) in 𝓝 z, 0 < L i w * L i z := by
      intro i hi
      have hc : Continuous (fun w : ↥(P \ C) => L i w * L i z) :=
        ((hC i).comp continuous_subtype_val).mul continuous_const
      exact hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (mul_self_pos.2 (hU z i hi)))
    filter_upwards [(Filter.eventually_all_finset S).2 h1] with w hw
    refine Finset.filter_congr fun i hi => ?_
    have := hw i hi
    constructor
    · intro h; exact pos_of_mul_pos_right this h.le
    · intro h; exact pos_of_mul_pos_left this h.le
  have hr : Set.range hσ.connectedComponentsLift = Cl L P S := by
    ext T
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [hσ.connectedComponentsLift_apply_coe]
      exact ⟨z, z.2.1, hU z, rfl⟩
    · rintro ⟨z, hz, h, rfl⟩
      have hzC : z ∉ C := fun hc => by
        obtain ⟨i, hi, h0⟩ := (hPC z hz).1 hc
        exact h i hi h0
      refine ⟨((⟨z, hz, hzC⟩ : ↥(P \ C)) : ConnectedComponents _), ?_⟩
      rw [hσ.connectedComponentsLift_apply_coe]
  have hinj : Function.Injective hσ.connectedComponentsLift := by
    intro c c' h
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c'
    rw [hσ.connectedComponentsLift_apply_coe, hσ.connectedComponentsLift_apply_coe] at h
    rw [ConnectedComponents.coe_eq_coe']
    have hsub : segment ℝ (w : ℂ) z ⊆ P \ C := by
      rw [segment_eq_image']
      rintro _ ⟨t, ht, rfl⟩
      have hp := hP.add_smul_sub_mem w.2.1 z.2.1 ht
      refine ⟨hp, fun hc => ?_⟩
      obtain ⟨i, hi, h0⟩ := (hPC _ hp).1 hc
      exact (seg_sign hA (hU w) (hU z) h.symm ht.1 ht.2).1 i hi h0
    have := (convex_segment (w : ℂ) (z : ℂ)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hsub (right_mem_segment ℝ _ _)
    rw [connectedComponentIn_eq_image w.2] at this
    obtain ⟨y, hy, hyz⟩ := this
    rwa [Subtype.ext hyz] at hy
  rw [← hr, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective _ hinj)
end cells
end pA

section pB
theorem dv {d x y : ℤ} (h : d ∣ x) (e : x = y) : d ∣ y := e ▸ h

theorem zpow_toNat {N : ℕ} (hN : 0 < N) {η : ℂ} (h : η ^ N = 1) (x : ℤ) :
    η ^ x = η ^ ((x % N).toNat) := by
  have h0 : η ≠ 0 := by rintro rfl; simp [hN.ne'] at h
  have h1 : (0 : ℤ) ≤ x % N := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
  rw [← zpow_natCast, Int.toNat_of_nonneg h1]
  conv_lhs => rw [← Int.emod_add_mul_ediv x N, zpow_add₀ h0, zpow_mul, zpow_natCast, h, one_zpow, mul_one]

theorem galois {ι : Type} [Fintype ι] {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (α x : ι → ℤ) (h : ∑ i, (α i : ℂ) * ζ ^ (x i) = 0) (r : ℕ) (hr : r.Coprime N) :
    ∑ i, (α i : ℂ) * (ζ ^ r) ^ (x i) = 0 := by
  let P : Polynomial ℤ := ∑ i, Polynomial.C (α i) * Polynomial.X ^ ((x i % N).toNat)
  have hP : ∀ η : ℂ, η ^ N = 1 → Polynomial.aeval η P = ∑ i, (α i : ℂ) * η ^ (x i) := by
    intro η hη
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zpow_toNat hN hη]; simp
  have h1 : Polynomial.aeval ζ P = 0 := by rw [hP ζ hζ.pow_eq_one, h]
  have h2 := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hN) h1
  rw [hζ.minpoly_eq_pow_coprime hr] at h2
  rw [← hP _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])]
  obtain ⟨Q, hQ⟩ := h2
  rw [hQ, map_mul, minpoly.aeval, zero_mul]

theorem four {ι : Type} [Fintype ι] {d : ℕ} (hd : 1 < d) {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    (c : ι → ℂ) (x : ι → ℤ) (u : ℤ) :
    ∑ j ∈ Finset.range d, (ω ^ (-u)) ^ j * ∑ i, c i * (ω ^ (x i)) ^ j =
      d * ∑ i, if (d : ℤ) ∣ x i - u then c i else 0 := by
  have h0 : ω ≠ 0 := hω.ne_zero (by omega)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ j ∈ Finset.range d, (ω ^ (-u)) ^ j * (c i * (ω ^ (x i)) ^ j) = c i * (ω ^ (x i - u)) ^ j := by
    intro j _
    rw [sub_eq_neg_add, zpow_add₀ h0, mul_pow]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  split_ifs with h
  · rw [(hω.zpow_eq_one_iff_dvd _).2 h]; simp [mul_comm]
  · have h1 : ω ^ (x i - u) ≠ 1 := fun h' => h ((hω.zpow_eq_one_iff_dvd _).1 h')
    rw [geom_sum_eq h1]
    have : (ω ^ (x i - u)) ^ d = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    rw [this]; simp

theorem sep {ι : Type} [Fintype ι] {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (α x : ι → ℤ) (h : ∑ i, (α i : ℂ) * ζ ^ (x i) = 0) {d : ℕ} (hd : 1 < d) (hdN : d ∣ N)
    (H : (∀ q : ℕ, q.Prime → q ∣ d → q ∣ N / d) ∨ (d.Prime ∧ ∃ u0 : ℤ, ∀ i, ¬ (d : ℤ) ∣ x i - u0))
    (u : ℤ) : ∑ i, (if (d : ℤ) ∣ x i - u then (α i : ℂ) * ζ ^ (x i) else 0) = 0 := by
  obtain ⟨M, rfl⟩ := hdN
  have hM : d * M / d = M := Nat.mul_div_cancel_left _ (by omega)
  rw [hM] at H
  have hω : IsPrimitiveRoot (ζ ^ M) d := hζ.pow hN (mul_comm _ _)
  have h0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  have hS : ∀ j : ℕ, (1 + j * M).Coprime (d * M) →
      ∑ i, ((α i : ℂ) * ζ ^ (x i)) * ((ζ ^ M) ^ (x i)) ^ j = 0 := by
    intro j hj
    rw [← galois hN hζ α x h _ hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (ζ ^ (1 + j * M)) ^ x i = ζ ^ x i * ((ζ ^ M) ^ (x i)) ^ j := by
      simp only [← zpow_natCast, ← zpow_mul]
      rw [← zpow_add₀ h0]; congr 1; push_cast; ring
    rw [this]; ring
  have hcop : ∀ j : ℕ, (∀ q : ℕ, q.Prime → q ∣ d → ¬ q ∣ 1 + j * M) → (1 + j * M).Coprime (d * M) := by
    intro j hj
    refine Nat.Coprime.mul_right (Nat.coprime_of_dvd fun q hq h1 h2 => hj q hq h2 h1) ?_
    simp
  have hall : ∀ j ∈ Finset.range d, ∑ i, ((α i : ℂ) * ζ ^ (x i)) * ((ζ ^ M) ^ (x i)) ^ j = 0 := by
    rcases H with H | ⟨hp, u0, hu0⟩
    · intro j _
      refine hS j (hcop j fun q hq hqd hqj => ?_)
      have := (Nat.dvd_add_left (Dvd.dvd.mul_left (H q hq hqd) j)).1 hqj
      exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    · intro j0 hj0
      by_cases hb : d ∣ 1 + j0 * M
      swap
      · refine hS j0 (hcop j0 fun q hq hqd hqj => ?_)
        rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hqd] at hqj
        exact hb hqj
      have h4 := four hd hω (fun i => (α i : ℂ) * ζ ^ (x i)) x u0
      simp only [hu0, if_false, Finset.sum_const_zero, mul_zero] at h4
      rw [Finset.sum_eq_single_of_mem j0 hj0] at h4
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd h5 (pow_ne_zero _ (zpow_ne_zero _ (pow_ne_zero _ h0)))
        · exact h5
      · intro j hj hjj
        rw [hS j, mul_zero]
        refine hcop j fun q hq hqd hqj => ?_
        rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hqd] at hqj
        have h6 : (d : ℤ) ∣ ((j : ℤ) - j0) * M := by
          have a1 : (d : ℤ) ∣ 1 + j * M := by exact_mod_cast hqj
          have a2 : (d : ℤ) ∣ 1 + j0 * M := by exact_mod_cast hb
          have := dvd_sub a1 a2
          exact dv (this) (by ring)
        rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h6 with h7 | h7
        · simp only [Finset.mem_range] at hj hj0
          have := Int.eq_zero_of_abs_lt_dvd h7 (by rw [abs_lt]; constructor <;> omega)
          omega
        · have h8 : d ∣ M := by exact_mod_cast h7
          have := (Nat.dvd_add_left (Dvd.dvd.mul_left h8 j0)).1 hb
          exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have h4 := four hd hω (fun i => (α i : ℂ) * ζ ^ (x i)) x u
  rw [Finset.sum_eq_zero (fun j hj => by rw [hall j hj, mul_zero])] at h4
  rcases mul_eq_zero.1 h4.symm with h5 | h5
  · exact absurd h5 (by exact_mod_cast (by omega : d ≠ 0))
  · exact h5

/-- the unit vector with angle `pi x / n` -/
noncomputable def ee (n : ℕ) (x : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) ^ x
noncomputable def sn (n : ℕ) (x : ℤ) : ℝ := Real.sin (Real.pi * x / n)

theorem ee_eq {n : ℕ} (hn : 0 < n) (x : ℤ) :
    ee n x = (Real.cos (Real.pi * x / n) : ℂ) + (Real.sin (Real.pi * x / n) : ℂ) * Complex.I := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ee, ← Complex.exp_int_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1; push_cast; field_simp

theorem ee_add (n : ℕ) (x y : ℤ) : ee n (x + y) = ee n x * ee n y := by
  rw [ee, zpow_add₀ (Complex.exp_ne_zero _)]; rfl

theorem ee_ne (n : ℕ) (x : ℤ) : ee n x ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero _)

theorem ee_sub {n : ℕ} (hn : 0 < n) (x : ℤ) : ee n x - ee n (-x) = 2 * (sn n x : ℂ) * Complex.I := by
  rw [ee_eq hn, ee_eq hn, sn]
  have : Real.pi * ((-x : ℤ) : ℝ) / n = -(Real.pi * x / n) := by push_cast; ring
  rw [this, Real.cos_neg, Real.sin_neg]; push_cast; ring

theorem sn_pos {n : ℕ} {x : ℤ} (h0 : 0 < x) (h1 : x < n) : 0 < sn n x := by
  have hx : (0 : ℝ) < x := by exact_mod_cast h0
  have hx1 : (x : ℝ) < n := by exact_mod_cast h1
  have hn : (0 : ℝ) < n := hx.trans hx1
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hn]; exact mul_lt_mul_of_pos_left hx1 Real.pi_pos

theorem sn_neg (n : ℕ) (x : ℤ) : sn n (-x) = - sn n x := by
  rw [sn, sn, ← Real.sin_neg]; congr 1; push_cast; ring

theorem sn_mul {n l : ℕ} (hl : 0 < l) (x : ℤ) : sn (l * n) (l * x) = sn n x := by
  have : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [sn, sn]; congr 1; push_cast
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp

theorem sep6 {n : ℕ} (hn : 0 < n) {a b c p q s : ℤ}
    (h : a * sn n p + b * sn n q + c * sn n s = 0) {d : ℕ} (hd : 1 < d) (hdN : d ∣ 2 * n)
    (H : (∀ q : ℕ, q.Prime → q ∣ d → q ∣ 2 * n / d) ∨ (d.Prime ∧ ∃ u0 : ℤ,
      ¬ (d : ℤ) ∣ p - u0 ∧ ¬ (d : ℤ) ∣ -p - u0 ∧ ¬ (d : ℤ) ∣ q - u0 ∧ ¬ (d : ℤ) ∣ -q - u0 ∧
      ¬ (d : ℤ) ∣ s - u0 ∧ ¬ (d : ℤ) ∣ -s - u0))
    (u : ℤ) :
    (if (d : ℤ) ∣ p - u then (a : ℂ) * ee n p else 0) - (if (d : ℤ) ∣ -p - u then (a : ℂ) * ee n (-p) else 0)
    + (if (d : ℤ) ∣ q - u then (b : ℂ) * ee n q else 0) - (if (d : ℤ) ∣ -q - u then (b : ℂ) * ee n (-q) else 0)
    + (if (d : ℤ) ∣ s - u then (c : ℂ) * ee n s else 0) - (if (d : ℤ) ∣ -s - u then (c : ℂ) * ee n (-s) else 0)
    = 0 := by
  have hN : 0 < 2 * n := by omega
  have hζ := Complex.isPrimitiveRoot_exp (2 * n) hN.ne'
  have hr : ∑ i : Fin 6, ((![a, -a, b, -b, c, -c] i : ℤ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) ^ (![p, -p, q, -q, s, -s] i) = 0 := by
    have h' : (a : ℂ) * sn n p + b * sn n q + c * sn n s = 0 := by exact_mod_cast h
    have e1 := ee_sub hn p
    have e2 := ee_sub hn q
    have e3 := ee_sub hn s
    simp only [ee] at e1 e2 e3
    simp [Fin.sum_univ_six]
    simp only [zpow_neg] at e1 e2 e3
    push_cast at e1 e2 e3
    linear_combination (a : ℂ) * e1 + (b : ℂ) * e2 + (c : ℂ) * e3 + 2 * Complex.I * h'
  have := sep hN hζ _ _ hr hd hdN (H.imp id (fun ⟨hp, u0, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨hp, u0, by intro i; fin_cases i <;> simpa⟩)) u
  rw [Fin.sum_univ_six] at this
  have this' : (if (d : ℤ) ∣ p - u then (a : ℂ) * ee n p else 0)
    + (if (d : ℤ) ∣ -p - u then ((-a : ℤ) : ℂ) * ee n (-p) else 0)
    + (if (d : ℤ) ∣ q - u then (b : ℂ) * ee n q else 0)
    + (if (d : ℤ) ∣ -q - u then ((-b : ℤ) : ℂ) * ee n (-q) else 0)
    + (if (d : ℤ) ∣ s - u then (c : ℂ) * ee n s else 0)
    + (if (d : ℤ) ∣ -s - u then ((-c : ℤ) : ℂ) * ee n (-s) else 0) = 0 := this
  have ng : ∀ (P : Prop) [Decidable P] (x : ℤ) (y : ℂ),
      (if P then ((-x : ℤ) : ℂ) * y else 0) = -(if P then (x : ℂ) * y else 0) := by
    intro P _ x y
    split_ifs
    · push_cast; ring
    · simp
  simp only [ng] at this'
  linear_combination this'

theorem im_rel {n : ℕ} (hn : 0 < n) {a b c p q s : ℤ}
    (h : (a : ℂ) * ee n p + b * ee n q + c * ee n s = 0) :
    a * sn n (p - q) + c * sn n (s - q) = 0 := by
  have h1 : (a : ℂ) * ee n (p - q) + b * ee n 0 + c * ee n (s - q) = 0 := by
    have e1 : ee n (p - q) = ee n p * ee n (-q) := by rw [← ee_add]; rfl
    have e2 : ee n 0 = ee n q * ee n (-q) := by rw [← ee_add, add_neg_cancel]
    have e3 : ee n (s - q) = ee n s * ee n (-q) := by rw [← ee_add]; rfl
    rw [e1, e2, e3]; linear_combination ee n (-q) * h
  rw [ee_eq hn, ee_eq hn, ee_eq hn] at h1
  have := congrArg Complex.im h1
  simpa [sn, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sin] using this

theorem int_mul_pos_zero {a : ℤ} {x : ℝ} (hx : 0 < x) (h : a * x = 0) : a = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact_mod_cast h
  · exact absurd h hx.ne'

theorem two_step {n : ℕ} {a b p q : ℤ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < n)
    (h : a * sn n p + b * sn n q = 0) {d : ℕ} (hd : 1 < d) (hdN : d ∣ 2 * n)
    (H : (∀ q : ℕ, q.Prime → q ∣ d → q ∣ 2 * n / d) ∨ (d.Prime ∧ 5 ≤ d))
    (hdp : ¬ (d : ℤ) ∣ 2 * p) : (a = 0 ∧ b = 0) ∨ (p = q ∧ a = -b) := by
  have hn : 0 < n := by omega
  have ha0 : a = 0 → (a = 0 ∧ b = 0) := by
    intro ha; refine ⟨ha, int_mul_pos_zero (sn_pos hq (by omega)) (x := sn n q) ?_⟩
    rw [ha] at h; simpa using h
  have hb0 : b = 0 → (a = 0 ∧ b = 0) := by
    intro hb; refine ⟨int_mul_pos_zero (sn_pos hp (by omega)) (x := sn n p) ?_, hb⟩
    rw [hb] at h; simpa using h
  by_cases hpe : p = q
  · right; refine ⟨hpe, ?_⟩
    subst hpe
    have : a + b = 0 := int_mul_pos_zero (sn_pos hp (by omega)) (x := sn n p) (by push_cast; linarith)
    omega
  have h3 : a * sn n p + b * sn n q + (0 : ℤ) * sn n p = 0 := by simpa using h
  have hdp' : ¬ (d : ℤ) ∣ p := fun h => hdp (Dvd.dvd.mul_left h 2)
  have key := sep6 hn h3 hd hdN (H.imp id (fun ⟨hpr, h5⟩ => ⟨hpr, by
    have hP := Nat.prime_iff_prime_int.1 hpr
    by_cases hdq : (d : ℤ) ∣ q
    · have h3p : ¬ (d : ℤ) ∣ 3 * p := by
        intro h'
        rcases hP.dvd_or_dvd h' with h' | h'
        · have := Int.le_of_dvd (by norm_num) h'; omega
        · exact hdp' h'
      refine ⟨2 * p, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h'; apply hdp'; have := dvd_neg.2 h'; exact dv (this) (by ring)
      · intro h'; apply h3p; have := dvd_neg.2 h'; exact dv (this) (by ring)
      · intro h'; apply hdp; have := dvd_sub hdq h'; exact dv (this) (by ring)
      · intro h'; apply hdp; have := dvd_neg.2 (dvd_add hdq h'); exact dv (this) (by ring)
      · intro h'; apply hdp'; have := dvd_neg.2 h'; exact dv (this) (by ring)
      · intro h'; apply h3p; have := dvd_neg.2 h'; exact dv (this) (by ring)
    · exact ⟨0, by simpa using ⟨hdp', hdq, hdp'⟩⟩⟩)) p
  have t1 : (d : ℤ) ∣ p - p := by simp
  have t2 : ¬ (d : ℤ) ∣ -p - p := by
    intro h'; apply hdp; have := dvd_neg.2 h'; exact dv (this) (by ring)
  simp only [t1, t2, if_true, if_false, Int.cast_zero, zero_mul, ite_self, sub_zero, add_zero] at key
  by_cases u1 : (d : ℤ) ∣ q - p <;> by_cases u2 : (d : ℤ) ∣ -q - p
  · exact absurd (by have := dvd_neg.2 (dvd_add u1 u2); exact dv (this) (by ring)) hdp
  · simp only [u1, u2, if_true, if_false, sub_zero] at key
    have h6 := im_rel hn (a := a) (b := b) (c := 0) (p := p) (q := q) (s := q) (by simpa using key)
    simp only [Int.cast_zero, zero_mul, add_zero] at h6
    left; apply ha0
    rcases lt_or_gt_of_ne hpe with h7 | h7
    · have : p - q = -(q - p) := by ring
      rw [this, sn_neg] at h6
      exact int_mul_pos_zero (sn_pos (by omega) (by omega)) (x := sn n (q - p)) (by linarith)
    · exact int_mul_pos_zero (sn_pos (by omega) (by omega)) h6
  · simp only [u1, u2, if_true, if_false, add_zero] at key
    have h6 := im_rel hn (a := a) (b := -b) (c := 0) (p := p) (q := -q) (s := q)
      (by push_cast; linear_combination key)
    simp only [Int.cast_zero, zero_mul, add_zero] at h6
    left; apply ha0
    exact int_mul_pos_zero (sn_pos (by omega) (by omega)) h6
  · simp only [u1, u2, if_false, add_zero, sub_zero] at key
    left; apply ha0
    rcases mul_eq_zero.1 key with h7 | h7
    · exact_mod_cast h7
    · exact absurd h7 (ee_ne _ _)

theorem dvd_six {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n) (h9 : ¬ 9 ∣ n)
    (h5 : ∀ l : ℕ, l.Prime → 5 ≤ l → ¬ l ∣ n) : n ∣ 6 := by
  rw [← Nat.factorization_le_iff_dvd hn.ne' (by norm_num)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have key : ∀ q : ℕ, q.Prime → q ∣ 6 → ¬ q ^ 2 ∣ n → n.factorization q ≤ (6 : ℕ).factorization q := by
    intro q hq h1 h2
    have a1 : 1 ≤ (6 : ℕ).factorization q := (hq.dvd_iff_one_le_factorization (by norm_num)).1 h1
    have a2 : ¬ 2 ≤ n.factorization q := fun h => h2 ((hq.pow_dvd_iff_le_factorization hn.ne').2 h)
    omega
  rcases lt_or_ge p 5 with h | h
  · have := hp.two_le
    interval_cases p
    · exact key 2 Nat.prime_two (by norm_num) (by simpa using h4)
    · exact key 3 Nat.prime_three (by norm_num) (by simpa using h9)
    · exact absurd hp (by norm_num)
  · rw [Nat.factorization_eq_zero_of_not_dvd (h5 p hp h)]; exact Nat.zero_le _

theorem sqrt3_rel {x y : ℤ} (h : (x : ℝ) + y * Real.sqrt 3 = 0) : x = 0 ∧ y = 0 := by
  have hi : Irrational (Real.sqrt 3) := by
    have := Nat.prime_three.irrational_sqrt; simpa using this
  have hy : y = 0 := by
    by_contra hy
    apply hi
    have : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    exact ⟨-x / y, by push_cast; field_simp; linarith⟩
  subst hy
  simp at h
  exact ⟨h, rfl⟩

theorem two_base {a b p q : ℤ} (hp : 0 < p) (hlt : p < q) (hpq : p + q < 6)
    (h : a * sn 6 p + b * sn 6 q = 0) : (a = 0 ∧ b = 0) ∨ (p = 1 ∧ q = 3 ∧ a = -2 * b) := by
  have s1 : sn 6 1 = 1 / 2 := by rw [sn, ← Real.sin_pi_div_six]; congr 1; push_cast; ring
  have s2 : sn 6 2 = Real.sqrt 3 / 2 := by rw [sn, ← Real.sin_pi_div_three]; congr 1; push_cast; ring
  have s3 : sn 6 3 = 1 := by rw [sn, ← Real.sin_pi_div_two]; congr 1; push_cast; ring
  have s4 : sn 6 4 = Real.sqrt 3 / 2 := by
    rw [sn, ← Real.sin_pi_div_three, ← Real.sin_pi_sub]; congr 1; push_cast; ring
  have hp2 : p ≤ 2 := by omega
  have hq2 : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> simp only [s1, s2, s3, s4] at h
  · left; exact sqrt3_rel (by linarith)
  · right; refine ⟨rfl, rfl, ?_⟩
    have : (a : ℝ) = ((-2 * b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · left; exact sqrt3_rel (by linarith)
  · left
    have := sqrt3_rel (x := 2 * b) (y := a) (by push_cast; linarith)
    omega
  all_goals omega

theorem two_term (n : ℕ) : ∀ {a b p q : ℤ}, 0 < p → 0 < q → p + q < n →
    a * sn n p + b * sn n q = 0 → (a = 0 ∧ b = 0) ∨ (p = q ∧ a = -b) ∨
      ((n : ℤ) = 6 * p ∧ (n : ℤ) = 2 * q ∧ a = -2 * b) ∨ ((n : ℤ) = 6 * q ∧ (n : ℤ) = 2 * p ∧ b = -2 * a) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b p q hp hq hpq h
  have hn : 0 < n := by omega
  
  have step : ∀ d l : ℕ, 1 < d → 1 < l → d ∣ 2 * n → l ∣ n →
      ((∀ q : ℕ, q.Prime → q ∣ d → q ∣ 2 * n / d) ∨ (d.Prime ∧ 5 ≤ d)) →
      (∀ x : ℤ, (d : ℤ) ∣ 2 * x → (l : ℤ) ∣ x) → (a = 0 ∧ b = 0) ∨ (p = q ∧ a = -b) ∨
      ((n : ℤ) = 6 * p ∧ (n : ℤ) = 2 * q ∧ a = -2 * b) ∨ ((n : ℤ) = 6 * q ∧ (n : ℤ) = 2 * p ∧ b = -2 * a) := by
    intro d l hd hl hdN hln H hx
    by_cases h1 : (d : ℤ) ∣ 2 * p
    · by_cases h2 : (d : ℤ) ∣ 2 * q
      · obtain ⟨m, rfl⟩ := hln
        obtain ⟨p', rfl⟩ := hx p h1
        obtain ⟨q', rfl⟩ := hx q h2
        have hl0 : (0 : ℤ) < l := by omega
        rw [sn_mul (by omega), sn_mul (by omega)] at h
        have hm : 0 < m := Nat.pos_of_mul_pos_left hn |> fun _ => by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0; simp at hn
          · exact h0
        have := ih m (by nlinarith) (pos_of_mul_pos_right hp hl0.le) (pos_of_mul_pos_right hq hl0.le)
          (by push_cast at hpq; exact lt_of_mul_lt_mul_left (by linarith) hl0.le) h
        rcases this with h | ⟨h, h'⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨by rw [h], h'⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, h''⟩))
          · push_cast; rw [h]; ring
          · push_cast; rw [h']; ring
        · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, h''⟩))
          · push_cast; rw [h]; ring
          · push_cast; rw [h']; ring
      · rcases two_step (a := b) (b := a) hq hp (by omega) (by linarith) hd hdN H h2 with h3 | h3
        · exact Or.inl ⟨h3.2, h3.1⟩
        · exact Or.inr (Or.inl ⟨h3.1.symm, by omega⟩)
    · rcases two_step hp hq hpq h hd hdN H h1 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
  by_cases h5 : ∃ l : ℕ, l.Prime ∧ 5 ≤ l ∧ l ∣ n
  · obtain ⟨l, hl, hl5, hln⟩ := h5
    refine step l l hl.one_lt hl.one_lt (Dvd.dvd.mul_left hln 2) hln (Or.inr ⟨hl, hl5⟩) fun x hx => ?_
    rcases (Nat.prime_iff_prime_int.1 hl).dvd_or_dvd hx with h' | h'
    · have := Int.le_of_dvd (by norm_num) h'; omega
    · exact h'
  by_cases h9 : 9 ∣ n
  · refine step 3 3 (by norm_num) (by norm_num) (by omega) (by omega) (Or.inl fun q hq hq3 => ?_)
      (fun x hx => by push_cast at hx ⊢; omega)
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 hq3]; omega
  by_cases h4 : 4 ∣ n
  · refine step 4 2 (by norm_num) (by norm_num) (by omega) (by omega) (Or.inl fun q hq hq3 => ?_)
      (fun x hx => by push_cast at hx ⊢; omega)
    have : q ∣ 2 ^ 2 := by simpa using hq3
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow this)]; omega
  have h6 := dvd_six hn h4 h9 (fun l hl hl5 hln => h5 ⟨l, hl, hl5, hln⟩)
  by_cases hpe : p = q
  · right; left; refine ⟨hpe, ?_⟩
    subst hpe
    have : a + b = 0 := int_mul_pos_zero (sn_pos hp (by omega)) (x := sn n p) (by push_cast; linarith)
    omega
  have hn6 : n = 6 := by
    have := Nat.le_of_dvd (by norm_num) h6
    interval_cases n <;> omega
  subst hn6
  rcases lt_or_gt_of_ne hpe with h7 | h7
  · rcases two_base hp h7 (by exact_mod_cast hpq) h with h8 | ⟨rfl, rfl, h8⟩
    · exact Or.inl h8
    · right; right; left; exact ⟨by norm_num, by norm_num, h8⟩
  · rcases two_base hq h7 (by push_cast at hpq; omega) (a := b) (b := a) (by linarith) with h8 | ⟨rfl, rfl, h8⟩
    · exact Or.inl ⟨h8.2, h8.1⟩
    · right; right; right; exact ⟨by norm_num, by norm_num, h8⟩

theorem mid {n : ℕ} (ho : n % 2 = 1) (h9 : 9 ∣ n) {a b c p q s : ℤ} (hp : 0 < p) (hpq : p ≤ q) (hqs : q ≤ s)
    (hs : p + q + s = n) (h3 : ¬ (3 : ℤ) ∣ q)
    (h : (a : ℂ) * ee n p + b * ee n q + c * ee n s = 0) : a = 0 ∨ c = 0 := by
  have hn : 0 < n := by omega
  have h1 := im_rel hn h
  rw [show p - q = -(q - p) by ring, sn_neg] at h1
  have h9' : (9 : ℤ) ∣ n := by exact_mod_cast h9
  rcases hpq.eq_or_lt with h2 | h2 <;> rcases hqs.eq_or_lt with h4 | h4
  · omega
  · right
    rw [h2, sub_self] at h1
    have : sn n 0 = 0 := by simp [sn]
    rw [this] at h1
    exact int_mul_pos_zero (sn_pos (by omega) (by omega)) (x := sn n (s - q)) (by linarith)
  · left
    rw [h4, sub_self] at h1
    have : sn n 0 = 0 := by simp [sn]
    rw [this] at h1
    rw [← h4] at h1
    exact int_mul_pos_zero (sn_pos (by omega) (by omega)) (x := sn n (q - p)) (by linarith)
  · rcases two_term n (a := -a) (b := c) (p := q - p) (q := s - q) (by omega) (by omega) (by omega)
      (by push_cast; linarith) with h5 | h5 | h5 | h5
    · left; omega
    · omega
    · omega
    · omega

theorem missing {n : ℕ} {p q s : ℤ} {d : ℕ}
    (two : ∀ x : ℤ, (d : ℤ) ∣ 2 * x → (d : ℤ) ∣ x) (tt : ∀ x : ℤ, (d : ℤ) ∣ 3 * x → (d : ℤ) ∣ x)
    (hdn' : (d : ℤ) ∣ p + q + s) (hnd : ¬ ((d : ℤ) ∣ p ∧ (d : ℤ) ∣ q ∧ (d : ℤ) ∣ s)) : ∃ u0 : ℤ,
      ¬ (d : ℤ) ∣ p - u0 ∧ ¬ (d : ℤ) ∣ -p - u0 ∧ ¬ (d : ℤ) ∣ q - u0 ∧ ¬ (d : ℤ) ∣ -q - u0 ∧
      ¬ (d : ℤ) ∣ s - u0 ∧ ¬ (d : ℤ) ∣ -s - u0 := by
  -- x not divisible, y = -x or 0 modulo d
  have gen : ∀ x y : ℤ, ¬ (d : ℤ) ∣ x → ((d : ℤ) ∣ y ∨ (d : ℤ) ∣ y - x ∨ (d : ℤ) ∣ y + x) →
      ¬ (d : ℤ) ∣ y - 2 * x ∧ ¬ (d : ℤ) ∣ -y - 2 * x := by
    intro x y hx hy
    have hx2 : ¬ (d : ℤ) ∣ 2 * x := fun h => hx (two x h)
    have hx3 : ¬ (d : ℤ) ∣ 3 * x := fun h => hx (tt x h)
    rcases hy with hy | hy | hy
    · exact ⟨fun h => hx2 (by exact dv (dvd_sub hy h) (by ring)),
        fun h => hx2 (by exact dv (dvd_neg.2 (dvd_add hy h)) (by ring))⟩
    · exact ⟨fun h => hx (by exact dv (dvd_sub hy h) (by ring)),
        fun h => hx3 (by exact dv (dvd_neg.2 (dvd_add hy h)) (by ring))⟩
    · exact ⟨fun h => hx3 (by exact dv (dvd_sub hy h) (by ring)),
        fun h => hx (by exact dv (dvd_neg.2 (dvd_add hy h)) (by ring))⟩
  have self : ∀ x : ℤ, (d : ℤ) ∣ x - x := fun x => by simp
  by_cases h1 : (d : ℤ) ∣ p
  · have h12 : (d : ℤ) ∣ s + q := by exact dv (dvd_sub hdn' h1) (by ring)
    have h2 : ¬ (d : ℤ) ∣ q := fun h2 => hnd ⟨h1, h2, by exact dv (dvd_sub h12 h2) (by ring)⟩
    have a1 := gen q p h2 (Or.inl h1)
    have a2 := gen q q h2 (Or.inr (Or.inl (self q)))
    have a3 := gen q s h2 (Or.inr (Or.inr h12))
    exact ⟨2 * q, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2⟩
  by_cases h2 : (d : ℤ) ∣ q
  · have h12 : (d : ℤ) ∣ s + p := by exact dv (dvd_sub hdn' h2) (by ring)
    have a1 := gen p p h1 (Or.inr (Or.inl (self p)))
    have a2 := gen p q h1 (Or.inl h2)
    have a3 := gen p s h1 (Or.inr (Or.inr h12))
    exact ⟨2 * p, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2⟩
  by_cases h3 : (d : ℤ) ∣ s
  · have h12 : (d : ℤ) ∣ q + p := by exact dv (dvd_sub hdn' h3) (by ring)
    have a1 := gen p p h1 (Or.inr (Or.inl (self p)))
    have a2 := gen p q h1 (Or.inr (Or.inr h12))
    have a3 := gen p s h1 (Or.inl h3)
    exact ⟨2 * p, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2⟩
  · exact ⟨0, by simpa using ⟨h1, h2, h3⟩⟩

theorem perms {n : ℕ} (ho : n % 2 = 1) (h9 : 9 ∣ n) {a b c p q s : ℤ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hsum : p + q + s = n) (g1 : ¬ (3 : ℤ) ∣ p) (g2 : ¬ (3 : ℤ) ∣ q) (g3 : ¬ (3 : ℤ) ∣ s)
    (kp : (a : ℂ) * ee n p + b * ee n q + c * ee n s = 0) : a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases le_total p q with o1 | o1 <;> rcases le_total q s with o2 | o2 <;> rcases le_total p s with o3 | o3
  · have := mid ho h9 hp o1 o2 (by omega) g2 (a := a) (b := b) (c := c) kp; omega
  · have := mid ho h9 hp o1 o2 (by omega) g2 (a := a) (b := b) (c := c) kp; omega
  · have := mid ho h9 hp o3 o2 (by omega) g3 (a := a) (b := c) (c := b) (by linear_combination kp); omega
  · have := mid ho h9 hs o3 o1 (by omega) g1 (a := c) (b := a) (c := b) (by linear_combination kp); omega
  · have := mid ho h9 hq o1 o3 (by omega) g1 (a := b) (b := a) (c := c) (by linear_combination kp); omega
  · have := mid ho h9 hq o2 o3 (by omega) g3 (a := b) (b := c) (c := a) (by linear_combination kp); omega
  · have := mid ho h9 hs o2 o1 (by omega) g2 (a := c) (b := b) (c := a) (by linear_combination kp); omega
  · have := mid ho h9 hs o2 o1 (by omega) g2 (a := c) (b := b) (c := a) (by linear_combination kp); omega

theorem three_step {n : ℕ} (ho : n % 2 = 1) {a b c p q s : ℤ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hsum : p + q + s = n) (h : a * sn n p + b * sn n q + c * sn n s = 0) {d : ℕ} (hdp : d.Prime)
    (hdn : d ∣ n) (H : 9 ∣ n ∧ d = 3 ∨ 5 ≤ d) (hnd : ¬ ((d : ℤ) ∣ p ∧ (d : ℤ) ∣ q ∧ (d : ℤ) ∣ s)) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  have hn : 0 < n := by omega
  have hP := Nat.prime_iff_prime_int.1 hdp
  have hd3 : 3 ≤ d := by omega
  have hdn' : (d : ℤ) ∣ p + q + s := by rw [hsum]; exact_mod_cast hdn
  have two : ∀ x : ℤ, (d : ℤ) ∣ 2 * x → (d : ℤ) ∣ x := by
    intro x hx
    rcases hP.dvd_or_dvd hx with h' | h'
    · have := Int.le_of_dvd (by norm_num) h'; omega
    · exact h'
  have three : 5 ≤ d → ∀ x : ℤ, (d : ℤ) ∣ 3 * x → (d : ℤ) ∣ x := by
    intro h5 x hx
    rcases hP.dvd_or_dvd hx with h' | h'
    · have := Int.le_of_dvd (by norm_num) h'; omega
    · exact h'
  have key := sep6 hn h hdp.one_lt (Dvd.dvd.mul_left hdn 2)
    (by
      rcases H with ⟨h9, rfl⟩ | h5
      · left; intro r hr hr3
        rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 hr3]; omega
      · exact Or.inr ⟨hdp, missing (n := n) two (three h5) hdn' hnd⟩)
  have snz : ∀ {x y : ℤ}, 0 < y → y < n → (x : ℂ) * ee n y - x * ee n (-y) = 0 → x = 0 := by
    intro x y h0 h1 h2
    rw [← mul_sub, ee_sub hn] at h2
    have h3 : (x : ℂ) * (sn n y : ℂ) = 0 := by
      have : (2 * Complex.I) * ((x : ℂ) * (sn n y : ℂ)) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left (by simp)
    exact int_mul_pos_zero (sn_pos h0 h1) (by exact_mod_cast h3)
  have k0 := key 0
  simp only [sub_zero, dvd_neg] at k0
  have enz : ∀ {x y : ℤ}, (x : ℂ) * ee n y = 0 → x = 0 := by
    intro x y hx
    rcases mul_eq_zero.1 hx with h' | h'
    · exact_mod_cast h'
    · exact absurd h' (ee_ne _ _)
  by_cases h1 : (d : ℤ) ∣ p
  · have h2 : ¬ (d : ℤ) ∣ q := fun h2 => hnd ⟨h1, h2, by
      exact dv (dvd_sub (dvd_sub hdn' h1) h2) (by ring)⟩
    have h3 : ¬ (d : ℤ) ∣ s := fun h3 => h2 (by exact dv (dvd_sub (dvd_sub hdn' h1) h3) (by ring))
    simp only [h1, h2, h3, if_true, if_false, add_zero, sub_zero] at k0
    left; exact snz hp (by omega) k0
  by_cases h2 : (d : ℤ) ∣ q
  · have h3 : ¬ (d : ℤ) ∣ s := fun h3 => h1 (by exact dv (dvd_sub (dvd_sub hdn' h2) h3) (by ring))
    simp only [h1, h2, h3, if_true, if_false, add_zero, sub_zero, zero_add] at k0
    right; left; exact snz hq (by omega) k0
  by_cases h3 : (d : ℤ) ∣ s
  · simp only [h1, h2, h3, if_true, if_false, add_zero, sub_zero, zero_add] at k0
    right; right; exact snz hs (by omega) k0
  have self : ∀ x : ℤ, (d : ℤ) ∣ x - x := fun x => by simp
  have nself : ∀ x : ℤ, ¬ (d : ℤ) ∣ x → ¬ (d : ℤ) ∣ -x - x := by
    intro x hx h'; apply hx; apply two; exact dv (dvd_neg.2 h') (by ring)
  have npq : ¬ (d : ℤ) ∣ -q - p := fun h' => h3 (by exact dv (dvd_add hdn' h') (by ring))
  have nqp : ¬ (d : ℤ) ∣ -p - q := fun h' => h3 (by exact dv (dvd_add hdn' h') (by ring))
  have nps : ¬ (d : ℤ) ∣ -s - p := fun h' => h2 (by exact dv (dvd_add hdn' h') (by ring))
  have nsp : ¬ (d : ℤ) ∣ -p - s := fun h' => h2 (by exact dv (dvd_add hdn' h') (by ring))
  have nqs : ¬ (d : ℤ) ∣ -s - q := fun h' => h1 (by exact dv (dvd_add hdn' h') (by ring))
  have nsq : ¬ (d : ℤ) ∣ -q - s := fun h' => h1 (by exact dv (dvd_add hdn' h') (by ring))
  have kp := key p
  have kq := key q
  have ks := key s
  simp only [self, nself p h1, npq, nps, if_true, if_false, sub_zero] at kp
  simp only [self, nself q h2, nqp, nqs, if_true, if_false, sub_zero] at kq
  simp only [self, nself s h3, nsp, nsq, if_true, if_false, sub_zero] at ks
  by_cases u1 : (d : ℤ) ∣ q - p <;> by_cases u2 : (d : ℤ) ∣ s - p
  · simp only [u1, u2, if_true] at kp
    have h3p : (d : ℤ) ∣ 3 * p := by exact dv (dvd_sub (dvd_sub hdn' u1) u2) (by ring)
    have h53 : 9 ∣ n ∧ d = 3 := by
      rcases H with H | H
      · exact H
      · exact absurd (three H p h3p) h1
    obtain ⟨h9, rfl⟩ := h53
    have g1 : ¬ (3 : ℤ) ∣ p := by exact_mod_cast h1
    have g2 : ¬ (3 : ℤ) ∣ q := by exact_mod_cast h2
    have g3 : ¬ (3 : ℤ) ∣ s := by exact_mod_cast h3
    exact perms ho h9 hp hq hs hsum g1 g2 g3 kp
  · have u3 : ¬ (d : ℤ) ∣ q - s := fun h' => u2 (by exact dv (dvd_sub u1 h') (by ring))
    have u4 : ¬ (d : ℤ) ∣ p - s := fun h' => u2 (by exact dv (dvd_neg.2 h') (by ring))
    simp only [u3, u4, if_false, zero_add] at ks
    right; right; exact enz ks
  · have u3 : ¬ (d : ℤ) ∣ s - q := fun h' => u1 (by exact dv (dvd_sub u2 h') (by ring))
    have u4 : ¬ (d : ℤ) ∣ p - q := fun h' => u1 (by exact dv (dvd_neg.2 h') (by ring))
    simp only [u3, u4, if_false, zero_add, add_zero] at kq
    right; left; exact enz kq
  · simp only [u1, u2, if_false, add_zero] at kp
    left; exact enz kp

theorem three_term (n : ℕ) : ∀ {a b c p q s : ℤ}, 0 < p → 0 < q → 0 < s → p + q + s = n →
    a * sn n p + b * sn n q + c * sn n s = 0 →
    a = 0 ∨ b = 0 ∨ c = 0 ∨ (p = q ∧ q = s ∧ a + b + c = 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c p q s hp hq hs hsum h
  have hn : 0 < n := by omega
  have desc : ∀ l : ℕ, 1 < l → l ∣ n → (l : ℤ) ∣ p → (l : ℤ) ∣ q → (l : ℤ) ∣ s →
      a = 0 ∨ b = 0 ∨ c = 0 ∨ (p = q ∧ q = s ∧ a + b + c = 0) := by
    intro l hl hln h1 h2 h3
    obtain ⟨m, rfl⟩ := hln
    obtain ⟨p', rfl⟩ := h1
    obtain ⟨q', rfl⟩ := h2
    obtain ⟨s', rfl⟩ := h3
    have hl0 : (0 : ℤ) < l := by omega
    rw [sn_mul (by omega), sn_mul (by omega), sn_mul (by omega)] at h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hn
      · exact h0
    rcases ih m (by nlinarith) (pos_of_mul_pos_right hp hl0.le) (pos_of_mul_pos_right hq hl0.le)
      (pos_of_mul_pos_right hs hl0.le)
      (by push_cast at hsum; exact mul_left_cancel₀ hl0.ne' (by linarith)) h with h | h | h | ⟨h, h', h''⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h], by rw [h'], h''⟩))
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have k0 := sep6 hn h (d := 2) (by norm_num) (by omega) (Or.inl fun r hr hr2 => by
      rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 hr2]; omega) 0
    simp only [sub_zero, dvd_neg, Nat.cast_ofNat] at k0
    have snz : ∀ {x y : ℤ}, 0 < y → y < n → (x : ℂ) * ee n y - x * ee n (-y) = 0 → x = 0 := by
      intro x y h0 h1 h2
      rw [← mul_sub, ee_sub hn] at h2
      have h3 : (x : ℂ) * (sn n y : ℂ) = 0 := by
        have : (2 * Complex.I) * ((x : ℂ) * (sn n y : ℂ)) = 0 := by linear_combination h2
        exact (mul_eq_zero.1 this).resolve_left (by simp)
      exact int_mul_pos_zero (sn_pos h0 h1) (by exact_mod_cast h3)
    by_cases h1 : (2 : ℤ) ∣ p <;> by_cases h2 : (2 : ℤ) ∣ q
    · exact desc 2 (by norm_num) (by omega) (by exact_mod_cast h1) (by exact_mod_cast h2) (by push_cast; omega)
    · have h3 : ¬ (2 : ℤ) ∣ s := by omega
      simp only [h1, h2, h3, if_true, if_false, add_zero, sub_zero] at k0
      left; exact snz hp (by omega) k0
    · have h3 : ¬ (2 : ℤ) ∣ s := by omega
      simp only [h1, h2, h3, if_true, if_false, add_zero, sub_zero, zero_add] at k0
      right; left; exact snz hq (by omega) k0
    · have h3 : (2 : ℤ) ∣ s := by omega
      simp only [h1, h2, h3, if_true, if_false, add_zero, sub_zero, zero_add] at k0
      right; right; left; exact snz hs (by omega) k0
  · have stp : ∀ d : ℕ, d.Prime → d ∣ n → (9 ∣ n ∧ d = 3 ∨ 5 ≤ d) →
        a = 0 ∨ b = 0 ∨ c = 0 ∨ (p = q ∧ q = s ∧ a + b + c = 0) := by
      intro d hd hdn H
      by_cases hall : (d : ℤ) ∣ p ∧ (d : ℤ) ∣ q ∧ (d : ℤ) ∣ s
      · exact desc d hd.one_lt hdn hall.1 hall.2.1 hall.2.2
      · have := three_step ho hp hq hs hsum h hd hdn H hall; tauto
    by_cases h5 : ∃ l : ℕ, l.Prime ∧ 5 ≤ l ∧ l ∣ n
    · obtain ⟨l, hl, hl5, hln⟩ := h5
      exact stp l hl hln (Or.inr hl5)
    by_cases h9 : 9 ∣ n
    · exact stp 3 Nat.prime_three (by omega) (Or.inl ⟨h9, rfl⟩)
    have h6 := dvd_six hn (by omega) h9 (fun l hl hl5 hln => h5 ⟨l, hl, hl5, hln⟩)
    have hn3 : n = 3 := by
      have := Nat.le_of_dvd (by norm_num) h6
      interval_cases n <;> omega
    subst hn3
    have e1 : p = 1 := by omega
    have e2 : q = 1 := by omega
    have e3 : s = 1 := by omega
    subst e1 e2 e3
    right; right; right
    refine ⟨rfl, rfl, ?_⟩
    exact int_mul_pos_zero (sn_pos (n := 3) (x := 1) (by norm_num) (by norm_num)) (by push_cast; linarith)

theorem classify {n : ℕ} {a b c p q s : ℤ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hsum : p + q + s = n)
    (h : a * sn n p + b * sn n q + c * sn n s = 0) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ q = s ∧ b = -c) ∨ (b = 0 ∧ p = s ∧ a = -c) ∨ (c = 0 ∧ p = q ∧ a = -b) ∨
    (p = q ∧ q = s ∧ a + b + c = 0) ∨
    (6 ∣ n ∧ ((a = 0 ∧ b ≠ 0 ∧ (b = -2 * c ∨ c = -2 * b)) ∨ (b = 0 ∧ a ≠ 0 ∧ (a = -2 * c ∨ c = -2 * a)) ∨
      (c = 0 ∧ a ≠ 0 ∧ (a = -2 * b ∨ b = -2 * a)))) := by
  have two := fun (x y u v : ℤ) (hu : 0 < u) (hv : 0 < v) (huv : u + v < n)
    (h : x * sn n u + y * sn n v = 0) => two_term n hu hv huv h
  rcases three_term n hp hq hs hsum h with h1 | h1 | h1 | h1
  · rcases two b c q s hq hs (by omega) (by rw [h1] at h; push_cast at h; linarith) with h2 | h2 | h2 | h2 <;>
      omega
  · rcases two a c p s hp hs (by omega) (by rw [h1] at h; push_cast at h; linarith) with h2 | h2 | h2 | h2 <;>
      omega
  · rcases two a b p q hp hq (by omega) (by rw [h1] at h; push_cast at h; linarith) with h2 | h2 | h2 | h2 <;>
      omega
  · omega
end pB

section pC
open Set Filter Topology

noncomputable def th (n : ℕ) (d : ℤ) : ℝ := Real.pi * (2 * d + 1) / (2 * n)
noncomputable def ff (n : ℕ) (d : ℤ) (z : ℂ) : ℝ := z.im * Real.cos (th n d) - z.re * Real.sin (th n d)
noncomputable def gg (n : ℕ) (d : ℤ) (z : ℂ) : ℝ := z.re * Real.cos (th n d) + z.im * Real.sin (th n d)
noncomputable def hh (n : ℕ) : ℝ := Real.cos (Real.pi / (2 * n))
noncomputable def ss (n : ℕ) : ℝ := Real.sin (Real.pi / (2 * n))

theorem ff_add (n d z w) : ff n d (z + w) = ff n d z + ff n d w := by simp [ff]; ring
theorem gg_add (n d z w) : gg n d (z + w) = gg n d z + gg n d w := by simp [gg]; ring
theorem ff_sub (n d z w) : ff n d (z - w) = ff n d z - ff n d w := by simp [ff]; ring
theorem gg_sub (n d z w) : gg n d (z - w) = gg n d z - gg n d w := by simp [gg]; ring
theorem ff_smul (n d) (t : ℝ) (z) : ff n d (t • z) = t * ff n d z := by simp [ff]; ring
theorem gg_smul (n d) (t : ℝ) (z) : gg n d (t • z) = t * gg n d z := by simp [gg]; ring
theorem ff_mul (n d) (t : ℝ) (z) : ff n d ((t : ℂ) * z) = t * ff n d z := by
  rw [← ff_smul, Complex.real_smul]
theorem gg_mul (n d) (t : ℝ) (z) : gg n d ((t : ℂ) * z) = t * gg n d z := by
  rw [← gg_smul, Complex.real_smul]

theorem fg_ext (n d) {z w : ℂ} (h1 : ff n d z = ff n d w) (h2 : gg n d z = gg n d w) : z = w := by
  simp only [ff, gg] at h1 h2
  have := Real.sin_sq_add_cos_sq (th n d)
  apply Complex.ext
  · linear_combination Real.cos (th n d) * h2 - Real.sin (th n d) * h1 - (z.re - w.re) * this
  · linear_combination Real.sin (th n d) * h2 + Real.cos (th n d) * h1 - (z.im - w.im) * this

theorem fg_sq (n d) (z : ℂ) : ff n d z ^ 2 + gg n d z ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simp only [ff, gg]
  linear_combination (z.re ^ 2 + z.im ^ 2) * Real.sin_sq_add_cos_sq (th n d)

/-- rotate from direction d to direction e -/
theorem ff_rot (n d e z) : ff n e z = ff n d z * Real.cos (th n e - th n d) - gg n d z * Real.sin (th n e - th n d) := by
  simp only [ff, gg, Real.cos_sub, Real.sin_sub]
  linear_combination -(z.im * Real.cos (th n e) - z.re * Real.sin (th n e)) * Real.sin_sq_add_cos_sq (th n d)

theorem gg_rot (n d e z) : gg n e z = gg n d z * Real.cos (th n e - th n d) + ff n d z * Real.sin (th n e - th n d) := by
  simp only [ff, gg, Real.cos_sub, Real.sin_sub]
  linear_combination -(z.re * Real.cos (th n e) + z.im * Real.sin (th n e)) * Real.sin_sq_add_cos_sq (th n d)

theorem three_lines (n a b c z) : ff n a z * Real.sin (th n c - th n b) - ff n b z * Real.sin (th n c - th n a)
    + ff n c z * Real.sin (th n b - th n a) = 0 := by
  simp only [ff, Real.sin_sub]; ring

theorem gg_two (n a b m z) : gg n m z * Real.sin (th n b - th n a) =
    ff n a z * Real.cos (th n m - th n b) - ff n b z * Real.cos (th n m - th n a) := by
  have e := Real.sin_sq_add_cos_sq (th n m)
  simp only [ff, gg, Real.sin_sub, Real.cos_sub]
  ring

theorem th_sub {n : ℕ} (hn : 0 < n) (a b : ℤ) : th n a - th n b = Real.pi * ((a - b : ℤ) : ℝ) / n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [th, th]; push_cast; field_simp; ring

theorem vx {n : ℕ} (hn : 0 < n) (j : ℕ) : vertex n j = ⟨Real.cos (Real.pi * j / n), Real.sin (Real.pi * j / n)⟩ := by
  have : vertex n j = (Real.cos (Real.pi * j / n) : ℂ) + (Real.sin (Real.pi * j / n) : ℂ) * Complex.I := by
    rw [vertex, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1; push_cast; ring
  rw [this]; apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

theorem gg_vx {n : ℕ} (hn : 0 < n) (d : ℤ) (j : ℕ) :
    gg n d (vertex n j) = Real.cos (Real.pi * ((2 * (j - d) - 1 : ℤ) : ℝ) / ((2 * n : ℕ) : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [vx hn, gg]
  rw [← Real.cos_sub]; congr 1; rw [th]; push_cast; field_simp; ring

theorem ff_vx {n : ℕ} (hn : 0 < n) (d : ℤ) (j : ℕ) :
    ff n d (vertex n j) = Real.sin (Real.pi * ((2 * (j - d) - 1 : ℤ) : ℝ) / ((2 * n : ℕ) : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [vx hn, ff]
  rw [← Real.sin_sub]; congr 1; rw [th]; push_cast; field_simp; ring

theorem cosbd {N : ℕ} (hN : 0 < N) {m a : ℤ} (ha : 0 ≤ a) (h1 : a ≤ m % (2 * N)) (h2 : m % (2 * N) ≤ 2 * N - a) :
    Real.cos (Real.pi * m / N) ≤ Real.cos (Real.pi * a / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  set r := m % (2 * (N : ℤ)) with hr
  have e : Real.pi * m / N = Real.pi * r / N + ((m / (2 * N) : ℤ) : ℝ) * (2 * Real.pi) := by
    have h3 : (m : ℝ) = r + 2 * N * ((m / (2 * N) : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv m (2 * N)
      rw [hr]; exact_mod_cast this.symm
    conv_lhs => rw [h3]
    field_simp
  rw [e, Real.cos_add_int_mul_two_pi]
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have h1' : (a : ℝ) ≤ r := by exact_mod_cast h1
  have h2' : (r : ℝ) ≤ 2 * N - a := by exact_mod_cast h2
  rcases le_total (r : ℤ) N with h3 | h3
  · have h3' : (r : ℝ) ≤ N := by exact_mod_cast h3
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hN']; nlinarith
    · gcongr
  · have h3' : (N : ℝ) ≤ r := by exact_mod_cast h3
    have : Real.cos (Real.pi * r / N) = Real.cos (Real.pi * (2 * N - r) / N) := by
      rw [← Real.cos_two_pi_sub]; congr 1; field_simp
    rw [this]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hN']; nlinarith
    · gcongr; linarith

theorem hs_facts {n : ℕ} (hn : 3 ≤ n) : 0 < ss n ∧ 0 < hh n ∧ 3 / 4 ≤ hh n ^ 2 ∧ ss n ^ 2 + hh n ^ 2 = 1 ∧
    Real.sin (Real.pi / n) = 2 * ss n * hh n ∧ Real.cos (Real.pi / n) = 2 * hh n ^ 2 - 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have e : Real.pi / n = 2 * (Real.pi / (2 * n)) := by field_simp
  have h0 : 0 < Real.pi / (2 * n) := by positivity
  have h6 : Real.pi / (2 * n) ≤ Real.pi / 6 := by gcongr; linarith
  have h1 : Real.sqrt 3 / 2 ≤ hh n := by
    rw [hh, ← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h6
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h32 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith), by linarith, by nlinarith,
    Real.sin_sq_add_cos_sq _, ?_, ?_⟩
  · rw [e, Real.sin_two_mul]; rfl
  · rw [e, Real.cos_two_mul]; rfl

theorem gg_vx_le {n : ℕ} (hn : 0 < n) (d : ℤ) (j : ℕ) : gg n d (vertex n j) ≤ hh n := by
  rw [gg_vx hn]
  have q1 := Int.emod_emod_of_dvd (2 * ((j : ℤ) - d) - 1) (show (2 : ℤ) ∣ 2 * ((2 * n : ℕ) : ℤ) from Dvd.intro _ rfl)
  have q2 := Int.emod_nonneg (2 * ((j : ℤ) - d) - 1) (show (2 * ((2 * n : ℕ) : ℤ)) ≠ 0 by omega)
  have q3 := Int.emod_lt_of_pos (2 * ((j : ℤ) - d) - 1) (show 0 < (2 * ((2 * n : ℕ) : ℤ)) by omega)
  have := cosbd (N := 2 * n) (by omega) (m := 2 * (j - d) - 1) (a := 1) (by norm_num) (by omega)
    (by omega)
  refine this.trans (le_of_eq ?_)
  rw [hh]; push_cast; rw [mul_one]

def Pn (n : ℕ) : Set ℂ := {z | ∀ d ∈ Finset.range (2 * n), gg n (d : ℤ) z < hh n}

theorem gg_cont (n d) : Continuous (gg n d) := by unfold gg; fun_prop
theorem ff_cont (n d) : Continuous (ff n d) := by unfold ff; fun_prop

theorem Pn_open (n : ℕ) : IsOpen (Pn n) := by
  have : Pn n = ⋂ d ∈ Finset.range (2 * n), {z | gg n (d : ℤ) z < hh n} := by ext z; simp [Pn]
  rw [this]
  exact isOpen_biInter_finset fun d _ => isOpen_lt (gg_cont n d) continuous_const

theorem Pn_convex (n : ℕ) : Convex ℝ (Pn n) := by
  intro z hz w hw a b ha hb hab d hd
  rw [gg_add, gg_smul, gg_smul]
  have h1 := hz d hd
  have h2 := hw d hd
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this; linarith
  · have : hh n = a * hh n + b * hh n := by rw [← add_mul, hab, one_mul]
    rw [this]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha) (mul_le_mul_of_nonneg_left h2.le hb)

theorem hull_le {n : ℕ} (hn : 0 < n) (d : ℤ) {z : ℂ} (hz : z ∈ convexHull ℝ (range (vertex n))) :
    gg n d z ≤ hh n := by
  have hc : Convex ℝ {z | gg n d z ≤ hh n} := by
    intro z hz w hw a b ha hb hab
    simp only [mem_setOf_eq] at *
    rw [gg_add, gg_smul, gg_smul]
    have : hh n = a * hh n + b * hh n := by rw [← add_mul, hab, one_mul]
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hw hb)
  refine convexHull_min ?_ hc hz
  rintro _ ⟨j, rfl⟩
  exact gg_vx_le hn d j

theorem poly_lt {n : ℕ} (hn : 0 < n) (d : ℤ) {z : ℂ} (hz : z ∈ polygon n) : gg n d z < hh n := by
  let v : ℂ := ⟨Real.cos (th n d), Real.sin (th n d)⟩
  have hv : gg n d v = 1 := by
    simp only [gg, v]; linear_combination Real.sin_sq_add_cos_sq (th n d)
  have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ polygon n :=
    hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by rw [zero_smul, add_zero]; exact hz))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 := hull_le hn d (interior_subset (hb (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)))
  rw [gg_add, gg_smul, hv] at h2
  linarith

theorem Pn_hull {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : z ∈ Pn n) : z ∈ convexHull ℝ (range (vertex n)) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpi := Real.pi_pos
  obtain ⟨-, hh0, -, -, -, -⟩ := hs_facts hn
  have hv : ∀ j, vertex n j ∈ convexHull ℝ (range (vertex n)) := fun j => subset_convexHull _ _ ⟨j, rfl⟩
  have hC := convex_convexHull ℝ (range (vertex n))
  have zero : (0 : ℂ) ∈ convexHull ℝ (range (vertex n)) := by
    have := hC (hv 0) (hv n) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    rw [vx hn0, vx hn0]
    have : Real.pi * n / n = Real.pi := by field_simp
    rw [this]
    apply Complex.ext <;> simp
  obtain ⟨α, h0, h2, hα⟩ : ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧
      z = ⟨‖z‖ * Real.cos α, ‖z‖ * Real.sin α⟩ := by
    have hre := Complex.norm_mul_cos_arg z
    have him := Complex.norm_mul_sin_arg z
    have l1 := Complex.neg_pi_lt_arg z
    have l2 := Complex.arg_le_pi z
    rcases le_or_gt 0 z.arg with h | h
    · exact ⟨z.arg, h, by linarith, by rw [hre, him]⟩
    · refine ⟨z.arg + 2 * Real.pi, by linarith, by linarith, ?_⟩
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hre, him]
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg _
  set j := ⌊α * n / Real.pi⌋₊ with hj
  have j1 : (j : ℝ) ≤ α * n / Real.pi := Nat.floor_le (by positivity)
  have j2 : α * n / Real.pi < j + 1 := Nat.lt_floor_add_one _
  have j3 : j < 2 * n := by
    have : (j : ℝ) < 2 * n := by
      refine j1.trans_lt ?_
      rw [div_lt_iff₀ hpi]; nlinarith
    exact_mod_cast this
  rw [le_div_iff₀ hpi] at j1
  rw [div_lt_iff₀ hpi] at j2
  set A := Real.pi * j / n with hA
  set B := Real.pi * ((j + 1 : ℕ) : ℝ) / n with hB
  have hAB : B - A = Real.pi / n := by rw [hA, hB]; push_cast; ring
  have a1 : A ≤ α := by rw [hA, div_le_iff₀ hn']; linarith
  have a2 : α < B := by rw [hB, lt_div_iff₀ hn']; push_cast; linarith
  have hnpi : Real.pi / n ≤ Real.pi := div_le_self hpi.le (by exact_mod_cast hn0)
  have hsn : 0 < Real.sin (B - A) := by
    rw [hAB]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    exact div_lt_self hpi (by exact_mod_cast (by omega : 1 < n))
  set x := r * Real.sin (B - α) / Real.sin (B - A) with hx
  set y := r * Real.sin (α - A) / Real.sin (B - A) with hy
  have x0 : 0 ≤ x := div_nonneg (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hsn.le
  have y0 : 0 ≤ y := div_nonneg (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hsn.le
  have hzz : z = x • vertex n j + y • vertex n (j + 1) := by
    rw [hα, vx hn0, vx hn0]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hx, hy]; field_simp
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [hx, hy]; field_simp
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have g1 : gg n j (vertex n j) = hh n := by
    rw [gg_vx hn0, hh, ← Real.cos_neg]; congr 1; push_cast; ring
  have g2 : gg n j (vertex n (j + 1)) = hh n := by
    rw [gg_vx hn0, hh]; congr 1; push_cast; ring
  have h5 : x + y < 1 := by
    have h6 := hz j (Finset.mem_range.2 j3)
    rw [hzz, gg_add, gg_smul, gg_smul, g1, g2] at h6
    by_contra h7
    nlinarith [not_lt.1 h7]
  rcases (add_nonneg x0 y0).eq_or_lt with h6 | h6
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hzz, hx0, hy0]; simpa using zero
  · have h7 := hC (hv j) (hv (j + 1)) (a := x / (x + y)) (b := y / (x + y)) (by positivity) (by positivity)
      (by field_simp)
    have h8 := hC.smul_mem_of_zero_mem zero h7 (t := x + y) ⟨h6.le, h5.le⟩
    convert h8 using 1
    rw [hzz, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h6.ne', mul_div_cancel₀ _ h6.ne']

theorem poly_eq {n : ℕ} (hn : 3 ≤ n) : polygon n = Pn n := by
  apply Subset.antisymm
  · intro z hz d _
    exact poly_lt (by omega) d hz
  · exact interior_maximal (fun z hz => Pn_hull hn hz) (Pn_open n)

theorem ff_shift {n : ℕ} (hn : 0 < n) (d : ℤ) (z : ℂ) : ff n (d + n) z = - ff n d z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : th n (d + n) = th n d + Real.pi := by rw [th, th]; push_cast; field_simp; ring
  rw [ff, ff, this, Real.cos_add_pi, Real.sin_add_pi]; ring
theorem gg_shift {n : ℕ} (hn : 0 < n) (d : ℤ) (z : ℂ) : gg n (d + n) z = - gg n d z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : th n (d + n) = th n d + Real.pi := by rw [th, th]; push_cast; field_simp; ring
  rw [gg, gg, this, Real.cos_add_pi, Real.sin_add_pi]; ring

theorem side_fg {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (j t : ℕ) :
    ff n j (sidePoint n k j t) = ss n / k * (2 * t - k) ∧ gg n j (sidePoint n k j t) = hh n := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have f1 : ff n j (vertex n j) = - ss n := by
    rw [ff_vx hn, ss, ← Real.sin_neg]; congr 1; push_cast; ring
  have f2 : ff n j (vertex n (j + 1)) = ss n := by
    rw [ff_vx hn, ss]; congr 1; push_cast; ring
  have g1 : gg n j (vertex n j) = hh n := by
    rw [gg_vx hn, hh, ← Real.cos_neg]; congr 1; push_cast; ring
  have g2 : gg n j (vertex n (j + 1)) = hh n := by
    rw [gg_vx hn, hh]; congr 1; push_cast; ring
  constructor
  · rw [sidePoint, ff_add, ff_mul, ff_sub, f1, f2]; field_simp; ring
  · rw [sidePoint, gg_add, gg_mul, gg_sub, g1, g2]; ring

theorem opp_fg {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (j : ℕ) {t : ℕ} (ht : t ≤ k) :
    ff n j (sidePoint n k (j + n) (k - t)) = ss n / k * (2 * t - k) ∧
    gg n j (sidePoint n k (j + n) (k - t)) = - hh n := by
  have h := side_fg hn hk (j + n) (k - t)
  push_cast [ht] at h
  rw [ff_shift hn, gg_shift hn] at h
  exact ⟨by linear_combination -h.1, by linear_combination -h.2⟩

theorem norm_dir {n k : ℕ} (hn : 0 < n) (c : ℝ) (z : ℂ) (j : ℕ) : ∀ t : ℕ, t ≤ k → ff n j z = c * (2 * t - k) →
    ∃ d < n, ∃ t' ≤ k, ff n (d : ℕ) z = c * (2 * t' - k) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro t ht h
  rcases lt_or_ge j n with h1 | h1
  · exact ⟨j, h1, t, ht, h⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    refine ih i (by omega) (k - t) (by omega) ?_
    push_cast [ht] at h ⊢
    rw [ff_shift hn] at h
    linear_combination -h

theorem chords_iff {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {z : ℂ} (hz : z ∈ Pn n) :
    z ∈ chords n k ↔ ∃ d < n, ∃ t ≤ k, ff n (d : ℕ) z = ss n / k * (2 * t - k) := by
  have hn0 : 0 < n := by omega
  obtain ⟨-, hh0, -⟩ := hs_facts hn
  constructor
  · rintro ⟨j, t, ht, h⟩
    rw [segment_eq_image'] at h
    obtain ⟨θ, -, rfl⟩ := h
    refine norm_dir hn0 _ _ j t ht ?_
    simp only [ff_add, ff_smul, ff_sub, (side_fg hn0 hk j t).1, (opp_fg hn0 hk j ht).1]; ring
  · rintro ⟨d, hd, t, ht, h⟩
    refine ⟨d, t, ht, ?_⟩
    rw [segment_eq_image']
    have h1 := hz d (Finset.mem_range.2 (by omega))
    have h2 := hz (d + n) (Finset.mem_range.2 (by omega))
    push_cast at h2
    rw [gg_shift hn0] at h2
    refine ⟨(hh n - gg n d z) / (2 * hh n), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · apply fg_ext n d
      · simp only [ff_add, ff_smul, ff_sub, (side_fg hn0 hk d t).1, (opp_fg hn0 hk d ht).1, h]; ring
      · simp only [gg_add, gg_smul, gg_sub, (side_fg hn0 hk d t).2, (opp_fg hn0 hk d ht).2]
        field_simp; ring

theorem small_mem {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 < hh n ^ 2) : z ∈ Pn n := by
  intro d _
  obtain ⟨-, hh0, -⟩ := hs_facts hn
  have := fg_sq n d z
  nlinarith [sq_nonneg (ff n d z)]

/-- cosines at multiples of `pi/n` -/
theorem cos_cases {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    |Real.cos (Real.pi * j / n)| ≤ Real.cos (Real.pi / n) ∨
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ Real.cos (Real.pi * j / n) = e ∧
      Real.cos (Real.pi * ((j + 1 : ℤ) : ℝ) / n) = e * Real.cos (Real.pi / n) ∧
      Real.cos (Real.pi * ((j - 1 : ℤ) : ℝ) / n) = e * Real.cos (Real.pi / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  by_cases h : (n : ℤ) ∣ j
  · right
    obtain ⟨q, rfl⟩ := h
    refine ⟨Real.cos (q * Real.pi), ?_, ?_, ?_, ?_⟩
    · rw [Real.cos_int_mul_pi]
      rcases Int.even_or_odd q with h | h
      · left; exact h.neg_one_zpow
      · right; exact h.neg_one_zpow
    · congr 1; push_cast; field_simp
    · have : Real.pi * ((n * q + 1 : ℤ) : ℝ) / n = q * Real.pi + Real.pi / n := by push_cast; field_simp
      rw [this, Real.cos_add, Real.sin_int_mul_pi]; ring
    · have : Real.pi * ((n * q - 1 : ℤ) : ℝ) / n = q * Real.pi - Real.pi / n := by push_cast; field_simp
      rw [this, Real.cos_sub, Real.sin_int_mul_pi]; ring
  · left
    have key : ∀ i : ℤ, ¬ (n : ℤ) ∣ i → Real.cos (Real.pi * i / n) ≤ Real.cos (Real.pi / n) := by
      intro i hi
      have h1 : i % (2 * n) ≠ 0 := fun h => hi ((Dvd.intro_left 2 rfl).trans (Int.dvd_of_emod_eq_zero h))
      have h2 := Int.emod_nonneg i (show (2 * n : ℤ) ≠ 0 by omega)
      have h3 := Int.emod_lt_of_pos i (show (0 : ℤ) < 2 * n by omega)
      have := cosbd (N := n) (by omega) (m := i) (a := 1) (by norm_num) (by omega) (by omega)
      simpa using this
    rw [abs_le]
    refine ⟨?_, key j h⟩
    have h1 := key (j + n) (by simpa using h)
    have : Real.pi * ((j + n : ℤ) : ℝ) / n = Real.pi * j / n + Real.pi := by push_cast; field_simp
    rw [this, Real.cos_add_pi] at h1
    linarith

theorem adj_mem {n : ℕ} (hn : 3 ≤ n) (D : ℤ) {z : ℂ} (h1 : |ff n D z| ≤ ss n) (h2 : |ff n (D + 1) z| ≤ ss n)
    (h3 : ¬ (ff n D z = ss n ∧ ff n (D + 1) z = - ss n)) (h4 : ¬ (ff n D z = - ss n ∧ ff n (D + 1) z = ss n)) :
    z ∈ Pn n := by
  intro m _
  have hn0 : 0 < n := by omega
  obtain ⟨s0, h0, h34, hsh, hsin, hcos⟩ := hs_facts hn
  have key := gg_two n D (D + 1) m z
  rw [th_sub hn0, th_sub hn0, th_sub hn0] at key
  have e1 : Real.pi * ((D + 1 - D : ℤ) : ℝ) / n = Real.pi / n := by push_cast; ring
  rw [e1, hsin] at key
  set u := ff n D z
  set w := ff n (D + 1) z
  rw [abs_le] at h1 h2
  have hC1 : Real.cos (Real.pi / n) < 1 := by rw [hcos]; nlinarith [mul_pos s0 s0]
  have hC0 : 0 < Real.cos (Real.pi / n) := by rw [hcos]; linarith
  suffices h : u * Real.cos (Real.pi * ((m - (D + 1) : ℤ) : ℝ) / n) - w * Real.cos (Real.pi * ((m - D : ℤ) : ℝ) / n)
      < ss n * (1 + Real.cos (Real.pi / n)) by
    rw [← key, hcos] at h
    have h5 : (2 * ss n * hh n) * gg n m z < (2 * ss n * hh n) * hh n := by nlinarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  set C := Real.cos (Real.pi / n)
  rcases cos_cases hn (m - (D + 1)) with c1 | ⟨e, he, c1, c2, -⟩
  · rcases cos_cases hn (m - D) with c3 | ⟨e, he, c3, -, c4⟩
    · rw [abs_le] at c1 c3
      set A := Real.cos (Real.pi * ((m - (D + 1) : ℤ) : ℝ) / n)
      set B := Real.cos (Real.pi * ((m - D : ℤ) : ℝ) / n)
      have a1 : u * A ≤ ss n * C := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul (abs_le.2 h1) (abs_le.2 c1) (abs_nonneg _) s0.le
      have a2 : -(w * B) ≤ ss n * C := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]; exact mul_le_mul (abs_le.2 h2) (abs_le.2 c3) (abs_nonneg _) s0.le
      nlinarith
    · rw [show m - D - 1 = m - (D + 1) by ring] at c4
      rw [c3, c4]
      rcases he with rfl | rfl
      · rcases h2.1.eq_or_lt with h5 | h5
        · have : u < ss n := lt_of_le_of_ne h1.2 fun h => h3 ⟨h, h5.symm⟩
          nlinarith
        · nlinarith
      · rcases h2.2.eq_or_lt with h5 | h5
        · have : - ss n < u := lt_of_le_of_ne h1.1 fun h => h4 ⟨h.symm, h5⟩
          nlinarith
        · nlinarith
  · rw [show m - (D + 1) + 1 = m - D by ring] at c2
    rw [c1, c2]
    rcases he with rfl | rfl
    · rcases h2.1.eq_or_lt with h5 | h5
      · have : u < ss n := lt_of_le_of_ne h1.2 fun h => h3 ⟨h, h5.symm⟩
        nlinarith
      · nlinarith
    · rcases h2.2.eq_or_lt with h5 | h5
      · have : - ss n < u := lt_of_le_of_ne h1.1 fun h => h4 ⟨h.symm, h5⟩
        nlinarith
      · nlinarith

theorem adj_not {n : ℕ} (hn : 3 ≤ n) (D : ℕ) (hD : D < n) {z : ℂ}
    (h : (ff n D z = ss n ∧ ff n (D + 1) z = - ss n) ∨ (ff n D z = - ss n ∧ ff n (D + 1) z = ss n)) :
    z ∉ Pn n := by
  intro hz
  have hn0 : 0 < n := by omega
  obtain ⟨s0, h0, h34, hsh, hsin, hcos⟩ := hs_facts hn
  have key := gg_two n D (D + 1) D z
  rw [th_sub hn0, th_sub hn0, th_sub hn0] at key
  have e1 : Real.pi * (((D : ℤ) + 1 - D : ℤ) : ℝ) / n = Real.pi / n := by push_cast; ring
  have e2 : Real.pi * (((D : ℤ) - (D + 1) : ℤ) : ℝ) / n = -(Real.pi / n) := by push_cast; ring
  have e3 : Real.pi * (((D : ℤ) - D : ℤ) : ℝ) / n = 0 := by push_cast; ring
  rw [e1, e2, e3, Real.cos_neg, Real.cos_zero, hsin, hcos] at key
  have g1 := hz D (Finset.mem_range.2 (by omega))
  have g2 := hz (D + n) (Finset.mem_range.2 (by omega))
  push_cast at g2
  rw [gg_shift hn0] at g2
  have hp : 0 < 2 * ss n * hh n := by positivity
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at key
  · have : (2 * ss n * hh n) * gg n D z = (2 * ss n * hh n) * hh n := by linear_combination key
    have := mul_left_cancel₀ hp.ne' this
    linarith
  · have : (2 * ss n * hh n) * gg n D z = (2 * ss n * hh n) * (-hh n) := by linear_combination key
    have := mul_left_cancel₀ hp.ne' this
    linarith

theorem far_mem {n : ℕ} (hn : 3 ≤ n) {a b : ℤ} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) {z : ℂ}
    (f1 : |ff n a z| ≤ ss n) (f2 : |ff n b z| ≤ ss n) : z ∈ Pn n := by
  have hn0 : 0 < n := by omega
  obtain ⟨s0, h0, h34, hsh, hsin, hcos⟩ := hs_facts hn
  apply small_mem hn
  have r1 := ff_rot n a b z
  have r2 := fg_sq n a z
  rw [th_sub hn0] at r1
  set c := Real.cos (Real.pi * ((b - a : ℤ) : ℝ) / n) with hc
  set s := Real.sin (Real.pi * ((b - a : ℤ) : ℝ) / n) with hs
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have c2 : Real.cos (Real.pi * ((2 : ℤ) : ℝ) / n) = 1 - 2 * (2 * ss n * hh n) ^ 2 := by
    have : Real.pi * ((2 : ℤ) : ℝ) / n = 2 * (Real.pi / n) := by push_cast; ring
    rw [this, Real.cos_two_mul, hcos]
    linear_combination 8 * hh n ^ 2 * hsh
  have b1 : c ≤ 1 - 2 * (2 * ss n * hh n) ^ 2 := by
    rw [← c2]
    refine cosbd hn0 (by norm_num) ?_ ?_ <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
  have b2 : -c ≤ 1 - 2 * (2 * ss n * hh n) ^ 2 := by
    rw [← c2, hc, ← Real.cos_add_pi]
    have : Real.pi * ((b - a : ℤ) : ℝ) / n + Real.pi = Real.pi * ((b - a + n : ℤ) : ℝ) / n := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      push_cast; field_simp
    rw [this]
    refine cosbd hn0 (by norm_num) ?_ ?_ <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
  set u := ff n a z
  set w := ff n b z
  set R := z.re ^ 2 + z.im ^ 2
  have hu : u ^ 2 ≤ ss n ^ 2 := by rw [← sq_abs]; gcongr
  have hw : w ^ 2 ≤ ss n ^ 2 := by rw [← sq_abs]; gcongr
  have hR : R * s ^ 2 = u ^ 2 + w ^ 2 - 2 * u * w * c := by
    have hg : gg n a z * s = u * c - w := by linear_combination r1
    have : gg n a z ^ 2 * s ^ 2 = (u * c - w) ^ 2 := by rw [← hg]; ring
    linear_combination this - s ^ 2 * r2 + u ^ 2 * hsc
  have hR0 : 0 ≤ R := by positivity
  have hs2 : 0 < ss n ^ 2 := by positivity
  have hq : 0 < (2 * ss n * hh n) ^ 2 := by positivity
  have main : ∀ c' : ℝ, 0 ≤ c' → s ^ 2 = (1 - c') * (1 + c') → c' ≤ 1 - 2 * (2 * ss n * hh n) ^ 2 →
      u ^ 2 + w ^ 2 - 2 * u * w * c ≤ 2 * ss n ^ 2 * (1 + c') → R < hh n ^ 2 := by
    intro c' hc0 hc1 hc2 hc3
    have h5 : (R * (1 - c')) * (1 + c') ≤ 2 * ss n ^ 2 * (1 + c') := by rw [mul_assoc, ← hc1, hR]; exact hc3
    have h6 : R * (1 - c') ≤ 2 * ss n ^ 2 := le_of_mul_le_mul_right h5 (by linarith)
    have h7 : R * (2 * (2 * ss n * hh n) ^ 2) ≤ 2 * ss n ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hR0).trans h6
    have h8 : ss n ^ 2 * (4 * R * hh n ^ 2) ≤ ss n ^ 2 * 1 := by nlinarith
    have h9 := le_of_mul_le_mul_left h8 hs2
    by_contra h10
    have := not_lt.1 h10
    nlinarith
  have huw : |u * w| ≤ ss n ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul f1 f2 (abs_nonneg _) s0.le
  rw [abs_le] at huw
  rcases le_total 0 c with h | h
  · refine main c h (by linear_combination hsc) b1 ?_
    have h5 := mul_le_mul_of_nonneg_right huw.1 h
    linarith
  · refine main (-c) (by linarith) (by linear_combination hsc) b2 ?_
    have h5 := mul_le_mul_of_nonneg_right huw.2 (neg_nonneg.2 h)
    linarith
end pC

section pE
open Finset

def VV (n k a s b t : ℕ) : Prop :=
  (b = a + 1 ∧ ((s = k ∧ t = 0) ∨ (s = 0 ∧ t = k))) ∨ (a = 0 ∧ b + 1 = n ∧ ((s = 0 ∧ t = 0) ∨ (s = k ∧ t = k)))

open Classical in
noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

theorem ind_t {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_f {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_c {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem ind_or {p q : Prop} (h : ¬ (p ∧ q)) : ind (p ∨ q) = ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [ind]
theorem ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by by_cases hp : p <;> simp [ind, hp]

theorem sum_ind (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] : ∑ x ∈ S, ind (p x) = ((S.filter p).card : ℤ) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : p x <;> simp [ind, h]

theorem sum_one (S : Finset ℕ) (p : ℕ → Prop) (x : ℕ) (hx : x ∈ S) (h : ∀ y ∈ S, p y ↔ y = x) :
    ∑ y ∈ S, ind (p y) = 1 := by
  rw [Finset.sum_eq_single_of_mem x hx (fun y hy hne => ind_f fun h' => hne ((h y hy).1 h'))]
  exact ind_t ((h x hx).2 rfl)
theorem sum_none (S : Finset ℕ) (p : ℕ → Prop) (h : ∀ y ∈ S, ¬ p y) : ∑ y ∈ S, ind (p y) = 0 :=
  Finset.sum_eq_zero fun y hy => ind_f (h y hy)

theorem sum_lin (m : ℕ) (c : ℤ) : 2 * ∑ x ∈ range m, ((x : ℤ) + c) = m * (m - 1) + 2 * m * c := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-! sums over offsets -/
theorem u1 (K : ℕ) : ∑ t ∈ range (2 * K + 1), ind (2 * t = 2 * K) = 1 :=
  sum_one _ _ K (by simp; omega) (fun y _ => by omega)
theorem u1' (K : ℕ) : ∑ t ∈ range (2 * K + 1), ind (¬ 2 * t = 2 * K) = 2 * K := by
  simp only [ind_not, Finset.sum_sub_distrib, u1]; simp

theorem uA (k : ℕ) (hk : 0 < k) :
    ∑ t ∈ range (k + 1), ∑ s ∈ range (k + 1), ind ((s = k ∧ t = 0) ∨ (s = 0 ∧ t = k)) = 2 := by
  have h : ∀ t s : ℕ, ind ((s = k ∧ t = 0) ∨ (s = 0 ∧ t = k)) = ind (t = 0) * ind (s = k) + ind (t = k) * ind (s = 0) := by
    intro t s
    rw [ind_or (by omega), ind_and, ind_and]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_one _ (fun s => s = k) k (by simp) (fun _ _ => Iff.rfl), sum_one _ (fun s => s = 0) 0 (by simp) (fun _ _ => Iff.rfl)]
  simp only [mul_one]
  rw [sum_one _ (fun s => s = k) k (by simp) (fun _ _ => Iff.rfl), sum_one _ (fun s => s = 0) 0 (by simp) (fun _ _ => Iff.rfl)]
  norm_num
theorem uB (k : ℕ) (hk : 0 < k) :
    ∑ t ∈ range (k + 1), ∑ s ∈ range (k + 1), ind ((s = 0 ∧ t = 0) ∨ (s = k ∧ t = k)) = 2 := by
  have h : ∀ t s : ℕ, ind ((s = 0 ∧ t = 0) ∨ (s = k ∧ t = k)) = ind (t = 0) * ind (s = 0) + ind (t = k) * ind (s = k) := by
    intro t s
    rw [ind_or (by omega), ind_and, ind_and]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_one _ (fun s => s = k) k (by simp) (fun _ _ => Iff.rfl), sum_one _ (fun s => s = 0) 0 (by simp) (fun _ _ => Iff.rfl)]
  simp only [mul_one]
  rw [sum_one _ (fun s => s = k) k (by simp) (fun _ _ => Iff.rfl), sum_one _ (fun s => s = 0) 0 (by simp) (fun _ _ => Iff.rfl)]
  norm_num
theorem uC (K : ℕ) : ∑ t ∈ range (2 * K + 1), ∑ s ∈ range (2 * K + 1),
    ind (¬ 2 * t = 2 * K ∧ s + t = 2 * K) = 2 * K := by
  rw [← u1' K]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [ind_and, ← Finset.mul_sum]
  simp only [Finset.mem_range] at ht
  rw [sum_one _ _ (2 * K - t) (by simp) (fun y _ => by omega), mul_one]
theorem uD (K : ℕ) : ∑ t ∈ range (2 * K + 1), ∑ s ∈ range (2 * K + 1),
    ind (¬ 2 * t = 2 * K ∧ s = t) = 2 * K := by
  rw [← u1' K]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [ind_and, ← Finset.mul_sum]
  rw [sum_one _ _ t ht (fun y _ => Iff.rfl), mul_one]

theorem uE (K : ℕ) : ∑ t ∈ range (2 * K + 1), ∑ s ∈ range (2 * K + 1),
    ind (¬ 2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ s ≠ t ∧ s ≤ t + K ∧ t ≤ s + K) = 3 * K * (K - 1) := by
  classical
  have lo : ∀ t ∈ range K, ∑ s ∈ range (2 * K + 1),
      ind (¬ 2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ s ≠ t ∧ s ≤ t + K ∧ t ≤ s + K) = (t : ℤ) + (K - 1) := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [sum_ind]
    have : (range (2 * K + 1)).filter (fun s => ¬ 2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ s ≠ t ∧ s ≤ t + K ∧ t ≤ s + K)
        = ((Finset.Icc 0 (t + K)).erase K).erase t := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc]; omega
    rw [this, Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp), Nat.card_Icc]
    omega
  have hi : ∀ u ∈ range K, ∑ s ∈ range (2 * K + 1),
      ind (¬ 2 * s = 2 * K ∧ ¬ 2 * (K + 1 + u) = 2 * K ∧ s ≠ K + 1 + u ∧ s ≤ K + 1 + u + K ∧ K + 1 + u ≤ s + K)
        = 2 * ((K : ℤ) - 1) - ((u : ℤ) + 0) := by
    intro u hu
    rw [Finset.mem_range] at hu
    rw [sum_ind]
    have : (range (2 * K + 1)).filter (fun s => ¬ 2 * s = 2 * K ∧ ¬ 2 * (K + 1 + u) = 2 * K ∧ s ≠ K + 1 + u ∧ s ≤ K + 1 + u + K ∧ K + 1 + u ≤ s + K)
        = ((Finset.Icc (u + 1) (2 * K)).erase K).erase (K + 1 + u) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc]; omega
    rw [this, Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega), Nat.card_Icc]
    omega
  rw [show 2 * K + 1 = K + 1 + K by ring, Finset.sum_range_add, Finset.sum_range_succ]
  rw [show K + 1 + K = 2 * K + 1 by ring]
  rw [Finset.sum_congr rfl lo, Finset.sum_congr rfl hi, sum_none _ _ (by intro y _; omega), Finset.sum_sub_distrib]
  have e1 := sum_lin K (K - 1)
  have e2 := sum_lin K 0
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-! sums over directions -/
theorem sub_sum {n b : ℕ} (hb : b < n) (p : ℕ → Prop) :
    ∑ a ∈ range n, ind (a < b ∧ p a) = ∑ a ∈ range b, ind (p a) := by
  symm
  have : ∀ a ∈ range b, ind (p a) = ind (a < b ∧ p a) := fun a ha =>
    ind_c ⟨fun h => ⟨Finset.mem_range.1 ha, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl this]
  refine Finset.sum_subset (fun x hx => by simp at hx ⊢; omega) fun x _ hx => ind_f fun h => ?_
  exact hx (Finset.mem_range.2 h.1)

theorem par_cnt (c b : ℕ) : ∑ a ∈ range b, ind ((a + c) % 2 = 0) = ((b + 1 - c % 2) / 2 : ℕ) := by
  induction b with
  | zero => simp; omega
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : (b + c) % 2 = 0
    · rw [ind_t h]; omega
    · rw [ind_f h]; omega

theorem q1 {n : ℕ} (hn : 3 ≤ n) : ∑ b ∈ range n, ∑ a ∈ range n, ind (a = 0 ∧ 0 < b) = n - 1 := by
  have : ∀ b ∈ range n, ∑ a ∈ range n, ind (a = 0 ∧ 0 < b) = 1 - ind (b = 0) := by
    intro b _
    simp only [ind_and, ← Finset.sum_mul]
    rw [sum_one _ (fun a => a = 0) 0 (by simp; omega) (fun _ _ => Iff.rfl), ← ind_not, one_mul]
    exact ind_c (by omega)
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, sum_one _ (fun a => a = 0) 0 (by simp; omega) (fun _ _ => Iff.rfl)]
  simp
theorem q2 (n : ℕ) : ∑ b ∈ range n, ∑ a ∈ range n, ind (a ≠ b) = n * (n - 1) := by
  have : ∀ b ∈ range n, ∑ a ∈ range n, ind (a ≠ b) = (n : ℤ) - 1 := by
    intro b hb
    simp only [Ne, ind_not, Finset.sum_sub_distrib]
    rw [sum_one _ (fun a => a = b) b hb (fun _ _ => Iff.rfl)]; simp
  rw [Finset.sum_congr rfl this]; simp; ring
theorem q3 (n : ℕ) : 2 * ∑ b ∈ range n, ∑ a ∈ range n, ind (a < b) = n * (n - 1) := by
  have : ∀ b ∈ range n, ∑ a ∈ range n, ind (a < b) = (b : ℤ) + 0 := by
    intro b hb
    have := sub_sum (Finset.mem_range.1 hb) (fun _ => True)
    simp only [and_true] at this
    rw [this]; simp [ind]
  rw [Finset.sum_congr rfl this, sum_lin]; ring
theorem q4 {n : ℕ} (hn : 3 ≤ n) : ∑ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ b = a + 1) = n - 1 := by
  have : ∀ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ b = a + 1) = 1 - ind (b = 0) := by
    intro b hb
    rw [Finset.mem_range] at hb
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [ind_t h, sum_none _ _ (by intro y _; omega)]; rfl
    · rw [ind_f h.ne', sum_one _ _ (b - 1) (by simp; omega) (by intro y _; omega)]; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, sum_one _ (fun a => a = 0) 0 (by simp; omega) (fun _ _ => Iff.rfl)]
  simp
theorem q5 {n : ℕ} (hn : 3 ≤ n) : ∑ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ a = 0 ∧ b + 1 = n) = 1 := by
  have : ∀ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ a = 0 ∧ b + 1 = n) = ind (b + 1 = n) := by
    intro b hb
    by_cases h : b + 1 = n
    · rw [ind_t h, sum_one _ _ 0 (by simp; omega) (by intro y _; omega)]
    · rw [ind_f h, sum_none _ _ (by intro y _; omega)]
  rw [Finset.sum_congr rfl this]
  exact sum_one _ _ (n - 1) (by simp; omega) (by intro y _; omega)
theorem half_sum (m : ℕ) : ∑ b ∈ range (2 * m), ((b / 2 : ℕ) : ℤ) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]
    push_cast; ring
theorem q6 (n : ℕ) : ∑ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ (a + b) % 2 = 0) +
    ∑ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ (a + b + n) % 2 = 0) = n * ((n - 1) / 2 : ℕ) := by
  have h1 : ∀ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ (a + b) % 2 = 0) = ((b / 2 : ℕ) : ℤ) := by
    intro b hb
    rw [sub_sum (Finset.mem_range.1 hb) (fun a => (a + b) % 2 = 0), par_cnt]
    congr 1; omega
  have h2 : ∀ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ (a + b + n) % 2 = 0) = (((b + n % 2) / 2 : ℕ) : ℤ) := by
    intro b hb
    have := sub_sum (Finset.mem_range.1 hb) (fun a => (a + (b + n)) % 2 = 0)
    rw [par_cnt] at this
    simp only [← add_assoc] at this
    rw [this]; congr 1; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [Nat.mul_mod_right, add_zero, half_sum]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [show (2 * m - 1) / 2 = m - 1 by omega]; push_cast [Nat.cast_sub h]; ring
  · rw [← Finset.sum_add_distrib]
    have : ∀ b ∈ range (2 * m + 1), ((b / 2 : ℕ) : ℤ) + (((b + (2 * m + 1) % 2) / 2 : ℕ) : ℤ) = (b : ℤ) + 0 := by
      intro b _; omega
    rw [Finset.sum_congr rfl this]
    have e := sum_lin (2 * m + 1) 0
    rw [show (2 * m + 1 - 1) / 2 = m by omega]
    push_cast at e ⊢
    linarith
theorem q7 {n : ℕ} (hn : 3 ≤ n) : 3 * ∑ b ∈ range n, ∑ a ∈ range n, ind (a < b ∧ 3 * (b - a) = n ∧ b ≤ 2 * a) =
    if 3 ∣ n then (n : ℤ) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have : ∀ b ∈ range (3 * m), ∑ a ∈ range (3 * m), ind (a < b ∧ 3 * (b - a) = 3 * m ∧ b ≤ 2 * a) = ind (2 * m ≤ b) := by
      intro b hb
      rw [Finset.mem_range] at hb
      by_cases h : 2 * m ≤ b
      · rw [ind_t h, sum_one _ _ (b - m) (by simp; omega) (by intro y _; omega)]
      · rw [ind_f h, sum_none _ _ (by intro y _; omega)]
    rw [Finset.sum_congr rfl this, sum_ind]
    have : (range (3 * m)).filter (fun b => 2 * m ≤ b) = Finset.Ico (2 * m) (3 * m) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega
  · rw [Finset.sum_eq_zero, mul_zero]
    intro b _
    exact sum_none _ _ (by intro y _; omega)

theorem reorg (n k : ℕ) (Q : ℕ → ℕ → ℕ → ℕ → Prop) :
    ∑ e ∈ range n ×ˢ range (k + 1), (Nat.card {i : ℕ × ℕ // i ∈ range n ×ˢ range (k + 1) ∧ Q i.1 i.2 e.1 e.2} : ℤ)
    = ∑ b ∈ range n, ∑ a ∈ range n, ∑ t ∈ range (k + 1), ∑ s ∈ range (k + 1), ind (Q a s b t) := by
  classical
  have h : ∀ e : ℕ × ℕ, (Nat.card {i : ℕ × ℕ // i ∈ range n ×ˢ range (k + 1) ∧ Q i.1 i.2 e.1 e.2} : ℤ) =
      ∑ a ∈ range n, ∑ s ∈ range (k + 1), ind (Q a s e.1 e.2) := by
    intro e
    rw [Nat.subtype_card ((range n ×ˢ range (k + 1)).filter (fun i => Q i.1 i.2 e.1 e.2))
      (fun x => by rw [Finset.mem_filter]), Finset.card_filter, ← Finset.sum_product']
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : Q x.1 x.2 e.1 e.2 <;> simp [ind, h]
  simp only [h]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

theorem count_odd {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) :
    2 * ∑ b ∈ range n, ∑ a ∈ range n, ∑ t ∈ range (k + 1), ∑ s ∈ range (k + 1), ind (a < b ∧ ¬ VV n k a s b t)
      = n * (n - 1) * (k + 1) ^ 2 - 4 * n := by
  have h : ∀ b a : ℕ, ∑ t ∈ range (k + 1), ∑ s ∈ range (k + 1), ind (a < b ∧ ¬ VV n k a s b t) =
      (k + 1) ^ 2 * ind (a < b) - 2 * ind (a < b ∧ b = a + 1) - 2 * ind (a < b ∧ a = 0 ∧ b + 1 = n) := by
    intro b a
    have h1 : ∀ t s : ℕ, ind (a < b ∧ ¬ VV n k a s b t) = ind (a < b)
        - ind (a < b ∧ b = a + 1) * ind ((s = k ∧ t = 0) ∨ (s = 0 ∧ t = k))
        - ind (a < b ∧ a = 0 ∧ b + 1 = n) * ind ((s = 0 ∧ t = 0) ∨ (s = k ∧ t = k)) := by
      intro t s
      rw [VV, ind_and, ind_not, ind_or (by omega)]
      simp only [ind_and]; ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, uA k hk, uB k hk]
    simp; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, q4 hn, q5 hn]
  linear_combination ((k : ℤ) + 1) ^ 2 * q3 n

/-- the description of the counted pairs for even `k = 2K` -/
def QE (n K a s b t : ℕ) : Prop :=
  (2 * s = 2 * K ∧ 2 * t = 2 * K ∧ a = 0 ∧ 0 < b) ∨ (2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ a ≠ b) ∨
  (¬ 2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ a < b ∧ ¬ VV n (2 * K) a s b t ∧ ¬ ((a + b) % 2 = 0 ∧ s + t = 2 * K) ∧
    ¬ ((a + b + n) % 2 = 0 ∧ s = t) ∧ ¬ (3 * (b - a) = n ∧ b ≤ 2 * a ∧ s ≤ t + K ∧ t ≤ s + K))

theorem five {A B C D E : Prop} (h1 : ¬ (A ∧ B)) (h2 : ¬ (A ∧ C)) (h3 : ¬ (A ∧ D)) (h4 : ¬ (A ∧ E)) (h5 : ¬ (B ∧ C))
    (h6 : ¬ (B ∧ D)) (h7 : ¬ (B ∧ E)) (h8 : ¬ (C ∧ D)) (h9 : ¬ (C ∧ E)) (h10 : ¬ (D ∧ E)) :
    ind (¬ A ∧ ¬ B ∧ ¬ C ∧ ¬ D ∧ ¬ E) = 1 - ind A - ind B - ind C - ind D - ind E := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;> by_cases e : E <;>
    simp_all [ind]

theorem pointwise {n K a s b t : ℕ} (hn : 3 ≤ n) (hK : 0 < K) (h6 : ¬ 6 ∣ n ∨ K = 1) (hs : s ≤ 2 * K) (ht : t ≤ 2 * K) :
    ind (QE n K a s b t) = ind (a = 0 ∧ 0 < b) * (ind (2 * t = 2 * K) * ind (2 * s = 2 * K))
      + ind (a ≠ b) * (ind (¬ 2 * t = 2 * K) * ind (2 * s = 2 * K))
      + ind (a < b) * (ind (¬ 2 * t = 2 * K) * ind (¬ 2 * s = 2 * K))
      - ind (a < b ∧ b = a + 1) * ind ((s = 2 * K ∧ t = 0) ∨ (s = 0 ∧ t = 2 * K))
      - ind (a < b ∧ a = 0 ∧ b + 1 = n) * ind ((s = 0 ∧ t = 0) ∨ (s = 2 * K ∧ t = 2 * K))
      - ind (a < b ∧ (a + b) % 2 = 0) * ind (¬ 2 * t = 2 * K ∧ s + t = 2 * K)
      - ind (a < b ∧ (a + b + n) % 2 = 0) * ind (¬ 2 * t = 2 * K ∧ s = t)
      - ind (a < b ∧ 3 * (b - a) = n ∧ b ≤ 2 * a) *
        ind (¬ 2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ s ≠ t ∧ s ≤ t + K ∧ t ≤ s + K) := by
  by_cases h1 : 2 * s = 2 * K
  · have z1 : ¬ ((s = 2 * K ∧ t = 0) ∨ (s = 0 ∧ t = 2 * K)) := by omega
    have z2 : ¬ ((s = 0 ∧ t = 0) ∨ (s = 2 * K ∧ t = 2 * K)) := by omega
    have z3 : ¬ (¬ 2 * t = 2 * K ∧ s + t = 2 * K) := by omega
    have z4 : ¬ (¬ 2 * t = 2 * K ∧ s = t) := by omega
    have z5 : ¬ (¬ 2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ s ≠ t ∧ s ≤ t + K ∧ t ≤ s + K) := by omega
    rw [ind_f z1, ind_f z2, ind_f z3, ind_f z4, ind_f z5, ind_t h1, ind_f (not_not.2 h1)]
    by_cases h2 : 2 * t = 2 * K
    · rw [ind_t h2, ind_f (not_not.2 h2), ind_c (show QE n K a s b t ↔ (a = 0 ∧ 0 < b) by
        unfold QE; simp only [h1, h2, true_and, not_true, false_and, or_false])]
      ring
    · rw [ind_f h2, ind_t h2, ind_c (show QE n K a s b t ↔ a ≠ b by
        unfold QE; simp only [h1, h2, true_and, not_true, false_and, or_false, false_or, not_false_iff])]
      ring
  · by_cases h2 : 2 * t = 2 * K
    · have z1 : ¬ ((s = 2 * K ∧ t = 0) ∨ (s = 0 ∧ t = 2 * K)) := by omega
      have z2 : ¬ ((s = 0 ∧ t = 0) ∨ (s = 2 * K ∧ t = 2 * K)) := by omega
      have z3 : ¬ (¬ 2 * t = 2 * K ∧ s + t = 2 * K) := by omega
      have z4 : ¬ (¬ 2 * t = 2 * K ∧ s = t) := by omega
      have z5 : ¬ (¬ 2 * s = 2 * K ∧ ¬ 2 * t = 2 * K ∧ s ≠ t ∧ s ≤ t + K ∧ t ≤ s + K) := by omega
      rw [ind_f z1, ind_f z2, ind_f z3, ind_f z4, ind_f z5, ind_f h1, ind_f (not_not.2 h2),
        ind_f (show ¬ QE n K a s b t by
          unfold QE; simp only [h1, h2, true_and, not_true, false_and, or_false, and_false, not_false_iff])]
      ring
    · by_cases h3 : a < b
      · rw [ind_c (show QE n K a s b t ↔ (¬ (b = a + 1 ∧ ((s = 2 * K ∧ t = 0) ∨ (s = 0 ∧ t = 2 * K))) ∧
          ¬ ((a = 0 ∧ b + 1 = n) ∧ ((s = 0 ∧ t = 0) ∨ (s = 2 * K ∧ t = 2 * K))) ∧
          ¬ ((a + b) % 2 = 0 ∧ s + t = 2 * K) ∧ ¬ ((a + b + n) % 2 = 0 ∧ s = t) ∧
          ¬ ((3 * (b - a) = n ∧ b ≤ 2 * a) ∧ (s ≠ t ∧ s ≤ t + K ∧ t ≤ s + K))) by
            unfold QE VV
            simp only [h1, h2, h3, true_and, false_and, false_or, not_false_iff]
            constructor
            · rintro ⟨g1, g2, g3, g4⟩
              refine ⟨fun h => g1 (Or.inl h), fun h => g1 (Or.inr ⟨h.1.1, h.1.2, h.2⟩), g2, g3, fun h => ?_⟩
              exact g4 ⟨h.1.1, h.1.2, h.2.2.1, h.2.2.2⟩
            · rintro ⟨g1, g2, g3, g4, g5⟩
              refine ⟨?_, g3, g4, fun h => ?_⟩
              · rintro (h | h)
                · exact g1 h
                · exact g2 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
              · by_cases hst : s = t
                · exact g4 ⟨by omega, hst⟩
                · exact g5 ⟨⟨h.1, h.2.1⟩, hst, h.2.2.1, h.2.2.2⟩)]
        rw [five (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]
        simp only [ind_and, ind_t h3, ind_t h1, ind_t h2, ind_f h1, ind_f h2]
        ring
      · rw [ind_f h3, ind_f h1, ind_f h2, ind_f (show ¬ QE n K a s b t by
          unfold QE; simp only [h1, h2, h3, false_and, and_false, or_false, not_false_iff])]
        simp only [ind_and, ind_f h3]; ring

theorem count_even {n K : ℕ} (hn : 3 ≤ n) (hK : 0 < K) (h6 : ¬ 6 ∣ n ∨ K = 1) :
    2 * ∑ b ∈ range n, ∑ a ∈ range n, ∑ t ∈ range (2 * K + 1), ∑ s ∈ range (2 * K + 1), ind (QE n K a s b t)
      = 2 * (n - 1) + 2 * n * (n - 1) * (2 * K) + n * (n - 1) * (2 * K) ^ 2 - 4 * n
        - 2 * (2 * K) * (n * ((n - 1) / 2 : ℕ)) - 2 * (K * (K - 1)) * (if 3 ∣ n then (n : ℤ) else 0) := by
  have h : ∀ b a : ℕ, ∑ t ∈ range (2 * K + 1), ∑ s ∈ range (2 * K + 1), ind (QE n K a s b t) =
      ind (a = 0 ∧ 0 < b) + (2 * K) * ind (a ≠ b) + (2 * K) ^ 2 * ind (a < b)
      - 2 * ind (a < b ∧ b = a + 1) - 2 * ind (a < b ∧ a = 0 ∧ b + 1 = n)
      - (2 * K) * ind (a < b ∧ (a + b) % 2 = 0) - (2 * K) * ind (a < b ∧ (a + b + n) % 2 = 0)
      - (3 * K * (K - 1)) * ind (a < b ∧ 3 * (b - a) = n ∧ b ≤ 2 * a) := by
    intro b a
    rw [Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs =>
      pointwise (a := a) (b := b) hn hK h6 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, uA (2 * K) (by omega),
      uB (2 * K) (by omega), uC, uD, uE, u1, u1', ← Finset.sum_mul]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, q1 hn, q2, q4 hn, q5 hn]
  linear_combination (2 * (K : ℤ)) ^ 2 * q3 n - 2 * (2 * (K : ℤ)) * q6 n - 2 * ((K : ℤ) * (K - 1)) * q7 hn
end pE

noncomputable def LL (n k : ℕ) (i : ℕ × ℕ) (z : ℂ) : ℝ := ff n (i.1 : ℕ) z - ss n / k * (2 * (i.2 : ℕ) - k)
def II (n k : ℕ) : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range (k + 1)
def rho (n k : ℕ) (i : ℕ × ℕ) : ℕ := if 2 * i.2 = k then i.1 else n + i.1 * (k + 1) + i.2

theorem mem_II {n k a s : ℕ} : (a, s) ∈ II n k ↔ a < n ∧ s ≤ k := by
  simp [II, Nat.lt_succ_iff]
theorem rho_c {n k a s : ℕ} (h : 2 * s = k) : rho n k (a, s) = a := by simp [rho, h]
theorem rho_n {n k a s : ℕ} (h : ¬ 2 * s = k) : rho n k (a, s) = n + a * (k + 1) + s := by simp [rho, h]
theorem lexi {k a b s t : ℕ} (hs : s ≤ k) (h : a < b) : a * (k + 1) + s < b * (k + 1) + t := by
  have : (a + 1) * (k + 1) ≤ b * (k + 1) := Nat.mul_le_mul_right _ h
  rw [add_mul] at this; omega
theorem rho_lt {n k a b s t : ℕ} (hs : s ≤ k) (ht : t ≤ k) (h1 : ¬ 2 * s = k) (h2 : ¬ 2 * t = k) :
    rho n k (a, s) < rho n k (b, t) ↔ a < b ∨ (a = b ∧ s < t) := by
  rw [rho_n h1, rho_n h2]
  rcases lt_trichotomy a b with h | h | h
  · have := lexi (t := t) hs h; constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · subst h; constructor
    · intro _; right; exact ⟨rfl, by omega⟩
    · intro _; omega
  · have := lexi (t := s) ht h; constructor
    · intro _; omega
    · intro _; omega

theorem LL_zero {n k : ℕ} (a s : ℕ) (z : ℂ) : LL n k (a, s) z = 0 ↔ ff n a z = ss n / k * (2 * s - k) := by
  rw [LL, sub_eq_zero]
theorem c_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) : 0 < ss n / k :=
  div_pos (hs_facts hn).1 (by exact_mod_cast hk)
theorem off_inj {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {s t : ℕ}
    (h : ss n / k * (2 * s - k) = ss n / k * (2 * t - k)) : s = t := by
  have := mul_left_cancel₀ (c_pos hn hk).ne' h
  have h2 : (s : ℝ) = t := by linarith
  exact_mod_cast h2
theorem para {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {a s t : ℕ} {z : ℂ} (h1 : LL n k (a, s) z = 0)
    (h2 : LL n k (a, t) z = 0) : s = t := by
  rw [LL_zero] at h1 h2
  exact off_inj hn hk (h1.symm.trans h2)
theorem off_le {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {s : ℕ} (hs : s ≤ k) : |ss n / k * (2 * s - k)| ≤ ss n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs' : (s : ℝ) ≤ k := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have h1 : |(2 * s - k : ℝ)| ≤ k := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos (c_pos hn hk), div_mul_eq_mul_div, div_le_iff₀ hk']
  exact mul_le_mul_of_nonneg_left h1 (hs_facts hn).1.le
theorem off_top {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {s : ℕ} : ss n / k * (2 * s - k) = ss n ↔ s = k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : ss n = ss n / k * (2 * k - k) := by field_simp; ring
  constructor
  · intro h1; exact off_inj hn hk (h1.trans h)
  · rintro rfl; exact h.symm
theorem off_bot {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {s : ℕ} : ss n / k * (2 * s - k) = - ss n ↔ s = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : - ss n = ss n / k * (2 * (0 : ℕ) - k) := by push_cast; field_simp; ring
  constructor
  · intro h1; exact off_inj hn hk (h1.trans h)
  · rintro rfl; exact h.symm

theorem sin_th {n a b : ℕ} (h : a < b) (hb : b < n) : 0 < Real.sin (th n b - th n a) := by
  rw [th_sub (by omega)]
  exact sn_pos (n := n) (x := (b : ℤ) - a) (by omega) (by omega)
theorem sin_th_ne {n a b : ℕ} (h : a ≠ b) (ha : a < n) (hb : b < n) : Real.sin (th n b - th n a) ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (sin_th h hb).ne'
  · rw [← neg_sub, Real.sin_neg]; exact neg_ne_zero.2 (sin_th h ha).ne'

theorem mk_fg (n : ℕ) (d : ℤ) (u g : ℝ) : ∃ z, ff n d z = u ∧ gg n d z = g := by
  refine ⟨⟨g * Real.cos (th n d) - u * Real.sin (th n d), g * Real.sin (th n d) + u * Real.cos (th n d)⟩, ?_, ?_⟩
  · simp only [ff]; linear_combination u * Real.sin_sq_add_cos_sq (th n d)
  · simp only [gg]; linear_combination g * Real.sin_sq_add_cos_sq (th n d)

theorem uniq {n k : ℕ} {a b s t : ℕ} (h : a ≠ b) (ha : a < n) (hb : b < n) {z w : ℂ}
    (h1 : LL n k (a, s) z = 0) (h2 : LL n k (b, t) z = 0) (h3 : LL n k (a, s) w = 0) (h4 : LL n k (b, t) w = 0) :
    z = w := by
  rw [LL_zero] at h1 h2 h3 h4
  have hs := sin_th_ne h ha hb
  apply fg_ext n a (h1.trans h3.symm)
  have e1 := ff_rot n a b z
  have e2 := ff_rot n a b w
  rw [h1, h2] at e1
  rw [h3, h4] at e2
  exact mul_right_cancel₀ hs (by linarith)

theorem cross_ex {n k : ℕ} {a b : ℕ} (s t : ℕ) (h : a ≠ b) (ha : a < n) (hb : b < n) :
    ∃ x, LL n k (a, s) x = 0 ∧ LL n k (b, t) x = 0 := by
  have hs := sin_th_ne h ha hb
  obtain ⟨z, h1, h2⟩ := mk_fg n a (ss n / k * (2 * s - k))
    ((ss n / k * (2 * s - k) * Real.cos (th n b - th n a) - ss n / k * (2 * t - k)) / Real.sin (th n b - th n a))
  refine ⟨z, (LL_zero _ _ _).2 h1, (LL_zero _ _ _).2 ?_⟩
  rw [ff_rot n a b, h1, h2, div_mul_cancel₀ _ hs]; ring

theorem cross_mem {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {a b s t : ℕ} (h : a < b) (hb : b < n) (hs : s ≤ k) (ht : t ≤ k)
    {x : ℂ} (h1 : LL n k (a, s) x = 0) (h2 : LL n k (b, t) x = 0) : x ∈ Pn n ↔ ¬ VV n k a s b t := by
  rw [LL_zero] at h1 h2
  have l1 := off_le hn hk hs
  have l2 := off_le hn hk ht
  have hn0 : 0 < n := by omega
  by_cases c1 : b = a + 1
  · subst c1
    push_cast at h2
    constructor
    · intro hx hv
      refine adj_not hn a (by omega) ?_ hx
      rw [h1, h2, off_top hn hk, off_top hn hk, off_bot hn hk, off_bot hn hk]
      rcases hv with hv | hv <;> omega
    · intro hv
      refine adj_mem hn a (by rw [h1]; exact l1) (by rw [h2]; exact l2) ?_ ?_
      · rw [h1, h2, off_top hn hk, off_bot hn hk]
        intro h; exact hv (Or.inl ⟨rfl, Or.inl h⟩)
      · rw [h1, h2, off_top hn hk, off_bot hn hk]
        intro h; exact hv (Or.inl ⟨rfl, Or.inr h⟩)
  by_cases c2 : a = 0 ∧ b + 1 = n
  · obtain ⟨rfl, c2⟩ := c2
    have e : ff n ((b : ℤ) + 1) x = - (ss n / k * (2 * s - k)) := by
      have := ff_shift hn0 0 x
      rw [← h1, Nat.cast_zero, ← this]; congr 1; omega
    constructor
    · intro hx hv
      refine adj_not hn b (by omega) ?_ hx
      rw [e, h2, off_top hn hk, off_bot hn hk, neg_inj, neg_eq_iff_eq_neg, off_top hn hk, off_bot hn hk]
      rcases hv with hv | hv <;> omega
    · intro hv
      refine adj_mem hn b (by rw [h2]; exact l2) (by rw [e, abs_neg]; exact l1) ?_ ?_
      · rw [e, h2, off_top hn hk, neg_inj, off_top hn hk]
        intro h; exact hv (Or.inr ⟨rfl, c2, Or.inr ⟨h.2, h.1⟩⟩)
      · rw [e, h2, off_bot hn hk, neg_eq_iff_eq_neg, off_bot hn hk]
        intro h; exact hv (Or.inr ⟨rfl, c2, Or.inl ⟨h.2, h.1⟩⟩)
  · constructor
    · intro _ hv
      rcases hv with hv | hv <;> omega
    · intro _
      exact far_mem hn (a := a) (b := b) (by omega) (by omega) (by rw [h1]; exact l1) (by rw [h2]; exact l2)

theorem zero_mem {n : ℕ} (hn : 3 ≤ n) : (0 : ℂ) ∈ Pn n := by
  refine small_mem hn ?_
  have := (hs_facts hn).2.2.1
  simp; nlinarith

theorem T_eq {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) : T n k = 1 + ∑ e ∈ II n k, (1 + Nat.card {i // i ∈ II n k ∧
    rho n k i < rho n k e ∧ ∃ x ∈ Pn n, LL n k e x = 0 ∧ LL n k i x = 0 ∧
      ∀ j ∈ II n k, rho n k j < rho n k i → LL n k j x ≠ 0}) := by
  have hA : ∀ i (z w : ℂ) (t : ℝ), LL n k i (z + t • w) = (1 - t) * LL n k i z + t * LL n k i (z + w) := by
    intro i z w t; simp only [LL, ff_add, ff_smul]; ring
  rw [T, poly_eq hn, comp_count hA (fun i => (ff_cont n _).sub continuous_const) (Pn_convex n) (II n k) ?_]
  · refine plane_count hA (rho n k) (Pn_convex n) (Pn_open n) ⟨0, zero_mem hn⟩ (II n k) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, s⟩ h1 ⟨b, t⟩ h2 h
      obtain ⟨h1, h1'⟩ := mem_II.1 (Finset.mem_coe.1 h1)
      obtain ⟨h2, h2'⟩ := mem_II.1 (Finset.mem_coe.1 h2)
      by_cases c1 : 2 * s = k <;> by_cases c2 : 2 * t = k
      · rw [rho_c c1, rho_c c2] at h
        rw [h, show s = t by omega]
      · rw [rho_c c1, rho_n c2] at h
        have := Nat.zero_le (b * (k + 1)); omega
      · rw [rho_n c1, rho_c c2] at h
        have := Nat.zero_le (a * (k + 1)); omega
      · have g1 := (rho_lt (n := n) (a := a) (b := b) h1' h2' c1 c2).not.1 h.not_lt
        have g2 := (rho_lt (n := n) (a := b) (b := a) h2' h1' c2 c1).not.1 h.not_gt
        rw [show a = b by omega, show s = t by omega]
    · rintro ⟨a, s⟩ h1
      obtain ⟨h1, h1'⟩ := mem_II.1 h1
      obtain ⟨z, hz, hz'⟩ := mk_fg n a (ss n / k * (2 * s - k)) 0
      refine ⟨z, small_mem hn ?_, (LL_zero _ _ _).2 hz⟩
      rw [← fg_sq n a, hz, hz']
      have l1 := off_le hn hk h1'
      have := hs_facts hn
      have l2 : (ss n / k * (2 * s - k)) ^ 2 ≤ ss n ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) l1 2
      linarith [this.2.2.1, this.2.2.2.1]
    · rintro ⟨a, s⟩ - z hz
      obtain ⟨v, hv, -⟩ := mk_fg n a 1 0
      refine ⟨v, ?_⟩
      have : LL n k (a, s) (z + v) = LL n k (a, s) z + ff n a v := by simp only [LL, ff_add]; ring
      rw [this, hz, hv]; norm_num
    · rintro ⟨a, s⟩ h1 ⟨b, t⟩ h2 hne z hz hz'
      obtain ⟨h1, h1'⟩ := mem_II.1 h1
      obtain ⟨h2, h2'⟩ := mem_II.1 h2
      have hab : a ≠ b := by
        rintro rfl; exact hne (by rw [para hn hk hz hz'])
      obtain ⟨v, hv, hv'⟩ := mk_fg n a 0 (- Real.sin (th n b - th n a))
      have e : ∀ i, LL n k i (z + v) = LL n k i z + ff n (i.1 : ℕ) v := by intro i; simp only [LL, ff_add]; ring
      refine ⟨v, by rw [e, hz, hv, add_zero], ?_⟩
      rw [e, hz', ff_rot n a b, hv, hv']
      have := mul_self_pos.2 (sin_th_ne hab h1 h2)
      linarith
    · rintro ⟨a, s⟩ h1 ⟨b, t⟩ h2 hne z w hz hz' hw hw'
      have hab : a ≠ b := by
        rintro rfl; exact hne (by rw [para hn hk hz hz'])
      exact uniq hab (mem_II.1 h1).1 (mem_II.1 h2).1 hz hz' hw hw'
  · intro z hz
    rw [chords_iff hn hk hz]
    constructor
    · rintro ⟨d, hd, t, ht, h⟩
      exact ⟨(d, t), mem_II.2 ⟨hd, ht⟩, (LL_zero _ _ _).2 h⟩
    · rintro ⟨⟨d, t⟩, h, h'⟩
      exact ⟨d, (mem_II.1 h).1, t, (mem_II.1 h).2, (LL_zero _ _ _).1 h'⟩

theorem sn_refl {n : ℕ} (hn : 0 < n) (x : ℤ) : sn n (n - x) = sn n x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sn, sn, ← Real.sin_pi_sub]; congr 1; push_cast; field_simp; ring

def Rel (n k a s b t c r : ℕ) : Prop :=
  ((2 * (s : ℤ) - k : ℤ) : ℝ) * sn n ((c : ℤ) - b) + ((-(2 * (t : ℤ) - k) : ℤ) : ℝ) * sn n (n - ((c : ℤ) - a)) +
    ((2 * (r : ℤ) - k : ℤ) : ℝ) * sn n ((b : ℤ) - a) = 0

theorem three_sn {n : ℕ} (hn : 0 < n) (a b c : ℕ) (x : ℂ) : ff n a x * sn n ((c : ℤ) - b) -
    ff n b x * sn n (n - ((c : ℤ) - a)) + ff n c x * sn n ((b : ℤ) - a) = 0 := by
  have := three_lines n a b c x
  rw [th_sub hn, th_sub hn, th_sub hn] at this
  rw [sn_refl hn]; exact this

theorem conc {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) {a b c s t r : ℕ} {x : ℂ} (h1 : LL n k (a, s) x = 0)
    (h2 : LL n k (b, t) x = 0) (h3 : LL n k (c, r) x = 0) : Rel n k a s b t c r := by
  have := three_sn (by omega : 0 < n) a b c x
  rw [LL_zero] at h1 h2 h3
  rw [h1, h2, h3] at this
  refine mul_left_cancel₀ (c_pos hn hk).ne' ?_
  push_cast; linear_combination this

theorem inv_a {n k : ℕ} (hn : 3 ≤ n) {a b c s t r : ℕ} (hbc : b < c) (hc : c < n) {x : ℂ} (h : Rel n k a s b t c r)
    (h2 : LL n k (b, t) x = 0) (h3 : LL n k (c, r) x = 0) : LL n k (a, s) x = 0 := by
  have := three_sn (by omega : 0 < n) a b c x
  rw [LL_zero] at *
  rw [h2, h3] at this
  have hp := sn_pos (n := n) (x := (c : ℤ) - b) (by omega) (by omega)
  refine mul_right_cancel₀ hp.ne' ?_
  unfold Rel at h; push_cast at h
  linear_combination this - ss n / k * h
theorem inv_b {n k : ℕ} (hn : 3 ≤ n) {a b c s t r : ℕ} (hab : a < b) (hbc : b < c) (hc : c < n) {x : ℂ} (h : Rel n k a s b t c r)
    (h2 : LL n k (a, s) x = 0) (h3 : LL n k (c, r) x = 0) : LL n k (b, t) x = 0 := by
  have := three_sn (by omega : 0 < n) a b c x
  rw [LL_zero] at *
  rw [h2, h3] at this
  have hp := sn_pos (n := n) (x := n - ((c : ℤ) - a)) (by omega) (by omega)
  refine mul_right_cancel₀ hp.ne' ?_
  unfold Rel at h; push_cast at h
  linear_combination ss n / k * h - this
theorem inv_c {n k : ℕ} (hn : 3 ≤ n) {a b c s t r : ℕ} (hab : a < b) (hb : b < n) {x : ℂ} (h : Rel n k a s b t c r)
    (h2 : LL n k (a, s) x = 0) (h3 : LL n k (b, t) x = 0) : LL n k (c, r) x = 0 := by
  have := three_sn (by omega : 0 < n) a b c x
  rw [LL_zero] at *
  rw [h2, h3] at this
  have hp := sn_pos (n := n) (x := (b : ℤ) - a) (by omega) (by omega)
  refine mul_right_cancel₀ hp.ne' ?_
  unfold Rel at h; push_cast at h
  linear_combination this - ss n / k * h

theorem odd_G {n k : ℕ} (hn : 3 ≤ n) (ho : k % 2 = 1) {a s b t : ℕ} (ha : a < n) (hs : s ≤ k) (hb : b < n) (ht : t ≤ k) :
    (rho n k (a, s) < rho n k (b, t) ∧ ∃ x ∈ Pn n, LL n k (b, t) x = 0 ∧ LL n k (a, s) x = 0 ∧
      ∀ j ∈ II n k, rho n k j < rho n k (a, s) → LL n k j x ≠ 0) ↔ (a < b ∧ ¬ VV n k a s b t) := by
  have hk : 0 < k := by omega
  rw [rho_lt hs ht (by omega) (by omega)]
  constructor
  · rintro ⟨h, x, hx, h1, h2, -⟩
    have hab : a < b := by
      rcases h with h | ⟨rfl, h⟩
      · exact h
      · exact absurd (para hn hk h1 h2) (by omega)
    exact ⟨hab, (cross_mem hn hk hab hb hs ht h2 h1).1 hx⟩
  · rintro ⟨hab, hv⟩
    obtain ⟨x, h1, h2⟩ := cross_ex (k := k) s t hab.ne ha hb
    refine ⟨Or.inl hab, x, (cross_mem hn hk hab hb hs ht h1 h2).2 hv, h2, h1, ?_⟩
    rintro ⟨c, r⟩ hj hr h3
    obtain ⟨hc, hr'⟩ := mem_II.1 hj
    rw [rho_lt hr' hs (by omega) (by omega)] at hr
    rcases hr with hr | ⟨rfl, hr⟩
    · have := classify (by omega) (by omega) (by omega) (by omega) (conc hn hk h3 h1 h2)
      omega
    · exact absurd (para hn hk h3 h1) (by omega)

theorem LL_K {n K : ℕ} (a : ℕ) : LL n (2 * K) (a, K) 0 = 0 := by
  rw [LL_zero]; simp [ff]

set_option maxHeartbeats 3200000 in
theorem even_G {n K : ℕ} (hn : 3 ≤ n) (hK : 0 < K) (h6 : ¬ 6 ∣ n ∨ K = 1) {a s b t : ℕ} (ha : a < n) (hs : s ≤ 2 * K)
    (hb : b < n) (ht : t ≤ 2 * K) :
    (rho n (2 * K) (a, s) < rho n (2 * K) (b, t) ∧ ∃ x ∈ Pn n, LL n (2 * K) (b, t) x = 0 ∧ LL n (2 * K) (a, s) x = 0 ∧
      ∀ j ∈ II n (2 * K), rho n (2 * K) j < rho n (2 * K) (a, s) → LL n (2 * K) j x ≠ 0) ↔ QE n K a s b t := by
  have hk : 0 < 2 * K := by omega
  have big : ∀ c r, ¬ 2 * r = 2 * K → n ≤ rho n (2 * K) (c, r) := by
    intro c r h; rw [rho_n h]; have := Nat.zero_le (c * (2 * K + 1)); omega
  by_cases c1 : 2 * s = 2 * K
  · obtain rfl : s = K := by omega
    rw [rho_c c1]
    by_cases c2 : 2 * t = 2 * s
    · obtain rfl : t = s := by omega
      rw [rho_c c2]
      have q : QE n t a t b t ↔ (a = 0 ∧ 0 < b) := by unfold QE; omega
      rw [q]
      constructor
      · rintro ⟨h, x, hx, h1, h2, h3⟩
        refine ⟨?_, by omega⟩
        by_contra h0
        have x0 : x = 0 := uniq (ne_of_lt h) ha hb h2 h1 (LL_K a) (LL_K b)
        refine h3 (0, t) (mem_II.2 ⟨by omega, hs⟩) (by rw [rho_c c1]; omega) ?_
        rw [x0]; exact LL_K 0
      · rintro ⟨rfl, h⟩
        exact ⟨h, 0, zero_mem hn, LL_K b, LL_K 0, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · have q : QE n s a s b t ↔ a ≠ b := by unfold QE; omega
      rw [q]
      constructor
      · rintro ⟨h, x, hx, h1, h2, h3⟩ rfl
        exact c2 (by rw [para hn hk h1 h2])
      · intro hab
        obtain ⟨x, h1, h2⟩ := cross_ex (k := 2 * s) s t hab ha hb
        have hx : x ∈ Pn n := by
          rcases lt_or_gt_of_ne hab with h | h
          · exact (cross_mem hn hk h hb hs ht h1 h2).2 (by unfold VV; omega)
          · exact (cross_mem hn hk h ha ht hs h2 h1).2 (by unfold VV; omega)
        refine ⟨by have := big b t c2; omega, x, hx, h2, h1, ?_⟩
        rintro ⟨c, r⟩ hj hr h3
        have c3 : 2 * r = 2 * s := by
          by_contra c3; have := big c r c3; omega
        obtain rfl : r = s := by omega
        rw [rho_c c3] at hr
        have x0 : x = 0 := uniq (ne_of_lt hr) (by omega) ha h3 h1 (LL_K c) (LL_K a)
        rw [x0] at h2
        exact c2 (by rw [para hn hk h2 (LL_K b)])
  · by_cases c2 : 2 * t = 2 * K
    · have q : ¬ QE n K a s b t := by unfold QE; omega
      refine ⟨fun h => ?_, fun h => absurd h q⟩
      have := big a s c1; have h1 := h.1
      rw [rho_c c2] at h1; omega
    have q : QE n K a s b t ↔ (a < b ∧ ¬ VV n (2 * K) a s b t ∧ ¬ ((a + b) % 2 = 0 ∧ s + t = 2 * K) ∧
        ¬ ((a + b + n) % 2 = 0 ∧ s = t) ∧ ¬ (3 * (b - a) = n ∧ b ≤ 2 * a ∧ s ≤ t + K ∧ t ≤ s + K)) := by
      unfold QE; simp only [c1, c2, false_and, false_or, true_and, not_false_iff]
    rw [q, rho_lt hs ht c1 c2]
    constructor
    · rintro ⟨h, x, hx, h1, h2, h3⟩
      have hab : a < b := by
        rcases h with h | ⟨rfl, h⟩
        · exact h
        · exact absurd (para hn hk h1 h2) (by omega)
      have hcen : ∀ c, c < n → LL n (2 * K) (c, K) x ≠ 0 := fun c hc =>
        h3 (c, K) (mem_II.2 ⟨hc, by omega⟩) (by rw [rho_c rfl]; have := big a s c1; omega)
      refine ⟨hab, (cross_mem hn hk hab hb hs ht h2 h1).1 hx, ?_, ?_, ?_⟩
      · rintro ⟨g1, g2⟩
        obtain ⟨c, hc⟩ : ∃ c, a + b = 2 * c := ⟨(a + b) / 2, by omega⟩
        refine hcen c (by omega) (inv_b hn (a := a) (c := b) (by omega) (by omega) hb ?_ h2 h1)
        unfold Rel
        rw [show (b : ℤ) - c = c - a by omega, show (2 * (t : ℤ) - (2 * K : ℕ)) = -(2 * (s : ℤ) - (2 * K : ℕ)) by push_cast; omega]
        push_cast; ring
      · rintro ⟨g1, rfl⟩
        by_cases g3 : a + b < n
        · obtain ⟨c, hc⟩ : ∃ c, a + b + n = 2 * c := ⟨(a + b + n) / 2, by omega⟩
          refine hcen c (by omega) (inv_c hn (a := a) (b := b) hab hb ?_ h2 h1)
          unfold Rel
          rw [show (n : ℤ) - (c - a) = c - b by omega]
          push_cast; ring
        · obtain ⟨c, hc⟩ : ∃ c, a + b = n + 2 * c := ⟨(a + b - n) / 2, by omega⟩
          refine hcen c (by omega) (inv_a hn (b := a) (c := b) hab hb ?_ h2 h1)
          unfold Rel
          rw [show (n : ℤ) - (b - c) = a - c by omega]
          push_cast; ring
      · rintro ⟨g1, g2, g3, g4⟩
        obtain ⟨c, hc⟩ : ∃ c, c + b = 2 * a := ⟨2 * a - b, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r, r + t = K + s := ⟨K + s - t, by omega⟩
        refine h3 (c, r) (mem_II.2 ⟨by omega, by omega⟩) ?_ (inv_a hn (b := a) (c := b) hab hb ?_ h2 h1)
        · by_cases c3 : 2 * r = 2 * K
          · rw [rho_c c3]; have := big a s c1; omega
          · rw [rho_lt (by omega) hs c3 c1]; left; omega
        · unfold Rel
          rw [show (n : ℤ) - (b - c) = b - a by omega, show (a : ℤ) - c = b - a by omega,
            show (r : ℤ) = K + s - t by omega]
          push_cast; ring
    · rintro ⟨hab, hv, g1, g2, g3⟩
      obtain ⟨x, h1, h2⟩ := cross_ex (k := 2 * K) s t hab.ne ha hb
      refine ⟨Or.inl hab, x, (cross_mem hn hk hab hb hs ht h1 h2).2 hv, h2, h1, ?_⟩
      rintro ⟨c, r⟩ hj hr h3
      obtain ⟨hc, hr'⟩ := mem_II.1 hj
      by_cases c3 : 2 * r = 2 * K
      · obtain rfl : r = K := by omega
        have n1 : c ≠ a := by rintro rfl; exact c1 (by rw [para hn hk h1 h3])
        have n2 : c ≠ b := by rintro rfl; exact c2 (by rw [para hn hk h2 h3])
        rcases lt_or_gt_of_ne n1 with n1 | n1
        · have := classify (by omega) (by omega) (by omega) (by omega) (conc hn hk h3 h1 h2)
          omega
        · rcases lt_or_gt_of_ne n2 with n2 | n2
          · have := classify (by omega) (by omega) (by omega) (by omega) (conc hn hk h1 h3 h2)
            omega
          · have := classify (by omega) (by omega) (by omega) (by omega) (conc hn hk h1 h2 h3)
            omega
      · rw [rho_lt hr' hs c3 c1] at hr
        rcases hr with hr | ⟨rfl, hr⟩
        · have := classify (by omega) (by omega) (by omega) (by omega) (conc hn hk h3 h1 h2)
          omega
        · exact absurd (para hn hk h3 h1) (by omega)

theorem T_val {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) (Q : ℕ → ℕ → ℕ → ℕ → Prop)
    (hQ : ∀ {a s b t : ℕ}, a < n → s ≤ k → b < n → t ≤ k →
      ((rho n k (a, s) < rho n k (b, t) ∧ ∃ x ∈ Pn n, LL n k (b, t) x = 0 ∧ LL n k (a, s) x = 0 ∧
      ∀ j ∈ II n k, rho n k j < rho n k (a, s) → LL n k j x ≠ 0) ↔ Q a s b t)) :
    (T n k : ℤ) = 1 + n * (k + 1) + ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range n,
      ∑ t ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1), ind (Q a s b t) := by
  rw [← reorg, T_eq hn hk]
  have e : ∀ e ∈ II n k, (Nat.card {i // i ∈ II n k ∧
    rho n k i < rho n k e ∧ ∃ x ∈ Pn n, LL n k e x = 0 ∧ LL n k i x = 0 ∧
      ∀ j ∈ II n k, rho n k j < rho n k i → LL n k j x ≠ 0}) =
      Nat.card {i : ℕ × ℕ // i ∈ Finset.range n ×ˢ Finset.range (k + 1) ∧ Q i.1 i.2 e.1 e.2} := by
    rintro ⟨b, t⟩ he
    obtain ⟨hb, ht⟩ := mem_II.1 he
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    rintro ⟨a, s⟩
    refine and_congr_right fun hi => ?_
    obtain ⟨ha, hs⟩ := mem_II.1 hi
    exact hQ ha hs hb ht
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl e]
  push_cast
  simp only [Finset.sum_const, II, Finset.card_product, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

theorem T_odd {n k : ℕ} (hn : 3 ≤ n) (ho : k % 2 = 1) :
    2 * (T n k : ℤ) = ((n : ℤ) ^ 2 - n) * k ^ 2 + 2 * (n : ℤ) ^ 2 * k + ((n : ℤ) ^ 2 - 3 * n + 2) := by
  rw [T_val hn (by omega) _ (odd_G hn ho)]
  linear_combination count_odd hn (show 0 < k by omega)

theorem T_even {n K : ℕ} (hn : 3 ≤ n) (hK : 0 < K) (h6 : ¬ 6 ∣ n ∨ K = 1) :
    2 * (T n (2 * K) : ℤ) = ((n : ℤ) ^ 2 - n) * (2 * K) ^ 2 + 2 * (((n / 2 : ℕ) : ℤ) + 1) * n * (2 * K)
      - 2 * (K * (K - 1)) * (if 3 ∣ n then (n : ℤ) else 0) := by
  rw [T_val hn (by omega) _ (even_G hn hK h6)]
  have h := count_even hn hK h6
  have e : (((n - 1) / 2 : ℕ) : ℤ) = n - 1 - ((n / 2 : ℕ) : ℤ) := by omega
  rw [e] at h
  push_cast at h ⊢
  linear_combination h
end OMA.P_oeis_a356799_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a356799_c2.main := by
  intro n hn
  refine ⟨fun k _ hk => OMA.P_oeis_a356799_c2.T_odd hn (Nat.odd_iff.1 hk), ?_, ?_, ?_⟩
  · intro k h1 hk h3
    obtain ⟨K, rfl⟩ := hk.two_dvd
    have := OMA.P_oeis_a356799_c2.T_even (K := K) hn (by omega) (Or.inl (by omega))
    rw [if_neg (by omega)] at this
    push_cast at this ⊢
    linear_combination this
  · intro k h1 hk h3
    obtain ⟨K, rfl⟩ := hk.two_dvd
    have := OMA.P_oeis_a356799_c2.T_even (K := K) hn (by omega) (Or.inl (by omega))
    rw [if_pos (by omega)] at this
    have e : 2 * ((n / 2 : ℕ) : ℤ) = n - 1 := by omega
    push_cast at this e ⊢
    linear_combination 2 * this + 4 * (n : ℤ) * K * e
  · have := OMA.P_oeis_a356799_c2.T_even (K := 1) hn (by omega) (Or.inr rfl)
    have e : 3 * n / 2 = n + n / 2 := by omega
    rw [e]
    have h2 : 2 * (T n 2 : ℤ) = 2 * ((2 * (n + n / 2) * n : ℕ) : ℤ) := by
      simp only [Nat.cast_one, mul_one, sub_self, mul_zero, zero_mul, sub_zero] at this
      push_cast at this ⊢
      linear_combination this
    have h3 := mul_left_cancel₀ (two_ne_zero) h2
    exact_mod_cast h3
