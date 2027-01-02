import OMAStatements.S_mo_509998_c2
import Mathlib

/-!
Proof of mo-509998-c2. Source of the argument: the comments at https://mathoverflow.net/questions/509998
(half of the Euler characteristic in even dimension; connected sums with a closed manifold of Euler characteristic
larger than 2 in odd dimension). The combinatorial details are worked out here.
Part 1: double count of the Euler characteristics of all links. Part 2: connected sum of W with X along a facet; X is
first subdivided by a tube so that the facet has only new vertices. Part 3: X is a 9-vertex triangulation of the complex
projective plane (Kuehnel and Banchoff); every link is reduced to the boundary of a simplex by explicit bistellar flips.
-/

open OMA.S_mo_509998_c2 Finset

namespace OMA.P509998

def ee (K : Finset (Finset ℕ)) : ℤ := ∑ s ∈ K, (-1) ^ s.card

lemma euler_eq {K : Finset (Finset ℕ)} (h : ∅ ∈ K) : euler K = 1 - ee K := by
  unfold euler ee
  rw [← Finset.add_sum_erase K _ h]
  simp [pow_succ, Finset.sum_neg_distrib]

lemma sum_toggle (A : Finset (Finset ℕ)) (x : ℕ) (h : ∀ t ∈ A, x ∉ t → insert x t ∈ A)
    (h' : ∀ t ∈ A, x ∈ t → t.erase x ∈ A) : ∑ t ∈ A, (-1 : ℤ) ^ t.card = 0 := by
  refine Finset.sum_involution (fun t _ => if x ∈ t then t.erase x else insert x t) ?_ ?_ ?_ ?_
  · intro t ht
    by_cases hx : x ∈ t
    · have := Finset.card_erase_add_one hx
      simp only [hx, if_true]
      rw [← this, pow_succ]; ring
    · simp only [hx, if_false]
      rw [Finset.card_insert_of_notMem hx, pow_succ]; ring
  · intro t ht _
    by_cases hx : x ∈ t
    · simp only [hx, if_true]
      intro e; rw [← e] at hx; simp at hx
    · simp only [hx, if_false]
      intro e; rw [← e] at hx; simp at hx
  · intro t ht
    by_cases hx : x ∈ t
    · simp only [hx, if_true]; exact h' t ht hx
    · simp only [hx, if_false]; exact h t ht hx
  · intro t ht
    by_cases hx : x ∈ t
    · simp [hx, Finset.insert_erase]
    · simp [hx]

lemma ee_image (K : Finset (Finset ℕ)) (f : ℕ → ℕ) (hf : Function.Injective f) :
    ee (K.image (Finset.image f)) = ee K := by
  unfold ee
  rw [Finset.sum_image (fun a _ b _ h => Finset.image_injective hf h)]
  simp [Finset.card_image_of_injective _ hf]

lemma notMem_of {K : Finset (Finset ℕ)} (hK : IsComplex K) {v : ℕ} (hv : {v} ∉ K) {t : Finset ℕ}
    (ht : t ∈ K) : v ∉ t := fun h => hv (hK.2 t ht _ (by simpa using h))

lemma mem_stellar {K : Finset (Finset ℕ)} {s : Finset ℕ} {v : ℕ} {t : Finset ℕ} :
    t ∈ stellar K s v ↔ (t ∈ K ∧ ¬ s ⊆ t) ∨ ∃ a ∈ K, (¬ s ⊆ a ∧ a ∪ s ∈ K) ∧ insert v a = t := by
  simp [stellar, and_assoc]

lemma ee_stellar (K : Finset (Finset ℕ)) (s : Finset ℕ) (v : ℕ) (hK : IsComplex K) (hs : s ∈ K)
    (hne : s.Nonempty) (hv : {v} ∉ K) : ee (stellar K s v) = ee K := by
  obtain ⟨x, hx⟩ := hne
  have key : ∑ t ∈ K.filter (fun t => t ∪ s ∈ K), (-1 : ℤ) ^ t.card = 0 := by
    apply sum_toggle _ x
    · intro t ht hxt
      rw [mem_filter] at ht ⊢
      refine ⟨hK.2 _ ht.2 _ ?_, ?_⟩
      · intro y hy; simp only [mem_insert, mem_union] at hy ⊢
        rcases hy with rfl | hy
        · exact Or.inr hx
        · exact Or.inl hy
      · have : insert x t ∪ s = t ∪ s := by
          ext y; simp only [mem_insert, mem_union]
          constructor
          · rintro ((rfl | h) | h) <;> simp_all
          · rintro (h | h) <;> simp_all
        rw [this]; exact ht.2
    · intro t ht hxt
      rw [mem_filter] at ht ⊢
      refine ⟨hK.2 _ ht.1 _ (erase_subset _ _), ?_⟩
      have : t.erase x ∪ s = t ∪ s := by
        ext y; simp only [mem_erase, mem_union]
        by_cases hy : y = x
        · subst hy; simp [hx]
        · simp [hy]
      rw [this]; exact ht.2
  unfold ee stellar
  rw [Finset.sum_union, Finset.sum_image]
  · have h1 : ∑ t ∈ K.filter (fun t => ¬ s ⊆ t ∧ t ∪ s ∈ K), (-1 : ℤ) ^ (insert v t).card
        = - ∑ t ∈ K.filter (fun t => ¬ s ⊆ t ∧ t ∪ s ∈ K), (-1 : ℤ) ^ t.card := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      rw [mem_filter] at ht
      rw [Finset.card_insert_of_notMem (notMem_of hK hv ht.1), pow_succ]; ring
    have h2 : ∑ t ∈ K.filter (fun t => t ∪ s ∈ K), (-1 : ℤ) ^ t.card
        = ∑ t ∈ K.filter (fun t => s ⊆ t), (-1 : ℤ) ^ t.card
          + ∑ t ∈ K.filter (fun t => ¬ s ⊆ t ∧ t ∪ s ∈ K), (-1 : ℤ) ^ t.card := by
      rw [← Finset.sum_union]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext t; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨a, b⟩
          by_cases h : s ⊆ t
          · exact Or.inl ⟨a, h⟩
          · exact Or.inr ⟨a, h, b⟩
        · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
          · refine ⟨a, ?_⟩; rw [Finset.union_eq_left.2 b]; exact a
          · exact ⟨a, c⟩
      · rw [Finset.disjoint_left]; intro t h1 h2
        rw [mem_filter] at h1 h2; exact h2.2.1 h1.2
    have h3 := Finset.sum_filter_add_sum_filter_not K (fun t => s ⊆ t) (fun t => (-1 : ℤ) ^ t.card)
    rw [h1]; linarith
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    have h1 := notMem_of hK hv ha.1
    have h2 := notMem_of hK hv hb.1
    rw [← Finset.erase_insert h1, hab, Finset.erase_insert h2]
  · rw [Finset.disjoint_left]; intro t h1 h2
    rw [mem_filter] at h1; rw [mem_image] at h2
    obtain ⟨a, _, rfl⟩ := h2
    exact notMem_of hK hv h1.1 (mem_insert_self _ _)

lemma ee_equiv {K L : Finset (Finset ℕ)} (h : PLEquiv K L) : ee K = ee L := by
  induction h with
  | refl K => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | rename K f hf => exact (ee_image K f hf).symm
  | subdivide K s v hK hs hne hv => exact (ee_stellar K s v hK hs hne hv).symm

lemma nontriv_equiv {K L : Finset (Finset ℕ)} (h : PLEquiv K L) :
    (∃ s ∈ K, s.Nonempty) ↔ (∃ s ∈ L, s.Nonempty) := by
  induction h with
  | refl K => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | rename K f hf => simp
  | subdivide K s v hK hs hne hv =>
    refine ⟨fun _ => ⟨{v}, ?_, by simp⟩, fun _ => ⟨s, hs, hne⟩⟩
    rw [mem_stellar]
    refine Or.inr ⟨∅, hK.1, ⟨?_, by simpa using hs⟩, by simp⟩
    intro h; rw [Finset.subset_empty] at h; simp [h] at hne

/-- boundary of the simplex on the vertex set `T` -/
def sph (T : Finset ℕ) : Finset (Finset ℕ) := T.powerset.erase T

lemma mem_sph {T t : Finset ℕ} : t ∈ sph T ↔ t ⊆ T ∧ t ≠ T := by
  simp [sph, and_comm]

lemma ee_powerset {T : Finset ℕ} (h : T.Nonempty) : ee T.powerset = 0 := by
  obtain ⟨x, hx⟩ := h
  apply sum_toggle _ x
  · intro t ht _; rw [mem_powerset] at ht ⊢; exact insert_subset hx ht
  · intro t ht _; rw [mem_powerset] at ht ⊢; exact (erase_subset _ _).trans ht

lemma ee_erase {K : Finset (Finset ℕ)} {s : Finset ℕ} (h : s ∈ K) :
    ee (K.erase s) = ee K - (-1) ^ s.card := by
  unfold ee; rw [← Finset.add_sum_erase K _ h]; ring

lemma ee_sph {T : Finset ℕ} (h : T.Nonempty) : ee (sph T) = - (-1) ^ T.card := by
  unfold sph; rw [ee_erase (by simp), ee_powerset h]; ring

lemma ee_sphere {k : ℕ} {L : Finset (Finset ℕ)} (h : IsPLSphere k L) : ee L = (-1) ^ k := by
  rw [ee_equiv h]
  have := ee_sph (T := range (k + 1)) (by simp)
  unfold sph at this
  rw [this, card_range, pow_succ]; ring

lemma ee_ball {k : ℕ} {L : Finset (Finset ℕ)} (h : IsPLBall k L) : ee L = 0 := by
  rw [ee_equiv h.2]
  exact ee_powerset (by simpa using (by have := h.1; omega : k ≠ 0))

lemma sphere_not_ball {k k' : ℕ} {L : Finset (Finset ℕ)} (h : IsPLSphere k L) : ¬ IsPLBall k' L := by
  intro h'
  have h1 := ee_sphere h
  rw [ee_ball h'] at h1
  exact (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0)) h1.symm

lemma mem_link {K : Finset (Finset ℕ)} (hK : IsComplex K) {s t : Finset ℕ} :
    t ∈ link K s ↔ Disjoint t s ∧ t ∪ s ∈ K := by
  unfold link; rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hK.2 _ h.2 _ subset_union_left, h⟩⟩

lemma link_complex {K : Finset (Finset ℕ)} (hK : IsComplex K) {s : Finset ℕ} (hs : s ∈ K) :
    IsComplex (link K s) := by
  constructor
  · rw [mem_link hK]; simpa using hs
  · intro a ha t ht
    rw [mem_link hK] at ha ⊢
    exact ⟨Finset.disjoint_of_subset_left ht ha.1, hK.2 _ ha.2 _ (union_subset_union_left ht)⟩

/-- closed manifold, by spheres only -/
def ClosedM (d : ℕ) (Z : Finset (Finset ℕ)) : Prop :=
  IsComplex Z ∧ ∀ s ∈ Z, s.Nonempty → s.card ≤ d + 1 ∧ IsPLSphere (d + 1 - s.card) (link Z s)

lemma closedM_iff {d : ℕ} {Z : Finset (Finset ℕ)} :
    ClosedM d Z ↔ (IsPLManifold d Z ∧ boundary d Z = {∅}) := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun s hs hne => ⟨(h.2 s hs hne).1, Or.inl (h.2 s hs hne).2⟩⟩, ?_⟩
    ext s
    simp only [boundary, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hs, h' | h'⟩
      · exact h'
      · by_contra hne
        exact sphere_not_ball (h.2 s hs (nonempty_iff_ne_empty.2 hne)).2 h'
    · rintro rfl; exact ⟨h.1.1, Or.inl rfl⟩
  · rintro ⟨h, hb⟩
    refine ⟨h.1, fun s hs hne => ⟨(h.2 s hs hne).1, ?_⟩⟩
    rcases (h.2 s hs hne).2 with h' | h'
    · exact h'
    · have : s ∈ boundary d Z := by
        simp only [boundary, mem_filter]; exact ⟨hs, Or.inr h'⟩
      rw [hb, mem_singleton] at this
      simp [this] at hne

lemma ee_link (W : Finset (Finset ℕ)) (hW : IsComplex W) (r : Finset ℕ) :
    ee (link W r) = ∑ t ∈ W.filter (fun t => r ⊆ t), (-1 : ℤ) ^ (t.card + r.card) := by
  unfold ee
  refine Finset.sum_nbij' (fun t => t ∪ r) (fun t => t \ r) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [mem_link hW] at ht; rw [mem_filter]; exact ⟨ht.2, subset_union_right⟩
  · intro t ht; rw [mem_filter] at ht; rw [mem_link hW]
    exact ⟨sdiff_disjoint, by rw [sdiff_union_of_subset ht.2]; exact ht.1⟩
  · intro t ht; rw [mem_link hW] at ht; exact union_sdiff_cancel_right ht.1
  · intro t ht; rw [mem_filter] at ht; exact sdiff_union_of_subset ht.2
  · intro t ht; rw [mem_link hW] at ht
    rw [card_union_of_disjoint ht.1, add_assoc, pow_add, ← two_mul, pow_mul]; simp

lemma sum_ee_link (W : Finset (Finset ℕ)) (hW : IsComplex W) :
    ∑ r ∈ W.erase ∅, ee (link W r) = euler W := by
  simp_rw [ee_link W hW]
  rw [Finset.sum_comm' (t' := W) (s' := fun t => t.powerset.erase ∅)]
  · rw [euler_eq hW.1]
    have h : ∀ t ∈ W, ∑ r ∈ t.powerset.erase ∅, (-1 : ℤ) ^ (t.card + r.card)
        = (if t = ∅ then 1 else 0) - (-1) ^ t.card := by
      intro t _
      simp_rw [pow_add]
      rw [← Finset.mul_sum]
      have h1 := ee_erase (K := t.powerset) (s := ∅) (by simp)
      unfold ee at h1
      rw [h1]
      by_cases ht : t = ∅
      · subst ht; simp
      · have h2 := ee_powerset (nonempty_iff_ne_empty.2 ht)
        unfold ee at h2; rw [h2]; simp [ht]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
    simp [hW.1, ee]
  · intro r t
    simp only [mem_erase, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨a, b⟩, c, e⟩; exact ⟨⟨a, e⟩, c⟩
    · rintro ⟨⟨a, e⟩, c⟩; exact ⟨⟨a, hW.2 _ c _ e⟩, c, e⟩

lemma euler_sum (K : Finset (Finset ℕ)) : ∑ s ∈ K.erase ∅, (-1 : ℤ) ^ s.card = - euler K := by
  unfold euler; rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro s _; rw [pow_succ]; ring

lemma half {d : ℕ} (hd : Odd d) {W : Finset (Finset ℕ)} (hW : IsPLManifold d W) :
    2 * euler W = euler (boundary d W) := by
  classical
  have h1 := sum_ee_link W hW.1
  have h2 : ∀ r ∈ W.erase ∅, ee (link W r) = (-1) ^ r.card -
      (if r ∈ boundary d W then (-1) ^ r.card else 0) := by
    intro r hr
    rw [mem_erase] at hr
    obtain ⟨hc, h⟩ := hW.2 r hr.2 (nonempty_iff_ne_empty.2 hr.1)
    rcases h with h | h
    · have hb : r ∉ boundary d W := by
        simp only [boundary, mem_filter, not_and, not_or]
        exact fun _ => ⟨hr.1, sphere_not_ball h⟩
      rw [if_neg hb, ee_sphere h, sub_zero]
      have he : Even (d + 1) := hd.add_one
      have : (-1 : ℤ) ^ (d + 1 - r.card) * (-1) ^ r.card = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hc, he.neg_one_pow]
      have h3 : (-1 : ℤ) ^ r.card * (-1) ^ r.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      calc (-1 : ℤ) ^ (d + 1 - r.card) = (-1 : ℤ) ^ (d + 1 - r.card) * ((-1) ^ r.card * (-1) ^ r.card) := by
            rw [h3, mul_one]
        _ = _ := by rw [← mul_assoc, this, one_mul]
    · have hb : r ∈ boundary d W := by
        simp only [boundary, mem_filter]; exact ⟨hr.2, Or.inr h⟩
      rw [if_pos hb, ee_ball h, sub_self]
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, euler_sum, ← Finset.sum_filter] at h1
  have h3 : (W.erase ∅).filter (fun r => r ∈ boundary d W) = (boundary d W).erase ∅ := by
    ext r; simp only [mem_filter, mem_erase, boundary]; tauto
  rw [h3, euler_sum] at h1
  linarith

lemma empty_mem_boundary {d : ℕ} {W : Finset (Finset ℕ)} (hW : IsComplex W) : ∅ ∈ boundary d W := by
  simp only [boundary, mem_filter]; exact ⟨hW.1, Or.inl trivial⟩

lemma euler_equiv {K L : Finset (Finset ℕ)} (hK : ∅ ∈ K) (hL : ∅ ∈ L) (h : PLEquiv K L) :
    euler K = euler L := by
  rw [euler_eq hK, euler_eq hL, ee_equiv h]

lemma part1 (n : ℕ) (M : Finset (Finset ℕ)) (hn : Even n) (hM : IsClosedConnectedManifold n M)
    (W : Finset (Finset ℕ)) (h : IsNullbordism n M W) : 2 * euler W = euler M := by
  rw [half hn.add_one h.1]
  exact euler_equiv (empty_mem_boundary h.1.1) hM.1.1.1 h.2.2

lemma stellar_facet {K : Finset (Finset ℕ)} (hK : IsComplex K) {s : Finset ℕ} {v : ℕ} (hs : s ∈ K)
    (hmax : ∀ t ∈ K, s ⊆ t → t = s) :
    stellar K s v = K.erase s ∪ (sph s).image (insert v) := by
  ext t
  rw [mem_stellar, mem_union, mem_erase, mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨a, ha, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨fun e => h2 (e ▸ Subset.refl _), h1⟩
    · refine Or.inr ⟨a, ?_, rfl⟩
      have := hmax _ h2 subset_union_right
      rw [Finset.union_eq_right] at this
      rw [mem_sph]; exact ⟨this, fun e => h1 (e ▸ Subset.refl _)⟩
  · rintro (⟨h1, h2⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨h2, fun h => h1 (hmax t h2 h)⟩
    · rw [mem_sph] at ha
      refine Or.inr ⟨a, hK.2 _ hs _ ha.1, ⟨fun h => ha.2 (Subset.antisymm ha.1 h), ?_⟩, rfl⟩
      rw [Finset.union_eq_right.2 ha.1]; exact hs

/-- replacing the facet `τ` by the rest of `C` does not change the PL type -/
def GoodS (τ : Finset ℕ) (U : Finset ℕ) (C : Finset (Finset ℕ)) : Prop :=
  ∀ S, IsComplex S → τ ∈ S → (∀ t ∈ S, t.card ≤ τ.card) → (∀ u ∈ U, {u} ∈ S → u ∈ τ) →
    PLEquiv S (S.erase τ ∪ C.erase τ)

lemma max_of_card {S : Finset (Finset ℕ)} {τ : Finset ℕ} (h : ∀ t ∈ S, t.card ≤ τ.card) :
    ∀ t ∈ S, τ ⊆ t → t = τ := fun t ht hs => (Finset.eq_of_subset_of_card_le hs (h t ht)).symm

lemma star_eq {S : Finset (Finset ℕ)} {τ : Finset ℕ} {b : ℕ} (hS : IsComplex S) (hτ : τ ∈ S)
    (hc : ∀ t ∈ S, t.card ≤ τ.card) (hb : b ∉ τ) :
    S.erase τ ∪ (sph (insert b τ)).erase τ = stellar S τ b := by
  rw [stellar_facet hS hτ (max_of_card hc)]
  ext t
  simp only [mem_union, mem_erase, mem_image, mem_sph]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · by_cases hbt : b ∈ t
      · refine Or.inr ⟨t.erase b, ⟨?_, ?_⟩, insert_erase hbt⟩
        · intro y hy; rw [mem_erase] at hy
          have := h2 hy.2; rw [mem_insert] at this
          exact this.resolve_left hy.1
        · intro e; apply h3; rw [← e, insert_erase hbt]
      · have : t ⊆ τ := fun y hy => by
          have h := h2 hy; rw [mem_insert] at h
          exact h.resolve_left (fun e => hbt (e ▸ hy))
        exact Or.inl ⟨h1, hS.2 _ hτ _ this⟩
  · rintro (h | ⟨a, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨fun e => hb (e ▸ mem_insert_self _ _), insert_subset_insert _ h1, ?_⟩
      intro e; apply h2
      have hba : b ∉ a := fun h => hb (h1 h)
      rw [← erase_insert hba, e, erase_insert hb]

lemma good1 {τ U : Finset ℕ} {b : ℕ} (hb : b ∉ τ) (hne : τ.Nonempty) (hU : b ∈ U) :
    GoodS τ U (sph (insert b τ)) := by
  intro S hS hτ hc hu
  rw [star_eq hS hτ hc hb]
  exact PLEquiv.subdivide S τ b hS hτ hne (fun h => hb (hu b hU h))

lemma glue_complex {S C : Finset (Finset ℕ)} {τ : Finset ℕ} (hS : IsComplex S) (hC : IsComplex C)
    (hne : τ.Nonempty) (hc : ∀ t ∈ S, t.card ≤ τ.card) (hc' : ∀ t ∈ C, t.card ≤ τ.card) :
    IsComplex (S.erase τ ∪ C.erase τ) := by
  constructor
  · simp [hS.1, hne.ne_empty.symm]
  · intro s hs t ht
    simp only [mem_union, mem_erase] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨fun e => h1 (max_of_card hc s h2 (e ▸ ht)), hS.2 _ h2 _ ht⟩
    · exact Or.inr ⟨fun e => h1 (max_of_card hc' s h2 (e ▸ ht)), hC.2 _ h2 _ ht⟩

lemma sph_complex {T : Finset ℕ} (h : T.Nonempty) : IsComplex (sph T) := by
  constructor
  · rw [mem_sph]; exact ⟨empty_subset _, h.ne_empty.symm⟩
  · intro s hs t ht; rw [mem_sph] at hs ⊢
    exact ⟨ht.trans hs.1, fun e => hs.2 (Subset.antisymm hs.1 (e ▸ ht))⟩

lemma sph_card {T t : Finset ℕ} (h : t ∈ sph T) : t.card < T.card := by
  rw [mem_sph] at h; exact card_lt_card (h.1.ssubset_of_ne h.2)

lemma good2 {φ U : Finset ℕ} {C : Finset (Finset ℕ)} {b v : ℕ} (hbφ : b ∈ φ) (hbU : b ∈ U)
    (hvU : v ∉ U) (hvφ : v ∉ φ) (hCU : ∀ u, {u} ∈ C → u ∈ U) (hC : IsComplex C)
    (h : GoodS φ U C) :
    GoodS (insert v (φ.erase b)) (insert v U) (C.erase φ ∪ (sph (insert v φ)).erase φ) := by
  intro S hS hτ hc hu
  set τ := insert v (φ.erase b) with hτd
  have hbv : b ≠ v := fun e => hvφ (e ▸ hbφ)
  have hbτ : b ∉ τ := by simp [hτd, hbv]
  have hcard : τ.card = φ.card := by
    rw [hτd, card_insert_of_notMem (by simp [hvφ]), card_erase_add_one hbφ]
  have hins : insert b τ = insert v φ := by
    rw [hτd, Finset.insert_comm, insert_erase hbφ]
  have hne : τ.Nonempty := ⟨v, by simp [hτd]⟩
  have hbS : {b} ∉ S := fun h => hbτ (hu b (mem_insert_of_mem hbU) h)
  have e1 := star_eq hS hτ hc hbτ
  have p1 : PLEquiv S (S.erase τ ∪ (sph (insert b τ)).erase τ) := by
    rw [e1]; exact PLEquiv.subdivide S τ b hS hτ hne hbS
  have hDc : ∀ t ∈ sph (insert b τ), t.card ≤ τ.card := by
    intro t ht; have := sph_card ht; rw [card_insert_of_notMem hbτ] at this; omega
  have hcS : IsComplex (S.erase τ ∪ (sph (insert b τ)).erase τ) :=
    glue_complex hS (sph_complex (by simp)) hne hc hDc
  have hφτ : φ ≠ τ := fun e => hbτ (e ▸ hbφ)
  have p2 := h _ hcS (by
      refine mem_union_right _ (mem_erase.2 ⟨hφτ, ?_⟩)
      rw [mem_sph, hins]
      exact ⟨subset_insert _ _, fun e => hvφ (e ▸ mem_insert_self _ _)⟩) (by
      intro t ht
      rw [← hcard]
      simp only [mem_union, mem_erase] at ht
      rcases ht with h | h
      · exact hc t h.2
      · exact hDc t h.2) (by
      intro u huU hmem
      have huv : u ≠ v := fun e => hvU (e ▸ huU)
      simp only [mem_union, mem_erase] at hmem
      rcases hmem with h | h
      · have h1 := hu u (mem_insert_of_mem huU) h.2
        rw [hτd, mem_insert] at h1
        exact mem_of_mem_erase (h1.resolve_left huv)
      · have h1 := (mem_sph.1 h.2).1
        rw [hins] at h1
        have h2 := h1 (mem_singleton_self u)
        rw [mem_insert] at h2; exact h2.resolve_left huv)
  refine (p1.trans p2).trans ?_
  rw [hins]
  have hφS : φ ∉ S := fun h => notMem_of hS hbS h hbφ
  have hτC : τ ∉ C := fun h => notMem_of hC (fun h => hvU (hCU v h)) h (by simp [hτd])
  have : (S.erase τ ∪ (sph (insert v φ)).erase τ).erase φ ∪ C.erase φ
      = S.erase τ ∪ (C.erase φ ∪ (sph (insert v φ)).erase φ).erase τ := by
    ext t
    simp only [mem_union, mem_erase]
    by_cases h1 : t = φ
    · subst h1; simp [hφS]
    · by_cases h2 : t = τ
      · subst h2; simp [hτC, h1]
      · simp only [h1, h2, ne_eq, not_false_eq_true, true_and]; tauto
  rw [this]; exact PLEquiv.refl _

section csum
variable {W Z : Finset (Finset ℕ)} {σ U : Finset ℕ}

lemma common (hW : IsComplex W) (hZ : IsComplex Z) (hU : ∀ u, {u} ∈ Z → u ∈ U)
    (hdis : ∀ u ∈ U, {u} ∈ W → u ∈ σ) {t : Finset ℕ} (h1 : t ∈ W) (h2 : t ∈ Z) : t ⊆ σ := fun u hu =>
  hdis u (hU u (hZ.2 _ h2 _ (by simpa using hu))) (hW.2 _ h1 _ (by simpa using hu))

lemma csum_key {d : ℕ} (hW : IsComplex W) (hZ : IsComplex Z) (hσW : σ ∈ W) (hσZ : σ ∈ Z)
    (hσ : σ.Nonempty)
    (hcW : ∀ t ∈ W, t.card ≤ σ.card) (hcZ : ∀ t ∈ Z, t.card ≤ σ.card)
    (hU : ∀ u, {u} ∈ Z → u ∈ U) (hdis : ∀ u ∈ U, {u} ∈ W → u ∈ σ)
    (hg : ∀ r ⊆ σ, r ≠ σ → r.Nonempty → GoodS (σ \ r) U (link Z r)) :
    ∀ r ∈ W.erase σ ∪ Z.erase σ, r.Nonempty →
      (r ∈ W ∧ PLEquiv (link W r) (link (W.erase σ ∪ Z.erase σ) r)) ∨
      (r ∉ W ∧ r ∈ Z ∧ link (W.erase σ ∪ Z.erase σ) r = link Z r) := by
  have hY := glue_complex hW hZ hσ hcW hcZ
  intro r hr hne
  by_cases hrσ : r ⊆ σ
  · left
    have hrne : r ≠ σ := by
      rintro rfl; simp at hr
    have hrW : r ∈ W := hW.2 _ hσW _ hrσ
    refine ⟨hrW, ?_⟩
    have hmem : σ \ r ∈ link W r := by
      rw [mem_link hW]; exact ⟨sdiff_disjoint, by rw [sdiff_union_of_subset hrσ]; exact hσW⟩
    have := hg r hrσ hrne hne (link W r) (link_complex hW hrW) hmem (by
        intro t ht; rw [mem_link hW] at ht
        have h1 := hcW _ ht.2
        rw [card_union_of_disjoint ht.1] at h1
        rw [card_sdiff_of_subset hrσ]; omega) (by
        intro u hu h; rw [mem_link hW] at h
        rw [mem_sdiff]
        exact ⟨hdis u hu (hW.2 _ h.2 _ subset_union_left), by simpa using h.1⟩)
    convert this using 1
    ext t
    rw [mem_link hY]
    simp only [mem_union, mem_erase, mem_link hW, mem_link hZ]
    have he : Disjoint t r → (t ∪ r = σ ↔ t = σ \ r) := by
      intro hd
      constructor
      · intro e; rw [← e, union_sdiff_cancel_right hd]
      · intro e; rw [e, sdiff_union_of_subset hrσ]
    constructor
    · rintro ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨fun e => h1 ((he hd).2 e), hd, h2⟩
      · exact Or.inr ⟨fun e => h1 ((he hd).2 e), hd, h2⟩
    · rintro (⟨h1, hd, h2⟩ | ⟨h1, hd, h2⟩)
      · exact ⟨hd, Or.inl ⟨fun e => h1 ((he hd).1 e), h2⟩⟩
      · exact ⟨hd, Or.inr ⟨fun e => h1 ((he hd).1 e), h2⟩⟩
  · have hne' : ∀ t : Finset ℕ, t ∪ r ≠ σ := fun t e => hrσ (e ▸ subset_union_right)
    by_cases hrW : r ∈ W
    · left
      refine ⟨hrW, ?_⟩
      have : link W r = link (W.erase σ ∪ Z.erase σ) r := by
        ext t
        rw [mem_link hY, mem_link hW]
        simp only [mem_union, mem_erase, hne' t, ne_eq, not_false_eq_true, true_and]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, Or.inl b⟩
        · rintro ⟨a, b | b⟩
          · exact ⟨a, b⟩
          · exact absurd (common hW hZ hU hdis hrW (hZ.2 _ b _ subset_union_right)) hrσ
      rw [← this]; exact PLEquiv.refl _
    · right
      have hrZ : r ∈ Z := by
        simp only [mem_union, mem_erase, hrW, and_false, false_or] at hr; exact hr.2
      refine ⟨hrW, hrZ, ?_⟩
      ext t
      rw [mem_link hY, mem_link hZ]
      simp only [mem_union, mem_erase, hne' t, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨a, b | b⟩
        · exact absurd (hW.2 _ b _ subset_union_right) hrW
        · exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨a, Or.inr b⟩

lemma csum_mfd {d : ℕ} (hW : IsPLManifold d W) (hZ : ClosedM d Z) (hσW : σ ∈ W) (hσZ : σ ∈ Z)
    (hσ : σ.card = d + 1)
    (hU : ∀ u, {u} ∈ Z → u ∈ U) (hdis : ∀ u ∈ U, {u} ∈ W → u ∈ σ)
    (hg : ∀ r ⊆ σ, r ≠ σ → r.Nonempty → GoodS (σ \ r) U (link Z r)) :
    IsPLManifold d (W.erase σ ∪ Z.erase σ) ∧
      boundary d (W.erase σ ∪ Z.erase σ) = boundary d W := by
  have hσn : σ.Nonempty := by rw [← card_pos]; omega
  have hcW : ∀ t ∈ W, t.card ≤ σ.card := by
    intro t ht
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp
    · rw [hσ]; exact (hW.2 t ht h).1
  have hcZ : ∀ t ∈ Z, t.card ≤ σ.card := by
    intro t ht
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp
    · rw [hσ]; exact (hZ.2 t ht h).1
  have hY := glue_complex hW.1 hZ.1 hσn hcW hcZ
  have key := csum_key (d := d) hW.1 hZ.1 hσW hσZ hσn hcW hcZ hU hdis hg
  refine ⟨⟨hY, ?_⟩, ?_⟩
  · intro r hr hne
    rcases key r hr hne with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, b⟩ := hW.2 r h1 hne
      refine ⟨a, ?_⟩
      rcases b with b | b
      · exact Or.inl (h2.symm.trans b)
      · exact Or.inr ⟨b.1, h2.symm.trans b.2⟩
    · obtain ⟨a, b⟩ := hZ.2 r h2 hne
      rw [h3]; exact ⟨a, Or.inl b⟩
  · ext r
    simp only [boundary, mem_filter]
    rcases r.eq_empty_or_nonempty with rfl | hne
    · simp [hY.1, hW.1.1]
    · have hr0 : r ≠ ∅ := hne.ne_empty
      simp only [hr0, false_or]
      constructor
      · rintro ⟨hr, hb⟩
        rcases key r hr hne with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact ⟨h1, hb.1, h2.trans hb.2⟩
        · rw [h3] at hb
          exact absurd hb (sphere_not_ball (hZ.2 r h2 hne).2)
      · rintro ⟨hr, hb⟩
        have hrσ : r ≠ σ := by
          rintro rfl
          have := hb.1; omega
        have hrY : r ∈ W.erase σ ∪ Z.erase σ := mem_union_left _ (mem_erase.2 ⟨hrσ, hr⟩)
        refine ⟨hrY, hb.1, ?_⟩
        rcases key r hrY hne with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact h2.symm.trans hb.2
        · exact absurd hr h1

lemma csum_conn (hW : IsComplex W) (hZ : IsComplex Z) (hσW : σ ∈ W) (hσZ : σ ∈ Z)
    (hσ : 3 ≤ σ.card) (cW : IsConnectedComplex W) (cZ : IsConnectedComplex Z) :
    IsConnectedComplex (W.erase σ ∪ Z.erase σ) := by
  have hW' : ∀ t ∈ W, t.card ≤ 2 → t ∈ W.erase σ ∪ Z.erase σ := fun t h1 h2 =>
    mem_union_left _ (mem_erase.2 ⟨fun e => by rw [e] at h2; omega, h1⟩)
  have hZ' : ∀ t ∈ Z, t.card ≤ 2 → t ∈ W.erase σ ∪ Z.erase σ := fun t h1 h2 =>
    mem_union_right _ (mem_erase.2 ⟨fun e => by rw [e] at h2; omega, h1⟩)
  obtain ⟨x, hx⟩ : σ.Nonempty := by rw [← card_pos]; omega
  have hxW : {x} ∈ W := hW.2 _ hσW _ (by simpa using hx)
  have hxZ : {x} ∈ Z := hZ.2 _ hσZ _ (by simpa using hx)
  have tW : ∀ u v, Relation.ReflTransGen (fun a b => {a, b} ∈ W) u v →
      Relation.ReflTransGen (fun a b => {a, b} ∈ W.erase σ ∪ Z.erase σ) u v := fun u v h =>
    Relation.ReflTransGen.mono (fun a b hab => hW' _ hab card_le_two) _ _ h
  have tZ : ∀ u v, Relation.ReflTransGen (fun a b => {a, b} ∈ Z) u v →
      Relation.ReflTransGen (fun a b => {a, b} ∈ W.erase σ ∪ Z.erase σ) u v := fun u v h =>
    Relation.ReflTransGen.mono (fun a b hab => hZ' _ hab card_le_two) _ _ h
  refine ⟨⟨x, hW' _ hxW (by simp)⟩, ?_⟩
  have h1 : ∀ u, {u} ∈ W.erase σ ∪ Z.erase σ →
      Relation.ReflTransGen (fun a b => {a, b} ∈ W.erase σ ∪ Z.erase σ) u x ∧
      Relation.ReflTransGen (fun a b => {a, b} ∈ W.erase σ ∪ Z.erase σ) x u := by
    intro u hu
    simp only [mem_union, mem_erase] at hu
    rcases hu with hu | hu
    · exact ⟨tW _ _ (cW.2 _ _ hu.2 hxW), tW _ _ (cW.2 _ _ hxW hu.2)⟩
    · exact ⟨tZ _ _ (cZ.2 _ _ hu.2 hxZ), tZ _ _ (cZ.2 _ _ hxZ hu.2)⟩
  intro u v hu hv
  exact (h1 u hu).1.trans (h1 v hv).2

lemma csum_ee (hW : IsComplex W) (hZ : IsComplex Z) (hσW : σ ∈ W) (hσZ : σ ∈ Z) (hσ : σ.Nonempty)
    (hU : ∀ u, {u} ∈ Z → u ∈ U) (hdis : ∀ u ∈ U, {u} ∈ W → u ∈ σ) :
    ee (W.erase σ ∪ Z.erase σ) = ee W + ee Z - (-1) ^ σ.card := by
  have h1 : ee (W.erase σ ∪ Z.erase σ) + ee (W.erase σ ∩ Z.erase σ) = ee (W.erase σ) + ee (Z.erase σ) :=
    Finset.sum_union_inter
  have h2 : W.erase σ ∩ Z.erase σ = sph σ := by
    ext t; rw [mem_sph]; simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨⟨a, b⟩, _, c⟩; exact ⟨common hW hZ hU hdis b c, a⟩
    · rintro ⟨a, b⟩; exact ⟨⟨b, hW.2 _ hσW _ a⟩, b, hZ.2 _ hσZ _ a⟩
  rw [h2, ee_sph hσ, ee_erase hσW, ee_erase hσZ] at h1
  linarith
end csum

lemma sphere_sph {k : ℕ} {T : Finset ℕ} (h : T.card = k + 1) : IsPLSphere k (sph T) := by
  classical
  let e := T.equivFinOfCardEq h
  let f : ℕ → ℕ := fun x => if hx : x ∈ T then (e ⟨x, hx⟩ : ℕ) else x + (k + 1)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f] at hxy
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp only [hx, hy, dif_pos] at hxy
      have := e.injective (Fin.ext hxy); simpa using this
    · simp only [hx, hy, dif_pos, dif_neg, not_false_eq_true] at hxy
      have := (e ⟨x, hx⟩).2; omega
    · simp only [hx, hy, dif_pos, dif_neg, not_false_eq_true] at hxy
      have := (e ⟨y, hy⟩).2; omega
    · simp only [hx, hy, dif_neg, not_false_eq_true] at hxy; omega
  have hT : T.image f = range (k + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; rw [mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [f, hx, dif_pos, mem_range]; exact (e ⟨x, hx⟩).2
    · rw [card_image_of_injective _ hf, h, card_range]
  have h2 : (sph T).image (Finset.image f) = (range (k + 1)).powerset.erase (range (k + 1)) := by
    change _ = sph (range (k + 1))
    ext s
    rw [mem_image, mem_sph, ← hT]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_sph] at ha
      exact ⟨image_subset_image ha.1, fun e => ha.2 (Finset.image_injective hf e)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, rfl⟩ := Finset.subset_image_iff.1 h1
      exact ⟨a, mem_sph.2 ⟨by exact_mod_cast ha, fun e => h2 (by rw [e])⟩, rfl⟩
  unfold IsPLSphere
  rw [← h2]; exact PLEquiv.rename _ f hf

lemma link_sph {T r : Finset ℕ} (hr : r ⊆ T) (hT : T.Nonempty) : link (sph T) r = sph (T \ r) := by
  ext t
  rw [mem_link (sph_complex hT), mem_sph, mem_sph]
  constructor
  · rintro ⟨hd, h1, h2⟩
    refine ⟨fun x hx => mem_sdiff.2 ⟨h1 (mem_union_left _ hx), fun h => (Finset.disjoint_left.1 hd) hx h⟩, ?_⟩
    rintro rfl; exact h2 (sdiff_union_of_subset hr)
  · rintro ⟨h1, h2⟩
    have hd : Disjoint t r := Finset.disjoint_of_subset_left h1 sdiff_disjoint
    refine ⟨hd, union_subset (h1.trans sdiff_subset) hr, ?_⟩
    intro e; apply h2; rw [← e, union_sdiff_cancel_right hd]

lemma closedM_sph {d : ℕ} {T : Finset ℕ} (h : T.card = d + 2) : ClosedM d (sph T) := by
  have hT : T.Nonempty := by rw [← card_pos]; omega
  refine ⟨sph_complex hT, fun s hs _ => ?_⟩
  have h1 := sph_card hs
  have h2 := (mem_sph.1 hs).1
  refine ⟨by omega, ?_⟩
  rw [link_sph h2 hT]
  apply sphere_sph
  rw [card_sdiff_of_subset h2]; omega

lemma conn_sph {T : Finset ℕ} (h : 3 ≤ T.card) : IsConnectedComplex (sph T) := by
  have key : ∀ t : Finset ℕ, t ⊆ T → t.card ≤ 2 → t ∈ sph T := fun t h1 h2 =>
    mem_sph.2 ⟨h1, fun e => by rw [e] at h2; omega⟩
  obtain ⟨x, hx⟩ : T.Nonempty := by rw [← card_pos]; omega
  refine ⟨⟨x, key _ (by simpa using hx) (by simp)⟩, fun u v hu hv => ?_⟩
  apply Relation.ReflTransGen.single
  have h1 := (mem_sph.1 hu).1; have h2 := (mem_sph.1 hv).1
  rw [singleton_subset_iff] at h1 h2
  exact key _ (by intro y hy; rw [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption)
    card_le_two

lemma exists_facet {d : ℕ} {W : Finset (Finset ℕ)} (hW : IsPLManifold d W) (hv : ∃ v, {v} ∈ W) :
    ∃ s ∈ W, s.card = d + 1 := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image W Finset.card ⟨_, hv⟩
  have hs1 : 1 ≤ s.card := by simpa using hmax _ hv
  have hne : s.Nonempty := by rw [← card_pos]; omega
  obtain ⟨hc, h⟩ := hW.2 s hs hne
  refine ⟨s, hs, ?_⟩
  by_contra hcon
  have hlink : ¬ ∃ t ∈ link W s, t.Nonempty := by
    rintro ⟨t, ht, htn⟩
    rw [mem_link hW.1] at ht
    have h1 := hmax _ ht.2
    rw [card_union_of_disjoint ht.1] at h1
    have := card_pos.2 htn; omega
  apply hlink
  rcases h with h | h
  · rw [nontriv_equiv h]
    refine ⟨{0}, ?_, by simp⟩
    change {0} ∈ sph _
    rw [mem_sph]; refine ⟨by simp, fun e => ?_⟩
    have := congrArg Finset.card e
    simp at this; omega
  · rw [nontriv_equiv h.2]
    refine ⟨{0}, ?_, by simp⟩
    have := h.1
    simp; omega

lemma mem_image_image {K : Finset (Finset ℕ)} {f : ℕ → ℕ} (hf : Function.Injective f) {s : Finset ℕ} :
    s.image f ∈ K.image (Finset.image f) ↔ s ∈ K := by
  rw [mem_image]
  exact ⟨fun ⟨a, ha, e⟩ => Finset.image_injective hf e ▸ ha, fun h => ⟨s, h, rfl⟩⟩

lemma singleton_image {K : Finset (Finset ℕ)} {f : ℕ → ℕ} (hf : Function.Injective f) {u : ℕ}
    (h : {u} ∈ K.image (Finset.image f)) : ∃ v, {v} ∈ K ∧ f v = u := by
  rw [mem_image] at h
  obtain ⟨a, ha, e⟩ := h
  have h1 : a.Nonempty := by rw [← Finset.image_nonempty (f := f), e]; simp
  obtain ⟨v, hv⟩ := h1
  have hfv : f v = u := by
    have := mem_image_of_mem f hv; rw [e] at this; simpa using this
  have hav : a = {v} := Finset.image_injective hf (by rw [e, image_singleton, hfv])
  exact ⟨v, hav ▸ ha, hfv⟩

lemma image_complex {K : Finset (Finset ℕ)} (hK : IsComplex K) (f : ℕ → ℕ) :
    IsComplex (K.image (Finset.image f)) := by
  constructor
  · rw [mem_image]; exact ⟨∅, hK.1, by simp⟩
  · intro s hs t ht
    rw [mem_image] at hs; obtain ⟨a, ha, rfl⟩ := hs
    obtain ⟨b, hb, rfl⟩ := Finset.subset_image_iff.1 ht
    exact mem_image_of_mem _ (hK.2 _ ha _ (by exact_mod_cast hb))

lemma closedM_image {d : ℕ} {X : Finset (Finset ℕ)} (hX : ClosedM d X) {f : ℕ → ℕ}
    (hf : Function.Injective f) : ClosedM d (X.image (Finset.image f)) := by
  refine ⟨image_complex hX.1 f, fun s hs hne => ?_⟩
  rw [mem_image] at hs
  obtain ⟨a, ha, rfl⟩ := hs
  rw [Finset.image_nonempty] at hne
  obtain ⟨h1, h2⟩ := hX.2 a ha hne
  rw [card_image_of_injective _ hf]
  refine ⟨h1, ?_⟩
  have : link (X.image (Finset.image f)) (a.image f) = (link X a).image (Finset.image f) := by
    ext t
    rw [mem_link (image_complex hX.1 f)]
    constructor
    · rintro ⟨hd, h⟩
      have ht := (image_complex hX.1 f).2 _ h t subset_union_left
      rw [mem_image] at ht
      obtain ⟨b, hb, rfl⟩ := ht
      refine mem_image_of_mem _ ?_
      rw [mem_link hX.1]
      rw [← Finset.image_union, mem_image_image hf] at h
      exact ⟨(Finset.disjoint_image hf).1 hd, h⟩
    · intro h
      rw [mem_image] at h
      obtain ⟨b, hb, rfl⟩ := h
      rw [mem_link hX.1] at hb
      rw [← Finset.image_union, mem_image_image hf]
      exact ⟨(Finset.disjoint_image hf).2 hb.1, hb.2⟩
  rw [this]
  exact (PLEquiv.rename _ f hf).symm.trans h2

lemma conn_image {X : Finset (Finset ℕ)} (hX : IsConnectedComplex X) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    IsConnectedComplex (X.image (Finset.image f)) := by
  obtain ⟨⟨v, hv⟩, h⟩ := hX
  refine ⟨⟨f v, by rw [mem_image]; exact ⟨_, hv, by simp⟩⟩, fun a b ha hb => ?_⟩
  obtain ⟨a', ha', rfl⟩ := singleton_image hf ha
  obtain ⟨b', hb', rfl⟩ := singleton_image hf hb
  refine Relation.ReflTransGen.lift f ?_ _ _ (h a' b' ha' hb')
  intro x y hxy
  change {f x, f y} ∈ X.image (Finset.image f)
  rw [mem_image]; exact ⟨_, hxy, by simp [image_insert]⟩

/-- Tube: a closed manifold of the same Euler characteristic with a tiny facet `σ` of new vertices. -/
lemma tiny {d : ℕ} (hd : 2 ≤ d) {X : Finset (Finset ℕ)} (hX : ClosedM d X) (cX : IsConnectedComplex X)
    {F0 V σ : Finset ℕ} (hF0 : F0 ∈ X) (hF0c : F0.card = d + 1) (hV : ∀ u, {u} ∈ X → u ∈ V)
    (hσ : σ.card = d + 1) (hσV : ∀ u ∈ σ, u ∉ V) :
    ∀ N : Finset ℕ, N ⊆ σ → ∃ Z F, ClosedM d Z ∧ IsConnectedComplex Z ∧ ee Z = ee X ∧ F ∈ Z ∧
      F.card = d + 1 ∧ N ⊆ F ∧ (∀ u, {u} ∈ Z → u ∈ V ∪ N) ∧
      ∀ r ⊆ F, r ≠ F → (∃ x ∈ r, x ∈ N) → GoodS (F \ r) (V ∪ N) (link Z r) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨X, F0, hX, cX, rfl, hF0, hF0c, empty_subset _, by simpa using hV, by simp⟩
  | insert v N hvN ih =>
    intro hN
    obtain ⟨Z, F, hZ, cZ, eZ, hFZ, hF, hNF, hVZ, hgood⟩ := ih ((subset_insert _ _).trans hN)
    have hvσ : v ∈ σ := hN (mem_insert_self _ _)
    have hvU : v ∉ V ∪ N := by simp [hvN, hσV v hvσ]
    have hFU : F ⊆ V ∪ N := fun u hu => hVZ u (hZ.1.2 _ hFZ _ (by simpa using hu))
    have hvF : v ∉ F := fun h => hvU (hFU h)
    obtain ⟨b, hbF, hbN⟩ : ∃ b ∈ F, b ∉ N := by
      by_contra hcon
      push Not at hcon
      have h1 : insert v F ⊆ σ := insert_subset hvσ (fun x hx => hN (mem_insert_of_mem (hcon x hx)))
      have h2 := card_le_card h1
      rw [card_insert_of_notMem hvF] at h2; omega
    have hbv : b ≠ v := fun e => hvF (e ▸ hbF)
    have hTc : (insert v F).card = d + 2 := by rw [card_insert_of_notMem hvF, hF]
    have hTn : (insert v F).Nonempty := ⟨v, by simp⟩
    have hD := closedM_sph hTc
    have hFD : F ∈ sph (insert v F) :=
      mem_sph.2 ⟨subset_insert _ _, fun e => hvF (e ▸ mem_insert_self _ _)⟩
    have hUD : ∀ u, {u} ∈ sph (insert v F) → u ∈ insert v F := fun u hu => by
      simpa using (mem_sph.1 hu).1
    have hdis : ∀ u ∈ insert v F, {u} ∈ Z → u ∈ F := fun u hu h => by
      rw [mem_insert] at hu
      exact hu.resolve_left (fun e => hvU (e ▸ hVZ u h))
    have hgD : ∀ r ⊆ F, r ≠ F → r.Nonempty → GoodS (F \ r) (insert v F) (link (sph (insert v F)) r) := by
      intro r hr hrne _
      rw [link_sph (hr.trans (subset_insert _ _)) hTn, insert_sdiff_of_notMem _ (fun h => hvF (hr h))]
      exact good1 (by simp [hvF]) (by
        rw [sdiff_nonempty]; exact fun h => hrne (Subset.antisymm hr h)) (by simp)
    have hZm := (closedM_iff.1 hZ).1
    have hcs := csum_mfd hZm hD hFZ hFD hF hUD hdis hgD
    have hFne : F.Nonempty := by rw [← card_pos]; omega
    have hcZ : ∀ t ∈ Z, t.card ≤ F.card := by
      intro t ht
      rcases t.eq_empty_or_nonempty with rfl | h
      · simp
      · rw [hF]; exact (hZ.2 t ht h).1
    have hcD : ∀ t ∈ sph (insert v F), t.card ≤ F.card := by
      intro t ht; have := sph_card ht; omega
    have hY := glue_complex hZ.1 hD.1 hFne hcZ hcD
    set τ := insert v (F.erase b) with hτ
    have hτc : τ.card = d + 1 := by
      rw [hτ, card_insert_of_notMem (by simp [hvF]), card_erase_add_one hbF, hF]
    have hbτ : b ∉ τ := by simp [hτ, hbv]
    have hinsτ : insert b τ = insert v F := by rw [hτ, Finset.insert_comm, insert_erase hbF]
    have hτD : τ ∈ sph (insert v F) := by
      rw [← hinsτ]
      exact mem_sph.2 ⟨subset_insert _ _, fun e => hbτ (e ▸ mem_insert_self _ _)⟩
    have hτF : τ ≠ F := fun e => hvF (e ▸ by simp [hτ])
    refine ⟨Z.erase F ∪ (sph (insert v F)).erase F, τ, ?_, ?_, ?_, ?_, hτc, ?_, ?_, ?_⟩
    · rw [closedM_iff]; exact ⟨hcs.1, hcs.2.trans (closedM_iff.1 hZ).2⟩
    · exact csum_conn hZ.1 hD.1 hFZ hFD (by omega) cZ (conn_sph (by omega))
    · rw [csum_ee hZ.1 hD.1 hFZ hFD hFne hUD hdis, ee_sph hTn, eZ, hTc, hF, pow_succ]; ring
    · exact mem_union_right _ (mem_erase.2 ⟨hτF, hτD⟩)
    · rw [hτ]; apply insert_subset_insert
      intro x hx; exact mem_erase.2 ⟨fun e => hbN (e ▸ hx), hNF hx⟩
    · intro u hu
      simp only [mem_union, mem_erase] at hu
      rw [union_insert, mem_insert]
      rcases hu with h | h
      · exact Or.inr (hVZ u h.2)
      · have := hUD u h.2; rw [mem_insert] at this
        exact this.imp id (fun h => hFU h)
    · intro r hr hrne hrN
      rw [union_insert]
      have hτr : (τ \ r).Nonempty := by
        rw [sdiff_nonempty]; exact fun h => hrne (Subset.antisymm hr h)
      have hbr : b ∉ r := fun h => hbτ (hr h)
      by_cases hvr : v ∈ r
      · have hl : link (Z.erase F ∪ (sph (insert v F)).erase F) r = sph (insert b (τ \ r)) := by
          rw [← insert_sdiff_of_notMem _ hbr, hinsτ, ← link_sph (by rw [← hinsτ]; exact hr.trans (subset_insert _ _)) hTn]
          have hrD : r ∈ sph (insert v F) := hD.1.2 _ hτD _ hr
          have hrY : r ∈ Z.erase F ∪ (sph (insert v F)).erase F :=
            mem_union_right _ (mem_erase.2 ⟨fun e => hvF (e ▸ hvr), hrD⟩)
          rcases csum_key (d := d) hZ.1 hD.1 hFZ hFD hFne hcZ hcD hUD hdis hgD r hrY ⟨v, hvr⟩ with h | h
          · exact absurd (hVZ v (hZ.1.2 _ h.1 _ (by simpa using hvr))) hvU
          · exact h.2.2
        rw [hl]
        exact good1 (by simp [hbτ]) hτr (mem_insert_of_mem (hFU hbF))
      · have hrF' : r ⊆ F.erase b := fun x hx => by
          have := hr hx; rw [hτ, mem_insert] at this
          exact this.resolve_left (fun e => hvr (e ▸ hx))
        have hrF : r ⊆ F := hrF'.trans (erase_subset _ _)
        have hrneF : r ≠ F := fun e => hbr (e ▸ hbF)
        have hg := hgood r hrF hrneF (by
          obtain ⟨x, hx, hxN⟩ := hrN
          rw [mem_insert] at hxN
          exact ⟨x, hx, hxN.resolve_left (fun e => hvr (e ▸ hx))⟩)
        have hrZ : r ∈ Z := hZ.1.2 _ hFZ _ hrF
        have hl : link (Z.erase F ∪ (sph (insert v F)).erase F) r =
            (link Z r).erase (F \ r) ∪ (sph (insert v (F \ r))).erase (F \ r) := by
          rw [← insert_sdiff_of_notMem _ hvr, ← link_sph (hrF.trans (subset_insert _ _)) hTn]
          ext t
          rw [mem_link hY]
          simp only [mem_union, mem_erase, mem_link hZ.1, mem_link hD.1]
          have he : Disjoint t r → (t ∪ r = F ↔ t = F \ r) := by
            intro hd
            constructor
            · intro e; rw [← e, union_sdiff_cancel_right hd]
            · intro e; rw [e, sdiff_union_of_subset hrF]
          constructor
          · rintro ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact Or.inl ⟨fun e => h1 ((he hd).2 e), hd, h2⟩
            · exact Or.inr ⟨fun e => h1 ((he hd).2 e), hd, h2⟩
          · rintro (⟨h1, hd, h2⟩ | ⟨h1, hd, h2⟩)
            · exact ⟨hd, Or.inl ⟨fun e => h1 ((he hd).1 e), h2⟩⟩
            · exact ⟨hd, Or.inr ⟨fun e => h1 ((he hd).1 e), h2⟩⟩
        have hτr' : τ \ r = insert v ((F \ r).erase b) := by
          rw [hτ, insert_sdiff_of_notMem _ hvr]; congr 1
          ext x; simp only [mem_sdiff, mem_erase]; tauto
        rw [hl, hτr']
        refine good2 (mem_sdiff.2 ⟨hbF, hbr⟩) (hFU hbF) hvU (by simp [hvF]) ?_ (link_complex hZ.1 hrZ) hg
        intro u hu; rw [mem_link hZ.1] at hu
        exact hVZ u (hZ.1.2 _ hu.2 _ subset_union_left)

/-- one connected sum -/
lemma one_step {d : ℕ} (hd : 2 ≤ d) (hde : Even d) {W X : Finset (Finset ℕ)} (hW : IsPLManifold d W)
    (cW : IsConnectedComplex W) (hX : ClosedM d X) (cX : IsConnectedComplex X) :
    ∃ Y, IsPLManifold d Y ∧ IsConnectedComplex Y ∧ boundary d Y = boundary d W ∧
      euler Y = euler W + euler X - 2 := by
  obtain ⟨σ, hσW, hσ⟩ := exists_facet hW cW.1
  have hσn : σ.Nonempty := by rw [← card_pos]; omega
  let VW : Finset ℕ := W.sup id
  have hVW : ∀ u, {u} ∈ W → u ∈ VW := fun u hu => by
    have : ({u} : Finset ℕ) ≤ VW := Finset.le_sup (f := id) hu
    exact this (mem_singleton_self u)
  let m : ℕ := VW.sup id + 1
  have hm : ∀ u, {u} ∈ W → u < m := fun u hu => by
    have : u ≤ VW.sup id := Finset.le_sup (f := id) (hVW u hu)
    change u < VW.sup id + 1; omega
  have hf : Function.Injective (fun x : ℕ => x + m) := fun a b h => by simpa using h
  set X' := X.image (Finset.image (fun x : ℕ => x + m)) with hX'
  have hXc := closedM_image hX hf
  have hXk := conn_image cX hf
  rw [← hX'] at hXc hXk
  obtain ⟨F0, hF0, hF0c⟩ := exists_facet (closedM_iff.1 hXc).1 hXk.1
  let V : Finset ℕ := (X.sup id).image (fun x : ℕ => x + m)
  have hV : ∀ u, {u} ∈ X' → u ∈ V := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := singleton_image hf hu
    have : ({v} : Finset ℕ) ≤ X.sup id := Finset.le_sup (f := id) hv
    exact mem_image_of_mem _ (this (mem_singleton_self v))
  have hVm : ∀ u ∈ V, m ≤ u := fun u hu => by
    obtain ⟨v, _, rfl⟩ := mem_image.1 hu; exact Nat.le_add_left _ _
  have hσ' : ∀ u ∈ σ, {u} ∈ W := fun u hu => hW.1.2 _ hσW _ (by simpa using hu)
  obtain ⟨Z, F, hZ, cZ, eZ, hFZ, hF, hσF, hVZ, hg⟩ := tiny hd hXc hXk hF0 hF0c hV hσ
    (fun u hu h => by have := hm u (hσ' u hu); have := hVm u h; omega) σ (Subset.refl _)
  have hFσ : σ = F := Finset.eq_of_subset_of_card_le hσF (by omega)
  subst hFσ
  have hdis : ∀ u ∈ V ∪ σ, {u} ∈ W → u ∈ σ := fun u hu h => by
    rw [mem_union] at hu
    refine hu.resolve_left (fun h' => ?_)
    have := hm u h; have := hVm u h'; omega
  have hcs := csum_mfd hW hZ hσW hFZ hσ hVZ hdis (fun r hr hrne ⟨x, hx⟩ =>
    hg r hr hrne ⟨x, hx, hr hx⟩)
  refine ⟨_, hcs.1, csum_conn hW.1 hZ.1 hσW hFZ (by omega) cW cZ, hcs.2, ?_⟩
  rw [euler_eq hcs.1.1.1, csum_ee hW.1 hZ.1 hσW hFZ hσn hVZ hdis, eZ, hX', ee_image _ _ hf, hσ,
    euler_eq hW.1.1, euler_eq hX.1.1, pow_succ, hde.neg_one_pow]
  ring

lemma part2 (n : ℕ) (M : Finset (Finset ℕ)) (hW : ∃ W, IsNullbordism n M W)
    (hX : ∃ X, IsClosedConnectedManifold (n + 1) X ∧ 2 < euler X) (B : ℤ) :
    ∃ W, IsNullbordism n M W ∧ B < euler W := by
  obtain ⟨X, ⟨hX1, hX2, hX3⟩, hX4⟩ := hX
  have hXc := closedM_iff.2 ⟨hX1, hX2⟩
  have hev : Even (n + 1) := by
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    have := half h hX1
    rw [hX2] at this
    have h0 : euler {∅} = 0 := by simp [euler]
    rw [h0] at this; omega
  have hd : 2 ≤ n + 1 := by
    obtain ⟨k, hk⟩ := hev; omega
  obtain ⟨W0, hW0⟩ := hW
  have key : ∀ k : ℕ, ∃ W, IsNullbordism n M W ∧ euler W0 + k ≤ euler W := by
    intro k
    induction k with
    | zero => exact ⟨W0, hW0, by simp⟩
    | succ k ih =>
      obtain ⟨W, ⟨h1, h2, h3⟩, h4⟩ := ih
      obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := one_step hd hev h1 h2 hXc hX3
      exact ⟨Y, ⟨hY1, hY2, by rw [hY3]; exact h3⟩, by push_cast; omega⟩
  obtain ⟨W, h1, h2⟩ := key (B - euler W0 + 1).toNat
  exact ⟨W, h1, by have := Int.self_le_toNat (B - euler W0 + 1); omega⟩

lemma not_max {n : ℕ} {M : Finset (Finset ℕ)} (h : ∀ B : ℤ, ∃ W, IsNullbordism n M W ∧ B < euler W) :
    ¬ HasMaximalNullbordism n M := by
  rintro ⟨W, _, h2⟩
  obtain ⟨W', h3, h4⟩ := h (euler W)
  exact absurd (h2 W' h3) (not_le.2 h4)

/-- the set of binary digits of `m` -/
def dec (m : ℕ) : Finset ℕ := (range (m + 1)).filter (fun i => m.testBit i = true)

lemma mem_dec {m i : ℕ} : i ∈ dec m ↔ m.testBit i = true := by
  unfold dec; rw [mem_filter, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 := Nat.ge_two_pow_of_testBit h
  have h2 : i < 2 ^ i := Nat.lt_two_pow_self
  omega

lemma dec_inj {a b : ℕ} (h : dec a = dec b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have : i ∈ dec a ↔ i ∈ dec b := by rw [h]
  rw [mem_dec, mem_dec] at this
  exact Bool.eq_iff_iff.2 this

lemma dec_or (a b : ℕ) : dec (a ||| b) = dec a ∪ dec b := by
  ext i; simp [mem_dec, Nat.testBit_or]

lemma dec_sub {a b : ℕ} : dec a ⊆ dec b ↔ a &&& b = a := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    have := @h i; rw [mem_dec, mem_dec] at this
    cases h1 : a.testBit i <;> simp_all
  · intro h i hi; rw [mem_dec] at hi ⊢
    rw [← h, Nat.testBit_and] at hi; simp at hi; exact hi.2

lemma dec_disj {a b : ℕ} : Disjoint (dec a) (dec b) ↔ a &&& b = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    have := @h i; rw [mem_dec, mem_dec] at this
    cases h1 : a.testBit i <;> simp_all
  · intro h i hi hi'; rw [mem_dec] at hi hi'
    have := congrArg (fun m => m.testBit i) h
    simp [Nat.testBit_and, hi, hi'] at this

lemma dec_zero : dec 0 = ∅ := by ext i; simp [mem_dec]

lemma dec_pow (v : ℕ) : dec (2 ^ v) = {v} := by
  ext i; rw [mem_dec, Nat.testBit_two_pow, mem_singleton]; simp [eq_comm]

/-- the complex encoded by a list of bit masks -/
def toC (l : List ℕ) : Finset (Finset ℕ) := (l.map dec).toFinset

lemma mem_toC {l : List ℕ} {t : Finset ℕ} : t ∈ toC l ↔ ∃ m ∈ l, dec m = t := by simp [toC]

lemma dec_mem_toC {l : List ℕ} {m : ℕ} : dec m ∈ toC l ↔ m ∈ l := by
  rw [mem_toC]; exact ⟨fun ⟨a, h, e⟩ => dec_inj e ▸ h, fun h => ⟨m, h, rfl⟩⟩

/-- bit set of a list -/
def bs : List ℕ → ℕ
  | [] => 0
  | m :: l => bs l ||| 2 ^ m

lemma bs_spec (l : List ℕ) (m : ℕ) : (bs l).testBit m = true ↔ m ∈ l := by
  induction l with
  | nil => simp [bs]
  | cons a l ih => 
    rw [bs, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]; simp [eq_comm, or_comm]

/-- link, on masks -/
def lnkL (l : List ℕ) (s : ℕ) : List ℕ := l.filter (fun t => t &&& s == 0 && (bs l).testBit (t ||| s))

/-- stellar subdivision, on masks -/
def sdL (l : List ℕ) (s v : ℕ) : List ℕ :=
  l.filter (fun t => !(s &&& t == s)) ++
    (l.filter (fun t => !(s &&& t == s) && (bs l).testBit (t ||| s))).map (fun t => t ||| 2 ^ v)

lemma toC_lnkL (l : List ℕ) (s : ℕ) : toC (lnkL l s) = link (toC l) (dec s) := by
  ext t
  rw [link, mem_filter, mem_toC]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [lnkL, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bs_spec] at hm
    exact ⟨dec_mem_toC.2 hm.1, dec_disj.2 hm.2.1, by rw [← dec_or]; exact dec_mem_toC.2 hm.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨m, hm, rfl⟩ := mem_toC.1 h1
    refine ⟨m, ?_, rfl⟩
    rw [lnkL, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bs_spec]
    rw [← dec_or] at h3
    exact ⟨hm, dec_disj.1 h2, dec_mem_toC.1 h3⟩

lemma toC_sdL (l : List ℕ) (s v : ℕ) : toC (sdL l s v) = stellar (toC l) (dec s) v := by
  ext t
  rw [mem_stellar, mem_toC]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [sdL, List.mem_append, List.mem_filter, List.mem_map] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨a, ha, rfl⟩
    · refine Or.inl ⟨dec_mem_toC.2 h1, fun h => ?_⟩
      rw [dec_sub] at h; simp [h] at h2
    · rw [List.mem_filter, Bool.and_eq_true, bs_spec] at ha
      refine Or.inr ⟨dec a, dec_mem_toC.2 ha.1, ⟨fun h => ?_, ?_⟩, ?_⟩
      · rw [dec_sub] at h; simp [h] at ha
      · rw [← dec_or]; exact dec_mem_toC.2 ha.2.2
      · rw [dec_or, dec_pow, union_comm]; rfl
  · rintro (⟨h1, h2⟩ | ⟨a, ha, ⟨h1, h2⟩, rfl⟩)
    · obtain ⟨m, hm, rfl⟩ := mem_toC.1 h1
      refine ⟨m, ?_, rfl⟩
      rw [sdL, List.mem_append, List.mem_filter]
      rw [dec_sub] at h2
      exact Or.inl ⟨hm, by simp [h2]⟩
    · obtain ⟨m, hm, rfl⟩ := mem_toC.1 ha
      rw [dec_sub] at h1
      rw [← dec_or, dec_mem_toC] at h2
      refine ⟨m ||| 2 ^ v, ?_, by rw [dec_or, dec_pow, union_comm]; rfl⟩
      rw [sdL, List.mem_append, List.mem_map]
      refine Or.inr ⟨m, ?_, rfl⟩
      rw [List.mem_filter, Bool.and_eq_true, bs_spec]
      exact ⟨hm, by simp [h1], h2⟩

/-- inverse of a stellar subdivision, on masks -/
def weldL (l : List ℕ) (t v : ℕ) : List ℕ :=
  l.filter (fun a => !a.testBit v) ++
    (l.filter (fun a => a.testBit v && a &&& t == 0)).map (fun a => (a ^^^ 2 ^ v) ||| t)

/-- equality of complexes, on masks -/
def eqL (l l' : List ℕ) : Bool := l.all (fun m => (bs l').testBit m) && l'.all (fun m => (bs l).testBit m)

lemma eqL_spec {l l' : List ℕ} (h : eqL l l' = true) : toC l = toC l' := by
  rw [eqL, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  ext t; rw [mem_toC, mem_toC]
  exact ⟨fun ⟨m, hm, e⟩ => ⟨m, (bs_spec _ _).1 (h.1 m hm), e⟩,
    fun ⟨m, hm, e⟩ => ⟨m, (bs_spec _ _).1 (h.2 m hm), e⟩⟩

/-- all masks below `1024` and the family is a complex -/
def cplxL (l : List ℕ) : Bool := (bs l).testBit 0 && l.all (fun m => decide (m < 1024) &&
  (List.range 10).all (fun i => !m.testBit i || (bs l).testBit (m ^^^ 2 ^ i)))

lemma dec_xor {m i : ℕ} (h : m.testBit i = true) : dec (m ^^^ 2 ^ i) = (dec m).erase i := by
  ext j; rw [mem_erase, mem_dec, mem_dec, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij, Ne.symm hij]

lemma dec_lt {m i : ℕ} (hm : m < 1024) (h : m.testBit i = true) : i < 10 := by
  have h1 := Nat.ge_two_pow_of_testBit h
  by_contra hc
  have : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma complex_of_erase {K : Finset (Finset ℕ)} (h0 : ∅ ∈ K) (h : ∀ s ∈ K, ∀ x ∈ s, s.erase x ∈ K) :
    IsComplex K := by
  refine ⟨h0, ?_⟩
  have : ∀ n : ℕ, ∀ s ∈ K, ∀ t, t ⊆ s → (s \ t).card = n → t ∈ K := by
    intro n
    induction n with
    | zero =>
      intro s hs t ht hc
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hc
      rw [Subset.antisymm ht hc]; exact hs
    | succ n ih =>
      intro s hs t ht hc
      obtain ⟨x, hx⟩ : (s \ t).Nonempty := by rw [← card_pos]; omega
      rw [mem_sdiff] at hx
      refine ih _ (h s hs x hx.1) t (fun y hy => mem_erase.2 ⟨fun e => hx.2 (e ▸ hy), ht hy⟩) ?_
      have : s.erase x \ t = (s \ t).erase x := by
        ext y; simp only [mem_sdiff, mem_erase]; tauto
      rw [this, card_erase_of_mem (mem_sdiff.2 hx), hc]; rfl
  exact fun s hs t ht => this _ s hs t ht rfl

lemma cplxL_spec {l : List ℕ} (h : cplxL l = true) : IsComplex (toC l) := by
  rw [cplxL, Bool.and_eq_true, bs_spec, List.all_eq_true] at h
  refine complex_of_erase (by rw [← dec_zero]; exact dec_mem_toC.2 h.1) ?_
  intro s hs x hx
  obtain ⟨m, hm, rfl⟩ := mem_toC.1 hs
  rw [mem_dec] at hx
  have h1 := h.2 m hm
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  have h2 := h1.2 x (List.mem_range.2 (dec_lt h1.1 hx))
  rw [hx] at h2
  rw [← dec_xor hx]; apply dec_mem_toC.2
  rw [← bs_spec]; simpa using h2

/-- reduce `l` by bistellar flips (each a stellar subdivision followed by an inverse one) to the boundary of the
simplex `S`. -/
def chk (S k : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], l => (dec S).card == k + 1 && decide (S < 1024) && l.all (fun m => m &&& S == m && !(m == S)) &&
      (List.range 10).all (fun i => !S.testBit i || (bs l).testBit (S ^^^ 2 ^ i))
  | (s, t) :: ms, l =>
      (bs l).testBit s && !(s == 0) && !((bs l).testBit 512) &&
      cplxL (weldL (sdL l s 9) t 9) && (bs (weldL (sdL l s 9) t 9)).testBit t && !(t == 0) &&
      !((bs (weldL (sdL l s 9) t 9)).testBit 512) &&
      eqL (sdL (weldL (sdL l s 9) t 9) t 9) (sdL l s 9) &&
      chk S k ms (weldL (sdL l s 9) t 9)

lemma dec_ne {s : ℕ} (h : s ≠ 0) : (dec s).Nonempty := by
  rw [nonempty_iff_ne_empty, ← dec_zero]; exact fun e => h (dec_inj e)

lemma chk_spec {S k : ℕ} (ms : List (ℕ × ℕ)) : ∀ l : List ℕ, IsComplex (toC l) → chk S k ms l = true →
    IsPLSphere k (toC l) := by
  induction ms with
  | nil =>
    intro l hl h
    simp only [chk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have : toC l = sph (dec S) := by
      ext t; rw [mem_sph]
      constructor
      · intro ht
        obtain ⟨m, hm, rfl⟩ := mem_toC.1 ht
        have := h3 m hm
        exact ⟨dec_sub.2 this.1, fun e => by have e := dec_inj e; simp [e] at this⟩
      · rintro ⟨a, b⟩
        obtain ⟨x, hx, hxt⟩ := Finset.exists_of_ssubset (a.ssubset_of_ne b)
        rw [mem_dec] at hx
        have h5 := h4 x (List.mem_range.2 (dec_lt h2 hx))
        rw [hx] at h5
        have h6 : dec (S ^^^ 2 ^ x) ∈ toC l := by
          apply dec_mem_toC.2; rw [← bs_spec]; simpa using h5
        rw [dec_xor hx] at h6
        exact hl.2 _ h6 _ (fun y hy => mem_erase.2 ⟨fun e => hxt (e ▸ hy), a hy⟩)
    rw [this]; exact sphere_sph h1
  | cons p ms ih =>
    obtain ⟨s, t⟩ := p
    intro l hl h
    simp only [chk, Bool.and_eq_true, bs_spec, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    have h512 : ∀ l' : List ℕ, (bs l').testBit 512 = false → {9} ∉ toC l' := by
      intro l' h h'
      rw [← dec_pow 9, dec_mem_toC, ← bs_spec] at h'
      norm_num at h'; rw [h] at h'; exact absurd h' (by simp)
    have hc := cplxL_spec h4
    have p1 := PLEquiv.subdivide (toC l) (dec s) 9 hl (dec_mem_toC.2 h1) (dec_ne h2) (h512 _ h3)
    have p2 := PLEquiv.subdivide _ (dec t) 9 hc (dec_mem_toC.2 h5) (dec_ne h6) (h512 _ h7)
    have e := eqL_spec h8
    rw [toC_sdL] at e
    rw [e, toC_sdL] at p2
    exact (p1.trans p2.symm).trans (ih _ hc h9)

def cp : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 80, 81, 82, 84, 85, 86, 88, 89, 92, 93, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 112, 114, 116, 118, 120, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 154, 156, 158, 160, 161, 162, 163, 164, 165, 168, 169, 172, 173, 176, 177, 178, 179, 184, 192, 193, 194, 195, 196, 197, 198, 200, 201, 204, 205, 208, 210, 212, 214, 216, 220, 224, 225, 226, 227, 232, 233, 240, 242, 248, 256, 257, 258, 259, 260, 261, 262, 264, 265, 266, 267, 268, 270, 272, 273, 274, 275, 276, 277, 280, 281, 282, 283, 288, 289, 290, 292, 293, 294, 296, 298, 300, 302, 304, 305, 308, 309, 312, 320, 321, 322, 323, 324, 325, 326, 328, 329, 330, 331, 336, 337, 340, 341, 344, 345, 352, 354, 356, 358, 360, 362, 368, 372, 376, 384, 385, 386, 387, 388, 389, 390, 392, 394, 396, 398, 400, 401, 402, 403, 408, 410, 416, 417, 420, 421, 424, 428, 432, 433, 440, 448, 449, 450, 451, 452, 453, 454]

/-- check of one certificate (face, size, final simplex, flips) -/
def chkFace (c : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  (bs cp).testBit c.1 && ((dec c.1).card + c.2.1 == 5) && chk c.2.2.1 c.2.1 c.2.2.2 (lnkL cp c.1)

def cert0 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1, 4, 214, [(96, 138), (40, 134), (288, 148), (32, 150), (264, 82), (258, 208), (256, 212), (136, 70), (8, 86)]),
  (2, 4, 357, [(272, 137), (72, 289), (160, 81), (24, 133), (48, 69), (16, 197), (136, 261), (8, 293), (128, 325)]),
  (4, 4, 203, [(264, 162), (96, 274), (48, 259), (144, 74), (272, 67), (16, 75), (288, 131), (256, 195), (32, 139)]),
  (8, 4, 358, [(48, 448), (129, 100), (33, 70), (257, 82), (1, 86), (20, 194), (16, 450), (130, 324), (128, 356)]),
  (16, 4, 227, [(260, 97), (40, 448), (258, 137), (36, 67), (10, 133), (12, 193), (8, 449), (4, 195), (256, 225)]),
  (32, 4, 451, [(68, 274), (20, 259), (132, 265), (4, 267), (24, 448), (10, 321), (8, 449), (17, 386), (16, 450)]),
  (64, 4, 397, [(18, 164), (17, 268), (272, 44), (33, 138), (16, 172), (6, 416), (3, 392), (2, 424), (32, 396)])]

lemma cert0_ok : cert0.all chkFace = true := by decide +kernel

def cert1 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(128, 4, 345, [(34, 81), (20, 74), (3, 336), (36, 265), (96, 25), (32, 281), (6, 328), (4, 329), (2, 344)]),
  (256, 4, 241, [(20, 97), (5, 224), (34, 76), (6, 200), (4, 232), (9, 82), (40, 208), (8, 210), (2, 209)]),
  (3, 3, 432, [(4, 56), (72, 288), (64, 416), (8, 304)]),
  (5, 3, 184, [(288, 144), (2, 56), (256, 208), (64, 152)]),
  (9, 3, 102, [(128, 100), (256, 82), (16, 70)]),
  (17, 3, 270, [(64, 268), (128, 290), (32, 262)]),
  (33, 3, 150, [(64, 138), (8, 134), (256, 148)]),
  (65, 3, 394, [(32, 138), (16, 268), (4, 392)]),
  (129, 3, 356, [(8, 100), (16, 290), (2, 352)]),
  (257, 3, 90, [(32, 148), (4, 208), (128, 82)]),
  (6, 3, 464, [(1, 56), (96, 272), (32, 280), (8, 400)]),
  (10, 3, 293, [(128, 276), (64, 289), (16, 261)])]

lemma cert1_ok : cert1.all chkFace = true := by decide +kernel

def cert2 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(18, 3, 141, [(64, 164), (256, 137), (32, 133)]),
  (34, 3, 77, [(128, 81), (256, 76), (16, 69)]),
  (66, 3, 297, [(16, 164), (4, 416), (128, 289)]),
  (130, 3, 340, [(32, 81), (1, 336), (8, 276)]),
  (258, 3, 108, [(16, 137), (1, 200), (128, 76)]),
  (12, 3, 163, [(256, 162), (64, 145), (16, 131)]),
  (20, 3, 99, [(256, 97), (128, 74), (8, 67)]),
  (36, 3, 267, [(64, 274), (128, 265), (16, 259)]),
  (68, 3, 402, [(8, 145), (1, 400), (32, 274)]),
  (132, 3, 329, [(16, 74), (2, 328), (32, 265)]),
  (260, 3, 113, [(8, 162), (2, 224), (128, 97)]),
  (24, 3, 449, [(32, 448), (6, 129), (4, 193), (2, 385)]),
  (40, 3, 195, [(16, 448), (5, 130), (4, 386), (256, 194)]),
  (72, 3, 305, [(4, 145), (128, 49), (2, 289)]),
  (136, 3, 116, [(2, 276), (1, 100), (256, 52)])]

lemma cert2_ok : cert2.all chkFace = true := by decide +kernel

def cert3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(264, 3, 83, [(4, 162), (128, 50), (32, 82)]),
  (48, 3, 389, [(66, 132), (8, 448), (2, 133), (64, 388)]),
  (80, 3, 172, [(1, 268), (2, 164), (256, 44)]),
  (144, 3, 298, [(1, 290), (4, 74), (64, 42)]),
  (272, 3, 105, [(2, 137), (4, 97), (128, 41)]),
  (96, 3, 282, [(1, 138), (128, 26), (4, 274)]),
  (160, 3, 281, [(2, 81), (4, 265), (64, 25)]),
  (288, 3, 92, [(2, 76), (1, 148), (128, 28)]),
  (192, 3, 43, [(256, 7), (20, 10), (4, 11), (16, 42)]),
  (320, 3, 43, [(128, 7), (6, 33), (4, 49), (16, 41)]),
  (384, 3, 45, [(64, 7), (6, 9), (2, 25), (16, 41)]),
  (7, 2, 56, []),
  (11, 2, 100, [(256, 80), (16, 68)]),
  (19, 2, 168, [(256, 136), (4, 40)]),
  (35, 2, 208, [(8, 68), (4, 80)]),
  (67, 2, 296, [(128, 288)]),
  (131, 2, 352, [(16, 288)])]

lemma cert3_ok : cert3.all chkFace = true := by decide +kernel

def cert4 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(259, 2, 88, [(128, 80)]),
  (13, 2, 146, [(32, 130), (64, 144)]),
  (21, 2, 352, [(2, 40), (8, 96)]),
  (37, 2, 26, [(128, 264), (256, 24)]),
  (69, 2, 280, [(128, 264)]),
  (133, 2, 328, [(32, 264)]),
  (261, 2, 112, [(128, 96)]),
  (25, 2, 322, [(4, 66)]),
  (41, 2, 134, [(64, 130)]),
  (73, 2, 276, [(32, 130), (128, 6), (2, 260)]),
  (137, 2, 100, []),
  (265, 2, 82, []),
  (49, 2, 262, [(128, 258)]),
  (81, 2, 268, []),
  (145, 2, 290, []),
  (273, 2, 224, [(8, 66), (2, 192), (4, 96)]),
  (97, 2, 138, []),
  (161, 2, 14, [(16, 258), (256, 6), (64, 10)]),
  (289, 2, 148, []),
  (193, 2, 296, [(4, 264), (2, 288)]),
  (321, 2, 138, [(4, 144), (16, 136)]),
  (385, 2, 84, [(32, 20), (2, 80)]),
  (14, 2, 289, [(128, 272), (16, 257)]),
  (22, 2, 41, [(128, 72), (64, 40)]),
  (38, 2, 273, [(8, 257), (64, 272)]),
  (70, 2, 400, [(32, 272)])]

lemma cert4_ok : cert4.all chkFace = true := by decide +kernel

def cert5 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(134, 2, 336, [(8, 272)]),
  (262, 2, 168, [(64, 160)]),
  (26, 2, 133, [(256, 129)]),
  (42, 2, 324, [(1, 68)]),
  (74, 2, 289, []),
  (138, 2, 276, []),
  (266, 2, 193, [(16, 129), (32, 68), (4, 192)]),
  (50, 2, 196, [(1, 132)]),
  (82, 2, 164, []),
  (146, 2, 37, [(64, 36), (256, 9), (8, 5)]),
  (274, 2, 137, []),
  (98, 2, 273, [(128, 17), (4, 272), (8, 257)]),
  (162, 2, 81, []),
  (290, 2, 76, []),
  (194, 2, 273, [(4, 272), (32, 17)]),
  (322, 2, 168, [(1, 136), (4, 160)]),
  (386, 2, 28, [(64, 5), (1, 20)]),
  (28, 2, 67, [(128, 66)]),
  (44, 2, 386, [(1, 130)]),
  (76, 2, 145, []),
  (140, 2, 290, [(64, 17), (16, 3), (1, 34)]),
  (268, 2, 162, []),
  (52, 2, 321, [(2, 65)]),
  (84, 2, 137, [(2, 160), (32, 384), (256, 129)]),
  (148, 2, 74, []),
  (276, 2, 97, []),
  (100, 2, 274, []),
  (164, 2, 265, []),
  (292, 2, 81, [(8, 130), (2, 192), (128, 65)])]

lemma cert5_ok : cert5.all chkFace = true := by decide +kernel

def cert6 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(196, 2, 266, [(1, 264), (16, 10)]),
  (324, 2, 19, [(32, 18), (128, 3)]),
  (388, 2, 67, [(8, 34), (32, 3)]),
  (56, 2, 448, []),
  (88, 2, 37, [(256, 33), (128, 36)]),
  (152, 2, 98, [(4, 66), (256, 34)]),
  (280, 2, 35, [(64, 33), (128, 34)]),
  (104, 2, 385, [(16, 384), (2, 257)]),
  (168, 2, 81, [(256, 20), (4, 17)]),
  (296, 2, 148, [(2, 68), (64, 20)]),
  (200, 2, 52, [(1, 36)]),
  (328, 2, 50, [(1, 18)]),
  (392, 2, 52, [(2, 20)]),
  (112, 2, 262, [(8, 384), (128, 258)]),
  (176, 2, 259, [(8, 320), (64, 258)]),
  (304, 2, 133, [(8, 192), (64, 132)]),
  (208, 2, 38, [(8, 36)]),
  (336, 2, 44, [(1, 12)]),
  (400, 2, 41, [(2, 9)]),
  (224, 2, 25, [(2, 17)]),
  (352, 2, 26, [(4, 18)]),
  (416, 2, 25, [(4, 9)]),
  (448, 2, 7, []),
  (15, 1, 48, []),
  (23, 1, 40, []),
  (39, 1, 24, []),
  (27, 1, 260, []),
  (43, 1, 68, [])]

lemma cert6_ok : cert6.all chkFace = true := by decide +kernel

def cert7 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(75, 1, 288, []),
  (267, 1, 80, []),
  (51, 1, 132, []),
  (147, 1, 288, []),
  (275, 1, 136, []),
  (99, 1, 136, []),
  (163, 1, 80, []),
  (195, 1, 288, []),
  (323, 1, 136, []),
  (387, 1, 80, []),
  (29, 1, 66, []),
  (45, 1, 130, []),
  (77, 1, 144, []),
  (141, 1, 96, []),
  (53, 1, 258, []),
  (85, 1, 264, []),
  (277, 1, 96, []),
  (165, 1, 264, []),
  (293, 1, 144, []),
  (197, 1, 264, []),
  (325, 1, 144, []),
  (389, 1, 96, []),
  (89, 1, 260, []),
  (281, 1, 66, []),
  (105, 1, 130, []),
  (169, 1, 68, []),
  (201, 1, 36, []),
  (329, 1, 18, []),
  (177, 1, 258, []),
  (305, 1, 132, []),
  (337, 1, 12, []),
  (401, 1, 34, []),
  (225, 1, 10, []),
  (417, 1, 20, []),
  (449, 1, 6, []),
  (30, 1, 129, []),
  (46, 1, 257, []),
  (142, 1, 272, []),
  (270, 1, 160, []),
  (54, 1, 65, []),
  (86, 1, 160, []),
  (150, 1, 72, []),
  (102, 1, 272, []),
  (294, 1, 72, []),
  (198, 1, 272, []),
  (326, 1, 160, []),
  (390, 1, 72, []),
  (154, 1, 260, []),
  (282, 1, 129, []),
  (106, 1, 257, []),
  (298, 1, 68, []),
  (330, 1, 33, []),
  (394, 1, 20, []),
  (114, 1, 132, []),
  (178, 1, 65, []),
  (210, 1, 36, []),
  (402, 1, 9, []),
  (226, 1, 17, []),
  (354, 1, 12, []),
  (450, 1, 5, []),
  (92, 1, 129, [])]

lemma cert7_ok : cert7.all chkFace = true := by decide +kernel

def cert8 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(156, 1, 66, []),
  (172, 1, 257, []),
  (300, 1, 130, []),
  (204, 1, 17, []),
  (396, 1, 34, []),
  (116, 1, 258, []),
  (308, 1, 65, []),
  (212, 1, 10, []),
  (340, 1, 33, []),
  (356, 1, 18, []),
  (420, 1, 9, []),
  (452, 1, 3, []),
  (120, 1, 384, []),
  (184, 1, 320, []),
  (312, 1, 192, []),
  (216, 1, 36, []),
  (344, 1, 33, []),
  (408, 1, 34, []),
  (232, 1, 17, []),
  (360, 1, 18, []),
  (424, 1, 20, []),
  (240, 1, 10, []),
  (368, 1, 12, []),
  (432, 1, 9, []),
  (31, 0, 1, []),
  (47, 0, 1, []),
  (55, 0, 1, []),
  (283, 0, 1, []),
  (107, 0, 1, []),
  (331, 0, 1, []),
  (179, 0, 1, []),
  (403, 0, 1, []),
  (227, 0, 1, []),
  (451, 0, 1, []),
  (93, 0, 1, []),
  (173, 0, 1, []),
  (205, 0, 1, []),
  (309, 0, 1, []),
  (341, 0, 1, []),
  (421, 0, 1, []),
  (453, 0, 1, []),
  (345, 0, 1, []),
  (233, 0, 1, []),
  (433, 0, 1, []),
  (158, 0, 1, []),
  (302, 0, 1, []),
  (398, 0, 1, []),
  (118, 0, 1, []),
  (214, 0, 1, []),
  (358, 0, 1, []),
  (454, 0, 1, []),
  (410, 0, 1, []),
  (362, 0, 1, []),
  (242, 0, 1, []),
  (220, 0, 1, []),
  (428, 0, 1, []),
  (372, 0, 1, []),
  (248, 0, 1, []),
  (376, 0, 1, []),
  (440, 0, 1, [])]

lemma cert8_ok : cert8.all chkFace = true := by decide +kernel

def certs : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := cert0 ++ cert1 ++ cert2 ++ cert3 ++ cert4 ++ cert5 ++ cert6 ++ cert7 ++ cert8

lemma certs_ok : certs.all chkFace = true := by
  simp only [certs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨cert0_ok, cert1_ok⟩, cert2_ok⟩, cert3_ok⟩, cert4_ok⟩, cert5_ok⟩, cert6_ok⟩, cert7_ok⟩, cert8_ok⟩

lemma cp_complex : IsComplex (toC cp) := cplxL_spec (by decide +kernel)

lemma cp_cover : cp.all (fun m => m == 0 || certs.any (fun c => c.1 == m)) = true := by decide +kernel

lemma cp_closed : ClosedM 4 (toC cp) := by
  refine ⟨cp_complex, fun s hs hne => ?_⟩
  obtain ⟨m, hm, rfl⟩ := mem_toC.1 hs
  have h := List.all_eq_true.1 cp_cover m hm
  rw [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with rfl | ⟨c, hc, e⟩
  · rw [dec_zero] at hne; simp at hne
  · rw [beq_iff_eq] at e; subst e
    have h1 := List.all_eq_true.1 certs_ok c hc
    simp only [chkFace, Bool.and_eq_true, beq_iff_eq] at h1
    refine ⟨by omega, ?_⟩
    have h2 : 4 + 1 - (dec c.1).card = c.2.1 := by omega
    rw [h2, ← toC_lnkL]
    exact chk_spec _ _ (by rw [toC_lnkL]; exact link_complex cp_complex hs) h1.2

lemma cp_edges : (List.range 9).all (fun i => (List.range 9).all (fun j => (bs cp).testBit (2 ^ i ||| 2 ^ j)))
    = true := by decide +kernel

lemma cp_lt : cp.all (fun m => decide (m < 2 ^ 9)) = true := by decide +kernel

lemma cp_conn : IsConnectedComplex (toC cp) := by
  have hv : ∀ u, {u} ∈ toC cp → u < 9 := fun u hu => by
    rw [← dec_pow, dec_mem_toC] at hu
    have := List.all_eq_true.1 cp_lt _ hu
    rw [decide_eq_true_eq] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have he : ∀ u v, u < 9 → v < 9 → {u, v} ∈ toC cp := fun u v hu hv => by
    have h1 := List.all_eq_true.1 cp_edges u (List.mem_range.2 hu)
    have h2 := List.all_eq_true.1 h1 v (List.mem_range.2 hv)
    rw [bs_spec, ← dec_mem_toC, dec_or, dec_pow, dec_pow] at h2
    exact h2
  exact ⟨⟨0, by simpa using he 0 0 (by norm_num) (by norm_num)⟩,
    fun u v hu h => Relation.ReflTransGen.single (he u v (hv u hu) (hv v h))⟩

lemma cp_sum : ∑ m ∈ cp.toFinset, (-1 : ℤ) ^ (dec m).card = -2 := by decide +kernel

lemma cp_euler : euler (toC cp) = 3 := by
  rw [euler_eq cp_complex.1]
  have : toC cp = cp.toFinset.image dec := by
    ext t; rw [mem_toC, mem_image]; simp
  unfold ee
  rw [this, Finset.sum_image (fun a _ b _ h => dec_inj h), cp_sum]; norm_num

lemma exists_X : ∃ X, IsClosedConnectedManifold (3 + 1) X ∧ 2 < euler X :=
  ⟨toC cp, ⟨(closedM_iff.1 cp_closed).1, (closedM_iff.1 cp_closed).2, cp_conn⟩, by rw [cp_euler]; norm_num⟩

end OMA.P509998

theorem OMA.solution : type_of% @OMA.S_mo_509998_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n M hn hM hW
    have h := fun W hW => OMA.P509998.part1 n M hn hM W hW
    obtain ⟨W, hW⟩ := hW
    exact ⟨h, W, hW, fun W' hW' => by have := h W hW; have := h W' hW'; omega⟩
  · intro n M _ hW hX
    have h := OMA.P509998.part2 n M hW hX
    exact ⟨h, OMA.P509998.not_max h⟩
  · intro M _ hW
    have h := OMA.P509998.part2 3 M hW OMA.P509998.exists_X
    exact ⟨h, OMA.P509998.not_max h⟩
