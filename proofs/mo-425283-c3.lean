import OMAStatements.S_mo_425283_c3

/-!
Direct combinatorial proof of `OMA.S_mo_425283_c3.main` (MathOverflow 425283).

Generalizes the `Tree` and `Decor` expansion construction from `mo-425283-c2`
to arbitrary `m`-fold composition via `MTree m`, proving that the explicit map
`decomposeLevel` is a profile-scaling bijection between `DivisibleNC m n`
and `NCChain m n`, and deducing the `m`-fold noncrossing partition polynomial
composition identity without generating functions.
-/

namespace OMA.P_mo_425283_c3

open OMA.S_mo_425283_c3

/- Section 1: Finpartition and IsNoncrossing helpers -/

lemma part_mem_univ {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (x : Fin n) :
    π.part x ∈ π.parts :=
  (π.part_mem).2 (Finset.mem_univ x)

lemma mem_part_self {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (x : Fin n) :
    x ∈ π.part x :=
  π.mem_part (Finset.mem_univ x)

lemma part_eq_part_iff {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (x y : Fin n) :
    π.part x = π.part y ↔ x ∈ π.part y :=
  π.part_eq_iff_mem (part_mem_univ π y)

lemma mem_part_symm {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) {x y : Fin n} :
    x ∈ π.part y ↔ y ∈ π.part x := by
  rw [← part_eq_part_iff, eq_comm, part_eq_part_iff]

lemma le_iff_part {n : ℕ} (σ π : Finpartition (Finset.univ : Finset (Fin n))) :
    σ ≤ π ↔ ∀ x y : Fin n, σ.part x = σ.part y → π.part x = π.part y := by
  constructor
  · intro h x y hxy
    obtain ⟨C, hC, hsub⟩ := h (part_mem_univ σ x)
    have hx : x ∈ C := hsub (mem_part_self σ x)
    have hy : y ∈ C := hsub (hxy ▸ mem_part_self σ y)
    rw [(π.part_eq_iff_mem hC).2 hx, (π.part_eq_iff_mem hC).2 hy]
  · intro h B hB
    obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts hB
    refine ⟨π.part x, part_mem_univ π x, fun y hy => ?_⟩
    have hxy : σ.part y = σ.part x := by
      rw [(σ.part_eq_iff_mem hB).2 hy, (σ.part_eq_iff_mem hB).2 hx]
    exact (part_eq_part_iff π y x).1 (h y x hxy)

lemma ext_iff_part {n : ℕ} (σ π : Finpartition (Finset.univ : Finset (Fin n))) :
    σ = π ↔ ∀ x y : Fin n, σ.part x = σ.part y ↔ π.part x = π.part y := by
  constructor
  · rintro rfl; simp
  · intro h
    exact le_antisymm ((le_iff_part σ π).2 (fun x y hxy => (h x y).1 hxy))
      ((le_iff_part π σ).2 (fun x y hxy => (h x y).2 hxy))

lemma ofSetoid_ker_part_eq {n : ℕ} {α : Type*} (f : Fin n → α)
    [DecidableRel (Setoid.ker f).r] (x y : Fin n) :
    (Finpartition.ofSetoid (Setoid.ker f)).part x =
      (Finpartition.ofSetoid (Setoid.ker f)).part y ↔ f x = f y := by
  rw [part_eq_part_iff, Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

lemma isNoncrossing_iff_part {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    IsNoncrossing π ↔ ∀ a b c d : Fin n, a < b → b < c → c < d →
      π.part a = π.part c → π.part b = π.part d → π.part a = π.part b := by
  constructor
  · intro h a b c d hab hbc hcd hac hbd
    exact h a b c d hab hbc hcd (π.part a) (part_mem_univ π a) (π.part b) (part_mem_univ π b)
      (mem_part_self π a) (hac ▸ mem_part_self π c) (mem_part_self π b) (hbd ▸ mem_part_self π d)
  · intro h a b c d hab hbc hcd B₁ hB₁ B₂ hB₂ ha hc hb hd
    have h1 : π.part a = B₁ := (π.part_eq_iff_mem hB₁).2 ha
    have h2 : π.part c = B₁ := (π.part_eq_iff_mem hB₁).2 hc
    have h3 : π.part b = B₂ := (π.part_eq_iff_mem hB₂).2 hb
    have h4 : π.part d = B₂ := (π.part_eq_iff_mem hB₂).2 hd
    rw [← h1, ← h3]
    exact h a b c d hab hbc hcd (h1.trans h2.symm) (h3.trans h4.symm)

/- Section 2: Chunk heads cardinality, ordering, and blockProfile scaling -/

lemma card_filter_lt_orderEmb {N : ℕ} (B : Finset (Fin N)) (j : Fin B.card) :
    (B.filter (· < B.orderEmbOfFin rfl j)).card = j.val := by
  let e := B.orderEmbOfFin rfl
  have hsub : B.filter (· < e j) = (Finset.univ.filter (· < j)).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hxB, hlt⟩
      have hx : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hxB
      obtain ⟨k, rfl⟩ := hx
      exact ⟨k, e.lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem B rfl k, e.lt_iff_lt.2 hk⟩
  rw [hsub, Finset.card_map]
  have hfin : (Finset.univ.filter (fun k : Fin B.card => k < j)).card = j.val := by
    have : (Finset.univ.filter (fun k : Fin B.card => k < j)) = Finset.Iio j := by
      ext k; simp
    rw [this, Fin.card_Iio]
  exact hfin

lemma card_chunkHeads_block {m N : ℕ} (hm : 0 < m) (B : Finset (Fin N)) (hdiv : m ∣ B.card) :
    (B.filter (fun x => m ∣ (B.filter (· < x)).card)).card = B.card / m := by
  obtain ⟨k, hk⟩ := hdiv
  let e := B.orderEmbOfFin rfl
  let emb : Fin k ↪ Fin N :=
    ⟨fun i : Fin k => e ⟨m * i.val, by rw [hk]; exact Nat.mul_lt_mul_of_pos_left i.isLt hm⟩,
     fun i j hij => by
       have h := e.injective hij
       simp only [Fin.mk.injEq] at h
       exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm h)⟩
  have hmap : B.filter (fun x => m ∣ (B.filter (· < x)).card) =
      (Finset.univ : Finset (Fin k)).map emb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxB, hd⟩
      have hx : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hxB
      obtain ⟨j, rfl⟩ := hx
      rw [card_filter_lt_orderEmb] at hd
      obtain ⟨q, hq⟩ := hd
      have hqk : q < k := by
        have hjl : j.val < m * k := hk ▸ j.isLt
        rw [hq] at hjl
        exact Nat.lt_of_mul_lt_mul_left hjl
      refine ⟨⟨q, hqk⟩, ?_⟩
      change e ⟨m * q, _⟩ = e j
      congr 1
      exact Fin.ext hq.symm
    · rintro ⟨i, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem B rfl _, ?_⟩
      change m ∣ (B.filter (· < e ⟨m * i.val, _⟩)).card
      rw [card_filter_lt_orderEmb]
      exact ⟨i.val, rfl⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin, hk, Nat.mul_div_right k hm]

lemma mem_chunkHeads_iff {m n : ℕ}
    (τ : Finpartition (Finset.univ : Finset (Fin (m * n)))) (x : Fin (m * n)) :
    x ∈ chunkHeads (m := m) τ ↔ m ∣ ((τ.part x).filter (· < x)).card := by
  unfold chunkHeads
  rw [Finset.mem_filter]
  simp [blockRank]

lemma chunkHeads_eq_biUnion {m n : ℕ}
    (τ : Finpartition (Finset.univ : Finset (Fin (m * n)))) :
    chunkHeads (m := m) τ =
      τ.parts.biUnion (fun B => B.filter (fun x => m ∣ (B.filter (· < x)).card)) := by
  ext x
  rw [mem_chunkHeads_iff, Finset.mem_biUnion]
  constructor
  · intro h
    refine ⟨τ.part x, part_mem_univ τ x, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨mem_part_self τ x, h⟩
  · rintro ⟨B, hB, hx⟩
    rw [Finset.mem_filter] at hx
    have hpart := (τ.part_eq_iff_mem hB).2 hx.1
    rw [hpart]
    exact hx.2

lemma card_chunkHeads {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) :
    (chunkHeads (m := m) τ.1.1).card = n := by
  have hdisj : (τ.1.1.parts : Set (Finset (Fin (m * n)))).PairwiseDisjoint
      (fun B => B.filter (fun x => m ∣ (B.filter (· < x)).card)) := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (τ.1.1.disjoint hB₁ hB₂ hne)
  have hsum : m * (chunkHeads (m := m) τ.1.1).card = m * n := by
    rw [chunkHeads_eq_biUnion, Finset.card_biUnion hdisj, Finset.mul_sum]
    have h1 : ∑ B ∈ τ.1.1.parts, m * (B.filter (fun x => m ∣ (B.filter (· < x)).card)).card =
        ∑ B ∈ τ.1.1.parts, B.card := by
      refine Finset.sum_congr rfl (fun B hB => ?_)
      rw [card_chunkHeads_block hm B (τ.2 B hB), Nat.mul_div_cancel' (τ.2 B hB)]
    rw [h1]
    have htot := τ.1.1.sum_card_parts
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    exact htot
  exact Nat.eq_of_mul_eq_mul_left hm hsum

noncomputable def headEmb {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) :
    Fin n ↪o Fin (m * n) :=
  (chunkHeads (m := m) τ.1.1).orderEmbOfFin (card_chunkHeads hm τ)

lemma sort_chunkHeads_getElem? {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) (i : Fin n) :
    ((chunkHeads (m := m) τ.1.1).sort (· ≤ ·))[i.val]? = some (headEmb hm τ i) := by
  have hlen : ((chunkHeads (m := m) τ.1.1).sort (· ≤ ·)).length = n := by
    rw [Finset.length_sort, card_chunkHeads hm τ]
  rw [List.getElem?_eq_getElem (by omega)]
  exact congrArg some (Finset.orderEmbOfFin_apply (chunkHeads (m := m) τ.1.1) (card_chunkHeads hm τ) i).symm

lemma decomposeKey_eq {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) (r : Fin m) (i : Fin n) :
    decomposeKey τ r i = some (if r.val = 0 then Sum.inl (τ.1.1.part (headEmb hm τ i))
      else Sum.inr (gapSignature (m := m) τ.1.1 (m - r.val) (headEmb hm τ i))) := by
  simp [decomposeKey, sort_chunkHeads_getElem? hm τ i]

lemma decomposeLevel_zero_part_eq {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) (i j : Fin n) :
    (decomposeLevel τ ⟨0, hm⟩).part i = (decomposeLevel τ ⟨0, hm⟩).part j ↔
      τ.1.1.part (headEmb hm τ i) = τ.1.1.part (headEmb hm τ j) := by
  classical
  change (Finpartition.ofSetoid (Setoid.ker (decomposeKey τ ⟨0, hm⟩))).part i =
    (Finpartition.ofSetoid (Setoid.ker (decomposeKey τ ⟨0, hm⟩))).part j ↔ _
  rw [ofSetoid_ker_part_eq, decomposeKey_eq hm, decomposeKey_eq hm]
  simp

lemma decomposeLevel_pos_part_eq {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n)
    (r : Fin m) (hr : 0 < r.val) (i j : Fin n) :
    (decomposeLevel τ r).part i = (decomposeLevel τ r).part j ↔
      gapSignature (m := m) τ.1.1 (m - r.val) (headEmb hm τ i) =
        gapSignature (m := m) τ.1.1 (m - r.val) (headEmb hm τ j) := by
  classical
  change (Finpartition.ofSetoid (Setoid.ker (decomposeKey τ r))).part i =
    (Finpartition.ofSetoid (Setoid.ker (decomposeKey τ r))).part j ↔ _
  rw [ofSetoid_ker_part_eq, decomposeKey_eq hm, decomposeKey_eq hm]
  have hne : r.val ≠ 0 := Nat.ne_of_gt hr
  simp [hne]

lemma blockProfile_decomposeLevel_zero {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) :
    blockProfile τ.1.1 = (blockProfile (decomposeLevel τ ⟨0, hm⟩)).map (m * ·) := by
  classical
  let π0 := decomposeLevel τ ⟨0, hm⟩
  let φ : Finset (Fin (m * n)) → Finset (Fin n) :=
    fun B => Finset.univ.filter (fun i : Fin n => τ.1.1.part (headEmb hm τ i) = B)
  have hφ_card : ∀ B ∈ τ.1.1.parts, m * (φ B).card = B.card := by
    intro B hB
    have hmap : (φ B).map (headEmb hm τ).toEmbedding =
        B.filter (fun x => m ∣ (B.filter (· < x)).card) := by
      ext x
      simp only [φ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hmem : headEmb hm τ i ∈ chunkHeads (m := m) τ.1.1 :=
          Finset.orderEmbOfFin_mem (chunkHeads (m := m) τ.1.1) (card_chunkHeads hm τ) i
        rw [mem_chunkHeads_iff] at hmem
        have hxB : headEmb hm τ i ∈ B := (τ.1.1.part_eq_iff_mem hB).1 hi
        rw [hi] at hmem
        exact ⟨hxB, hmem⟩
      · rintro ⟨hxB, hdiv⟩
        have hpart : τ.1.1.part x = B := (τ.1.1.part_eq_iff_mem hB).2 hxB
        have hxH : x ∈ chunkHeads (m := m) τ.1.1 := by
          rw [mem_chunkHeads_iff, hpart]
          exact hdiv
        have hxR : x ∈ Set.range (headEmb hm τ) := by
          dsimp [headEmb]
          rw [Finset.range_orderEmbOfFin]
          exact hxH
        obtain ⟨i, rfl⟩ := hxR
        exact ⟨i, hpart, rfl⟩
    have hc : (φ B).card = (B.filter (fun x => m ∣ (B.filter (· < x)).card)).card := by
      rw [← hmap, Finset.card_map]
    rw [hc, card_chunkHeads_block hm B (τ.2 B hB), Nat.mul_div_cancel' (τ.2 B hB)]
  have hparts : π0.parts = τ.1.1.parts.image φ := by
    ext S
    constructor
    · intro hS
      obtain ⟨i, hi⟩ := π0.nonempty_of_mem_parts hS
      refine Finset.mem_image.2 ⟨τ.1.1.part (headEmb hm τ i), part_mem_univ τ.1.1 _, ?_⟩
      ext j
      rw [← (π0.part_eq_iff_mem hS).2 hi]
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← decomposeLevel_zero_part_eq hm τ j i, part_eq_part_iff]
    · rintro hS
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hS
      have hBpos : 0 < B.card := Finset.card_pos.2 (τ.1.1.nonempty_of_mem_parts hB)
      have hφpos : 0 < (φ B).card := by
        have h1 := hφ_card B hB
        exact Nat.pos_of_mul_pos_left (h1.symm ▸ hBpos)
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hφpos
      have hiB : τ.1.1.part (headEmb hm τ i) = B := by
        simpa [φ] using hi
      have heq : π0.part i = φ B := by
        ext j
        simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hiB, ← decomposeLevel_zero_part_eq hm τ j i, part_eq_part_iff]
      rw [← heq]
      exact part_mem_univ π0 i
  have hinj : Set.InjOn φ (τ.1.1.parts : Set (Finset (Fin (m * n)))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hpos : 0 < (φ B₁).card := by
      have h1 := hφ_card B₁ hB₁
      have h2 : 0 < B₁.card := Finset.card_pos.2 (τ.1.1.nonempty_of_mem_parts hB₁)
      exact Nat.pos_of_mul_pos_left (h1.symm ▸ h2)
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    have hi1 : τ.1.1.part (headEmb hm τ i) = B₁ := by simpa [φ] using hi
    have hi2 : τ.1.1.part (headEmb hm τ i) = B₂ := by
      rw [heq] at hi
      simpa [φ] using hi
    exact hi1.symm.trans hi2
  simp only [blockProfile, π0] at *
  rw [hparts, Multiset.map_map]
  have hval : (τ.1.1.parts.image φ).val = τ.1.1.parts.val.map φ := by
    rw [Finset.image_val_of_injOn hinj]
  rw [hval, Multiset.map_map]
  refine Multiset.map_congr rfl (fun B hB => ?_)
  exact (hφ_card B hB).symm

/- Section 3: Tree, MTree, expand/contract -/

inductive Tree where
  | leaf
  | link (gap rest : Tree)
  deriving DecidableEq

def Tree.points : Tree → ℕ
  | .leaf => 0
  | .link a b => 1 + a.points + b.points

def Tree.profile : Tree → ℕ → Multiset ℕ
  | .leaf, k => if k = 0 then 0 else {k}
  | .link a b, k => a.profile 0 + b.profile (k + 1)

inductive MTree (m : ℕ) where
  | empty
  | node (kids : Fin (m + 1) → MTree m)

def MTree.points {m : ℕ} : MTree m → ℕ
  | .empty => 0
  | .node kids => 1 + ∑ s : Fin (m + 1), (kids s).points

def chainLinks {m : ℕ} (f : Fin (m + 1) → Tree) : (k : ℕ) → k ≤ m → Tree
  | 0, _ => f ⟨m, Nat.lt_succ_self m⟩
  | k + 1, hk => .link (f ⟨m - 1 - k, by omega⟩) (chainLinks f k (by omega))

def expand {m : ℕ} : MTree m → Tree
  | .empty => .leaf
  | .node kids => chainLinks (fun s => expand (kids s)) m le_rfl

lemma chainLinks_points {m : ℕ} (f : Fin (m + 1) → Tree) :
    ∀ k (hk : k ≤ m),
      (chainLinks f k hk).points =
        k + (f ⟨m, Nat.lt_succ_self m⟩).points +
          ∑ s : Fin (m + 1) with m - k ≤ s.val ∧ s.val < m, (f s).points
  | 0, _ => by
    simp [chainLinks]
  | k + 1, hk => by
    rw [chainLinks, Tree.points, chainLinks_points f k (by omega)]
    have hset : (Finset.univ.filter (fun s : Fin (m + 1) => m - (k + 1) ≤ s.val ∧ s.val < m)) =
        insert ⟨m - 1 - k, by omega⟩
          (Finset.univ.filter (fun s : Fin (m + 1) => m - k ≤ s.val ∧ s.val < m)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m - 1 - k, by omega⟩ : Fin (m + 1)) ∉
        Finset.univ.filter (fun s : Fin (m + 1) => m - k ≤ s.val ∧ s.val < m) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset, Finset.sum_insert hnotmem]
    omega

lemma expand_points {m : ℕ} (d : MTree m) : (expand d).points = m * d.points := by
  induction d with
  | empty => simp [expand, Tree.points, MTree.points]
  | node kids ih =>
    simp only [expand, MTree.points, chainLinks_points]
    have hsplit : ∑ s : Fin (m + 1), (expand (kids s)).points =
        (expand (kids ⟨m, Nat.lt_succ_self m⟩)).points +
          ∑ s : Fin (m + 1) with m - m ≤ s.val ∧ s.val < m, (expand (kids s)).points := by
      have hnm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉
          Finset.univ.filter (fun s : Fin (m + 1) => m - m ≤ s.val ∧ s.val < m) := by simp
      have hsum_ins := Finset.sum_insert (f := fun s : Fin (m + 1) => (expand (kids s)).points) hnm
      rw [← hsum_ins]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        Nat.sub_self, Nat.zero_le, true_iff]
      omega
    have hsum : ∑ s : Fin (m + 1), (expand (kids s)).points =
        m * ∑ s : Fin (m + 1), (kids s).points := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => ih s)
    linarith

lemma chainLinks_profile {m : ℕ} (f : Fin (m + 1) → Tree) :
    ∀ k (hk : k ≤ m) (acc : ℕ),
      (chainLinks f k hk).profile acc =
        (f ⟨m, Nat.lt_succ_self m⟩).profile (acc + k) +
          ∑ s : Fin (m + 1) with m - k ≤ s.val ∧ s.val < m, (f s).profile 0
  | 0, _, acc => by simp [chainLinks]
  | k + 1, hk, acc => by
    rw [chainLinks, Tree.profile, chainLinks_profile f k (by omega) (acc + 1)]
    have hset : (Finset.univ.filter (fun s : Fin (m + 1) => m - (k + 1) ≤ s.val ∧ s.val < m)) =
        insert ⟨m - 1 - k, by omega⟩
          (Finset.univ.filter (fun s : Fin (m + 1) => m - k ≤ s.val ∧ s.val < m)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m - 1 - k, by omega⟩ : Fin (m + 1)) ∉
        Finset.univ.filter (fun s : Fin (m + 1) => m - k ≤ s.val ∧ s.val < m) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset, Finset.sum_insert hnotmem, show acc + 1 + k = acc + (k + 1) by omega]
    ac_rfl

lemma mem_finset_sum_multiset {α β : Type*} [DecidableEq α] {S : Finset α}
    {f : α → Multiset β} {x : β} :
    x ∈ ∑ a ∈ S, f a ↔ ∃ a ∈ S, x ∈ f a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    simp

lemma expand_profile_dvd {m : ℕ} (d : MTree m) :
    ∀ acc : ℕ, ∀ p ∈ (expand d).profile (m * acc), m ∣ p := by
  induction d with
  | empty =>
    intro acc p hp
    simp only [expand, Tree.profile] at hp
    split_ifs at hp with h
    · simp at hp
    · simp only [Multiset.mem_singleton] at hp
      exact hp ▸ dvd_mul_right m acc
  | node kids ih =>
    intro acc p hp
    rw [expand, chainLinks_profile] at hp
    rw [show m * acc + m = m * (acc + 1) by ring] at hp
    rcases Multiset.mem_add.1 hp with h1 | h2
    · exact ih ⟨m, Nat.lt_succ_self m⟩ (acc + 1) p h1
    · rw [mem_finset_sum_multiset] at h2
      obtain ⟨s, _, hs⟩ := h2
      simpa using ih s 0 p hs

/-- Peel `k` links off the right spine of `t`, returning `(gaps, rest)` if at least `k` links exist. -/
def peelLinks : (k : ℕ) → Tree → Option ((Fin k → Tree) × Tree)
  | 0, t => some (Fin.elim0, t)
  | k + 1, .leaf => none
  | k + 1, .link a b =>
    (peelLinks k b).map fun ⟨g, r⟩ =>
      (Fin.cons a g, r)

lemma peelLinks_points_lt : ∀ k t g r, peelLinks k t = some (g, r) →
    r.points + k ≤ t.points ∧ ∀ i : Fin k, (g i).points < t.points
  | 0, t, g, r, h => by
    simp only [peelLinks, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simp [h.2], fun i => Fin.elim0 i⟩
  | k + 1, .leaf, _, _, h => by simp [peelLinks] at h
  | k + 1, .link a b, g, r, h => by
    simp only [peelLinks, Option.map_eq_some_iff] at h
    obtain ⟨⟨g', r'⟩, hpeel, hpair⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hr, hg⟩ := peelLinks_points_lt k b g' r' hpeel
    refine ⟨by simp [Tree.points]; omega, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [Tree.points]; omega
    · intro j
      have := hg j
      simp [Tree.points]
      omega

def contract (m : ℕ) (hm : 0 < m) (t : Tree) : MTree m :=
  match h : peelLinks m t with
  | none => .empty
  | some (g, r) =>
    .node (Fin.lastCases (contract m hm r) (fun i => contract m hm (g i)))
termination_by t.points
decreasing_by
  · have := (peelLinks_points_lt m t g r h).1; omega
  · exact (peelLinks_points_lt m t g r h).2 i

lemma peelLinks_chainLinks {m : ℕ} (f : Fin (m + 1) → Tree) :
    ∀ k (hk : k ≤ m),
      peelLinks k (chainLinks f k hk) =
        some (fun i : Fin k => f ⟨m - k + i.val, by omega⟩, f ⟨m, Nat.lt_succ_self m⟩)
  | 0, _ => by
    simp only [peelLinks, chainLinks, Option.some.injEq, Prod.mk.injEq, and_true]
    ext i; exact Fin.elim0 i
  | k + 1, hk => by
    rw [chainLinks, peelLinks, peelLinks_chainLinks f k (by omega)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
      congr 1; exact Fin.ext (by dsimp; omega)
    · intro j
      simp only [Fin.cons_succ, Fin.val_succ]
      congr 1; exact Fin.ext (by dsimp; omega)

lemma contract_expand {m : ℕ} (hm : 0 < m) (d : MTree m) : contract m hm (expand d) = d := by
  induction d with
  | empty =>
    rw [expand, contract]
    cases m with
    | zero => omega
    | succ m' => simp [peelLinks]
  | node kids ih =>
    rw [expand]
    conv_lhs => rw [contract]
    have hpeel := peelLinks_chainLinks (fun s => expand (kids s)) m le_rfl
    split
    · next h => rw [hpeel] at h; cases h
    · next g r h =>
      rw [hpeel] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      congr 1
      ext s
      refine Fin.lastCases ?_ ?_ s
      · simp only [Fin.lastCases_last]
        exact ih (Fin.last m)
      · intro i
        simp only [Fin.lastCases_castSucc, Nat.sub_self, Nat.zero_add]
        exact ih i.castSucc

lemma peelLinks_none_imp_mem : ∀ k t acc, t ≠ .leaf → peelLinks k t = none →
    ∃ r, 0 < r ∧ r < k ∧ (acc + r) ∈ t.profile acc
  | 0, _, _, _, h => by simp [peelLinks] at h
  | k + 1, .leaf, _, hne, _ => absurd rfl hne
  | k + 1, .link a b, acc, _, h => by
    simp only [peelLinks, Option.map_eq_none_iff] at h
    cases b with
    | leaf =>
      cases k with
      | zero => simp [peelLinks] at h
      | succ k' =>
        refine ⟨1, by omega, by omega, ?_⟩
        rw [Tree.profile, Multiset.mem_add]
        right
        simp [Tree.profile]
    | link a' b' =>
      obtain ⟨r, hr0, hrk, hmem⟩ := peelLinks_none_imp_mem k (.link a' b') (acc + 1) (by simp) h
      refine ⟨r + 1, by omega, by omega, ?_⟩
      rw [Tree.profile, Multiset.mem_add]
      right
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmem

lemma chainLinks_congr {m : ℕ} (f₁ f₂ : Fin (m + 1) → Tree) :
    ∀ k (hk : k ≤ m),
      f₁ ⟨m, Nat.lt_succ_self m⟩ = f₂ ⟨m, Nat.lt_succ_self m⟩ →
      (∀ s : Fin (m + 1), m - k ≤ s.val → s.val < m → f₁ s = f₂ s) →
      chainLinks f₁ k hk = chainLinks f₂ k hk
  | 0, _, hm, _ => by simp [chainLinks, hm]
  | k + 1, hk, hm, hmid => by
    simp only [chainLinks]
    congr 1
    · exact hmid ⟨m - 1 - k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · exact chainLinks_congr f₁ f₂ k (by omega) hm (fun s h1 h2 => hmid s (by omega) h2)

lemma peelLinks_eq_chainLinks {m : ℕ} :
    ∀ k (hk : k ≤ m) t g r, peelLinks k t = some (g, r) →
      t = chainLinks (Fin.lastCases (motive := fun _ => Tree) r
        (fun i : Fin m => if h : m - k ≤ i.val then g ⟨i.val - (m - k), by omega⟩ else .leaf)) k hk
  | 0, _, t, g, r, h => by
    simp only [peelLinks, Option.some.injEq, Prod.mk.injEq] at h
    have hfm : Fin.lastCases (motive := fun _ => Tree) r
        (fun i : Fin m => if _ : m - 0 ≤ i.val then g ⟨i.val - (m - 0), by omega⟩ else .leaf)
        ⟨m, Nat.lt_succ_self m⟩ = r := Fin.lastCases_last
    simp only [chainLinks, hfm, h.2]
  | k + 1, hk, .leaf, _, _, h => by simp [peelLinks] at h
  | k + 1, hk, .link a b, g, r, h => by
    simp only [peelLinks, Option.map_eq_some_iff] at h
    obtain ⟨⟨g', r'⟩, hpeel, hpair⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [chainLinks]
    congr 1
    · have hlt : m - 1 - k < m := by omega
      change a = Fin.lastCases (motive := fun _ => Tree) r' _ (Fin.castSucc ⟨m - 1 - k, hlt⟩)
      simp only [Fin.lastCases_castSucc]
      have hge : m - (k + 1) ≤ m - 1 - k := by omega
      rw [dif_pos hge]
      have hz : (⟨m - 1 - k - (m - (k + 1)), by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by dsimp; omega)
      rw [hz, Fin.cons_zero]
    · have ih := peelLinks_eq_chainLinks (m := m) k (by omega) b g' r' hpeel
      rw [ih]
      let f₁ : Fin (m + 1) → Tree := Fin.lastCases (motive := fun _ => Tree) r'
        (fun i : Fin m => if h : m - k ≤ i.val then g' ⟨i.val - (m - k), by have := i.isLt; omega⟩ else .leaf)
      let f₂ : Fin (m + 1) → Tree := Fin.lastCases (motive := fun _ => Tree) r'
        (fun i : Fin m => if h : m - (k + 1) ≤ i.val then Fin.cons (α := fun _ => Tree) a g' ⟨i.val - (m - (k + 1)), by have := i.isLt; omega⟩ else .leaf)
      have h1 : f₁ ⟨m, Nat.lt_succ_self m⟩ = r' := Fin.lastCases_last
      have h2 : f₂ ⟨m, Nat.lt_succ_self m⟩ = r' := Fin.lastCases_last
      refine chainLinks_congr f₁ f₂ k (by omega) (h1.trans h2.symm) (fun s h1' h2' => ?_)
      have hs : s = Fin.castSucc ⟨s.val, h2'⟩ := Fin.ext rfl
      rw [hs]
      simp only [f₁, f₂, Fin.lastCases_castSucc, h1', ↓reduceDIte, show m - (k + 1) ≤ s.val by omega]
      have hidx : (⟨s.val - (m - (k + 1)), by omega⟩ : Fin (k + 1)) =
          Fin.succ ⟨s.val - (m - k), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, Fin.cons_succ]

lemma expand_contract {m : ℕ} (hm : 0 < m) (t : Tree) :
    ∀ acc : ℕ, (∀ p ∈ t.profile (m * acc), m ∣ p) → expand (contract m hm t) = t := by
  induction ht : t.points using Nat.strong_induction_on generalizing t with
  | h n ih =>
    intro acc hdiv
    cases t with
    | leaf =>
      rw [contract]
      cases m with
      | zero => omega
      | succ m' => simp [peelLinks, expand]
    | link a b =>
      rw [contract]
      cases h : peelLinks m (Tree.link a b) with
      | none =>
        obtain ⟨r, hr0, hrm, hmem⟩ := peelLinks_none_imp_mem m (Tree.link a b) (m * acc) (by simp) h
        have hd := hdiv (m * acc + r) hmem
        have hr_dvd : m ∣ r := (Nat.dvd_add_right (dvd_mul_right m acc)).1 hd
        have : m ≤ r := Nat.le_of_dvd hr0 hr_dvd
        omega
      | some gr =>
        rcases gr with ⟨g, r⟩
        have hlt := peelLinks_points_lt m (Tree.link a b) g r h
        let f : Fin (m + 1) → Tree := Fin.lastCases (motive := fun _ => Tree) r
          (fun i : Fin m => if _ : m - m ≤ i.val then g ⟨i.val - (m - m), by omega⟩ else .leaf)
        have heq : Tree.link a b = chainLinks f m le_rfl :=
          peelLinks_eq_chainLinks m le_rfl (Tree.link a b) g r h
        have hprof : (Tree.link a b).profile (m * acc) =
            r.profile (m * (acc + 1)) +
              ∑ s : Fin (m + 1) with m - m ≤ s.val ∧ s.val < m, (f s).profile 0 := by
          conv_lhs => rw [heq]
          rw [chainLinks_profile]
          have hfm : f ⟨m, Nat.lt_succ_self m⟩ = r := Fin.lastCases_last
          rw [hfm, show m * acc + m = m * (acc + 1) by ring]
        simp only [expand]
        conv_rhs => rw [heq]
        refine chainLinks_congr _ _ m le_rfl ?_ ?_
        · have h1 : (Fin.lastCases (contract m hm r) (fun i => contract m hm (g i)) ⟨m, Nat.lt_succ_self m⟩) =
              contract m hm r := Fin.lastCases_last
          have h2 : f ⟨m, Nat.lt_succ_self m⟩ = r := Fin.lastCases_last
          rw [h1, h2]
          refine ih r.points (by omega) r rfl (acc + 1) (fun p hp => ?_)
          exact hdiv p (by rw [hprof]; exact Multiset.mem_add.2 (.inl hp))
        · intro s _ hs2
          have hs : s = Fin.castSucc ⟨s.val, hs2⟩ := Fin.ext rfl
          rw [hs]
          simp only [f, Fin.lastCases_castSucc, Nat.sub_self, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
          refine ih (g ⟨s.val, hs2⟩).points (by have := hlt.2 ⟨s.val, hs2⟩; omega) (g ⟨s.val, hs2⟩) rfl 0 (fun p hp => ?_)
          apply hdiv p
          rw [hprof, Multiset.mem_add]
          right
          rw [mem_finset_sum_multiset]
          refine ⟨s, by simp [hs2], ?_⟩
          rw [hs]
          simp only [f, Fin.lastCases_castSucc, Nat.sub_self, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
          exact hp

/- Section 4: Tree <-> NC bijection -/

def treeBlockMin : (t : Tree) → Fin t.points → ℕ
  | .leaf, i => Fin.elim0 i
  | .link a b, i =>
    if h0 : i.val = 0 then 0
    else if h1 : i.val - 1 < a.points then
      1 + treeBlockMin a ⟨i.val - 1, h1⟩
    else
      let j := treeBlockMin b ⟨i.val - 1 - a.points, by have _h := i.isLt; simp [Tree.points] at _h; omega⟩
      if j = 0 then 0 else 1 + a.points + j

lemma treeBlockMin_zero {a b : Tree} :
    treeBlockMin (Tree.link a b) ⟨0, by simp [Tree.points]⟩ = 0 := by
  simp [treeBlockMin]

lemma treeBlockMin_zero_of_pos (t : Tree) (ht : 0 < t.points) :
    treeBlockMin t ⟨0, ht⟩ = 0 := by
  cases t with
  | leaf => simp [Tree.points] at ht
  | link a b => exact treeBlockMin_zero

lemma treeBlockMin_le : ∀ (t : Tree) (i : Fin t.points), treeBlockMin t i ≤ i.val
  | .leaf, i => Fin.elim0 i
  | .link a b, i => by
    simp only [treeBlockMin]
    split_ifs with h0 h1 hj
    · omega
    · have h := treeBlockMin_le a ⟨i.val - 1, h1⟩; dsimp at h; omega
    · omega
    · have h := treeBlockMin_le b ⟨i.val - 1 - a.points, by have _h := i.isLt; simp [Tree.points] at _h; omega⟩; dsimp at h; omega

lemma treeBlockMin_lt (t : Tree) (i : Fin t.points) : treeBlockMin t i < t.points :=
  lt_of_le_of_lt (treeBlockMin_le t i) i.isLt

lemma treeBlockMin_eq_zero_of_pos_link {a b : Tree} {i : Fin (Tree.link a b).points}
    (hi : 1 + a.points ≤ i.val) :
    treeBlockMin (Tree.link a b) i = 0 ↔
      treeBlockMin b ⟨i.val - 1 - a.points, by have _h := i.isLt; simp [Tree.points] at _h; omega⟩ = 0 := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : ¬ (i.val - 1 < a.points) := by omega
  simp only [treeBlockMin, h0, ↓reduceDIte, h1]
  split_ifs with hj
  · exact ⟨fun _ => hj, fun _ => rfl⟩
  · exact ⟨fun h => by omega, fun h => absurd h hj⟩

lemma treeBlockMin_in_gap {a b : Tree} {i : Fin (Tree.link a b).points}
    (h0 : 0 < i.val) (h1 : i.val - 1 < a.points) :
    1 ≤ treeBlockMin (Tree.link a b) i ∧ treeBlockMin (Tree.link a b) i ≤ a.points := by
  have hne : i.val ≠ 0 := by omega
  simp only [treeBlockMin, hne, ↓reduceDIte, h1]
  have hlt := treeBlockMin_lt a ⟨i.val - 1, h1⟩
  omega

lemma treeBlockMin_in_rest {a b : Tree} {i : Fin (Tree.link a b).points}
    (hi : 1 + a.points ≤ i.val) :
    treeBlockMin (Tree.link a b) i = 0 ∨ 1 + a.points < treeBlockMin (Tree.link a b) i := by
  have hne : i.val ≠ 0 := by omega
  have h1 : ¬ (i.val - 1 < a.points) := by omega
  simp only [treeBlockMin, hne, ↓reduceDIte, h1]
  split_ifs with hj
  · left; rfl
  · right; omega

lemma treeBlockMin_noncrossing : ∀ (t : Tree) (x y z w : Fin t.points),
    x < y → y < z → z < w →
    treeBlockMin t x = treeBlockMin t z →
    treeBlockMin t y = treeBlockMin t w →
    treeBlockMin t x = treeBlockMin t y
  | .leaf, x, _, _, _, _, _, _, _, _ => Fin.elim0 x
  | .link a b, x, y, z, w, hxy, hyz, hzw, hxz, hyw => by
    by_cases hx0 : x.val = 0
    · have hfx : treeBlockMin (Tree.link a b) x = 0 := by simp [treeBlockMin, hx0]
      have hfz : treeBlockMin (Tree.link a b) z = 0 := hxz.symm.trans hfx
      have hz_ge : 1 + a.points ≤ z.val := by
        by_contra hlt
        have hz0 : 0 < z.val := by omega
        have h1 : z.val - 1 < a.points := by omega
        have := (treeBlockMin_in_gap hz0 h1).1
        omega
      have hy_ge : 1 + a.points ≤ y.val := by
        by_contra hlt
        have hy0 : 0 < y.val := by omega
        have h1 : y.val - 1 < a.points := by omega
        have hyb := treeBlockMin_in_gap hy0 h1
        have hwb := treeBlockMin_in_rest (a := a) (b := b) (i := w) (by omega)
        omega
      by_cases hy_eq : y.val = 1 + a.points
      · have hfy : treeBlockMin (Tree.link a b) y = 0 := by
          rw [treeBlockMin_eq_zero_of_pos_link hy_ge]
          cases b with
          | leaf => have _h := y.isLt; simp [Tree.points] at _h; omega
          | link b1 b2 =>
            have : (⟨y.val - 1 - a.points, by have _h := y.isLt; simp [Tree.points] at _h ⊢; omega⟩ : Fin (Tree.link b1 b2).points) =
                ⟨0, by simp [Tree.points]⟩ := Fin.ext (by dsimp; omega)
            rw [this, treeBlockMin_zero]
        rw [hfx, hfy]
      · by_cases hfy0 : treeBlockMin (Tree.link a b) y = 0
        · rw [hfx, hfy0]
        · have hfw0 : treeBlockMin (Tree.link a b) w ≠ 0 := by omega
          have hb_pos : 0 < b.points := by have _h := y.isLt; simp [Tree.points] at _h; omega
          let b0 : Fin b.points := ⟨0, hb_pos⟩
          let y' : Fin b.points := ⟨y.val - 1 - a.points, by have _h := y.isLt; simp [Tree.points] at _h; omega⟩
          let z' : Fin b.points := ⟨z.val - 1 - a.points, by have _h := z.isLt; simp [Tree.points] at _h; omega⟩
          let w' : Fin b.points := ⟨w.val - 1 - a.points, by have _h := w.isLt; simp [Tree.points] at _h; omega⟩
          have hb0_zero : treeBlockMin b b0 = 0 := by
            cases b with
            | leaf => simp [Tree.points] at hb_pos
            | link b1 b2 => exact treeBlockMin_zero
          have hz'_zero : treeBlockMin b z' = 0 := (treeBlockMin_eq_zero_of_pos_link hz_ge).1 hfz
          have hy'_ne : treeBlockMin b y' ≠ 0 := fun h => hfy0 ((treeBlockMin_eq_zero_of_pos_link hy_ge).2 h)
          have hw'_ne : treeBlockMin b w' ≠ 0 := fun h => hfw0 ((treeBlockMin_eq_zero_of_pos_link (by omega)).2 h)
          have hyw' : treeBlockMin b y' = treeBlockMin b w' := by
            have hy_val : treeBlockMin (Tree.link a b) y = 1 + a.points + treeBlockMin b y' := by
              have h1 : y.val ≠ 0 := by omega
              have h2 : ¬ (y.val - 1 < a.points) := by omega
              simp [treeBlockMin, h1, h2, hy'_ne, y']
            have hw_val : treeBlockMin (Tree.link a b) w = 1 + a.points + treeBlockMin b w' := by
              have h1 : w.val ≠ 0 := by omega
              have h2 : ¬ (w.val - 1 < a.points) := by omega
              simp [treeBlockMin, h1, h2, hw'_ne, w']
            omega
          have hcontra := treeBlockMin_noncrossing b b0 y' z' w'
            (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))
            (Fin.mk_lt_mk.2 (by omega))
            (hb0_zero.trans hz'_zero.symm) hyw'
          rw [hb0_zero] at hcontra
          exact absurd hcontra.symm hy'_ne
    · by_cases hx1 : x.val - 1 < a.points
      · have hxb := treeBlockMin_in_gap (a := a) (b := b) (i := x) (by omega) hx1
        have hz1 : z.val - 1 < a.points := by
          by_contra hge
          have hzb := treeBlockMin_in_rest (a := a) (b := b) (i := z) (by omega)
          omega
        have hy1 : y.val - 1 < a.points := by omega
        have hyb := treeBlockMin_in_gap (a := a) (b := b) (i := y) (by omega) hy1
        have hw1 : w.val - 1 < a.points := by
          by_contra hge
          have hwb := treeBlockMin_in_rest (a := a) (b := b) (i := w) (by omega)
          omega
        have hfx : treeBlockMin (Tree.link a b) x = 1 + treeBlockMin a ⟨x.val - 1, hx1⟩ := by
          simp [treeBlockMin, hx0, hx1]
        have hfy : treeBlockMin (Tree.link a b) y = 1 + treeBlockMin a ⟨y.val - 1, hy1⟩ := by
          simp [treeBlockMin, show y.val ≠ 0 by omega, hy1]
        have hfz : treeBlockMin (Tree.link a b) z = 1 + treeBlockMin a ⟨z.val - 1, hz1⟩ := by
          simp [treeBlockMin, show z.val ≠ 0 by omega, hz1]
        have hfw : treeBlockMin (Tree.link a b) w = 1 + treeBlockMin a ⟨w.val - 1, hw1⟩ := by
          simp [treeBlockMin, show w.val ≠ 0 by omega, hw1]
        rw [hfx, hfy]
        congr 1
        exact treeBlockMin_noncrossing a ⟨x.val - 1, hx1⟩ ⟨y.val - 1, hy1⟩
          ⟨z.val - 1, hz1⟩ ⟨w.val - 1, hw1⟩
          (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))
          (by omega) (by omega)
      · -- All four x, y, z, w lie in b!
        let x' : Fin b.points := ⟨x.val - 1 - a.points, by have _h := x.isLt; simp [Tree.points] at _h; omega⟩
        let y' : Fin b.points := ⟨y.val - 1 - a.points, by have _h := y.isLt; simp [Tree.points] at _h; omega⟩
        let z' : Fin b.points := ⟨z.val - 1 - a.points, by have _h := z.isLt; simp [Tree.points] at _h; omega⟩
        let w' : Fin b.points := ⟨w.val - 1 - a.points, by have _h := w.isLt; simp [Tree.points] at _h; omega⟩
        have hconv : ∀ (u v : Fin (Tree.link a b).points)
            (hu : 1 + a.points ≤ u.val) (hv : 1 + a.points ≤ v.val),
            treeBlockMin (Tree.link a b) u = treeBlockMin (Tree.link a b) v ↔
              treeBlockMin b ⟨u.val - 1 - a.points, by have _h := u.isLt; simp [Tree.points] at _h; omega⟩ =
                treeBlockMin b ⟨v.val - 1 - a.points, by have _h := v.isLt; simp [Tree.points] at _h; omega⟩ := by
          intro u v hu hv
          have hu0 : u.val ≠ 0 := by omega
          have hu1 : ¬ (u.val - 1 < a.points) := by omega
          have hv0 : v.val ≠ 0 := by omega
          have hv1 : ¬ (v.val - 1 < a.points) := by omega
          simp only [treeBlockMin, hu0, hu1, hv0, hv1, ↓reduceDIte]
          split_ifs with h1 h2 <;> omega
        rw [hconv x y (by omega) (by omega)]
        exact treeBlockMin_noncrossing b x' y' z' w'
          (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))
          (Fin.mk_lt_mk.2 (by omega))
          ((hconv x z (by omega) (by omega)).1 hxz)
          ((hconv y w (by omega) (by omega)).1 hyw)

noncomputable def treeToNC (t : Tree) : NC t.points := by
  classical
  exact ⟨Finpartition.ofSetoid (Setoid.ker (treeBlockMin t)), by
    rw [isNoncrossing_iff_part]
    intro a b c d hab hbc hcd hac hbd
    rw [ofSetoid_ker_part_eq] at hac hbd ⊢
    exact treeBlockMin_noncrossing t a b c d hab hbc hcd hac hbd⟩

lemma treeToNC_part_eq (t : Tree) (i j : Fin t.points) :
    (treeToNC t).1.part i = (treeToNC t).1.part j ↔ treeBlockMin t i = treeBlockMin t j := by
  classical
  exact ofSetoid_ker_part_eq (treeBlockMin t) i j

lemma treeBlockMin_inj : ∀ (t₁ t₂ : Tree) (h : t₁.points = t₂.points),
    (∀ i j : Fin t₁.points,
      treeBlockMin t₁ i = treeBlockMin t₁ j ↔
        treeBlockMin t₂ (i.cast h) = treeBlockMin t₂ (j.cast h)) →
    t₁ = t₂
  | .leaf, .leaf, _, _ => rfl
  | .leaf, .link _ _, h, _ => by simp [Tree.points] at h; omega
  | .link _ _, .leaf, h, _ => by simp [Tree.points] at h
  | .link a₁ b₁, .link a₂ b₂, h, hiff => by
    have ha_eq : a₁.points = a₂.points := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · cases b₁ with
        | leaf => simp [Tree.points] at h; omega
        | link c₁ d₁ =>
          let i0 : Fin (Tree.link a₁ (Tree.link c₁ d₁)).points := ⟨0, by simp [Tree.points]⟩
          let i1 : Fin (Tree.link a₁ (Tree.link c₁ d₁)).points :=
            ⟨1 + a₁.points, by simp [Tree.points]⟩
          have h1 : treeBlockMin (Tree.link a₁ (Tree.link c₁ d₁)) i0 =
              treeBlockMin (Tree.link a₁ (Tree.link c₁ d₁)) i1 := by
            rw [treeBlockMin_zero, eq_comm, treeBlockMin_eq_zero_of_pos_link (by dsimp [i1]; omega)]
            have h0 : (⟨i1.val - 1 - a₁.points, by have _h := i1.isLt; simp [Tree.points] at _h ⊢; omega⟩ :
                Fin (Tree.link c₁ d₁).points) = ⟨0, by simp [Tree.points]⟩ := Fin.ext (by dsimp [i1]; omega)
            rw [h0, treeBlockMin_zero]
          have h2 := (hiff i0 i1).1 h1
          have h20 : treeBlockMin (Tree.link a₂ b₂) (i0.cast h) = 0 := treeBlockMin_zero
          have h21 := (treeBlockMin_in_gap (a := a₂) (b := b₂) (i := i1.cast h)
            (by dsimp [i1]; omega) (by dsimp [i1]; omega)).1
          omega
      · cases b₂ with
        | leaf => simp [Tree.points] at h; omega
        | link c₂ d₂ =>
          let j0 : Fin (Tree.link a₁ b₁).points := ⟨0, by simp [Tree.points]⟩
          let j1 : Fin (Tree.link a₁ b₁).points := ⟨1 + a₂.points, by simp [Tree.points] at h ⊢; omega⟩
          have h2 : treeBlockMin (Tree.link a₂ (Tree.link c₂ d₂)) (j0.cast h) =
              treeBlockMin (Tree.link a₂ (Tree.link c₂ d₂)) (j1.cast h) := by
            have hj0c : j0.cast h = ⟨0, by simp [Tree.points]⟩ := Fin.ext rfl
            rw [hj0c, treeBlockMin_zero, eq_comm, treeBlockMin_eq_zero_of_pos_link (by dsimp [j1]; omega)]
            have h0 : (⟨(j1.cast h).val - 1 - a₂.points, by have _h := (j1.cast h).isLt; simp [Tree.points] at _h ⊢; omega⟩ :
                Fin (Tree.link c₂ d₂).points) = ⟨0, by simp [Tree.points]⟩ := Fin.ext (by dsimp [j1]; omega)
            rw [h0, treeBlockMin_zero]
          have h1 := (hiff j0 j1).2 h2
          have h10 : treeBlockMin (Tree.link a₁ b₁) j0 = 0 := treeBlockMin_zero
          have h11 := (treeBlockMin_in_gap (a := a₁) (b := b₁) (i := j1)
            (by dsimp [j1]; omega) (by dsimp [j1]; omega)).1
          omega
    have hb_eq : b₁.points = b₂.points := by simp [Tree.points] at h; omega
    have ha : a₁ = a₂ := by
      refine treeBlockMin_inj a₁ a₂ ha_eq (fun i j => ?_)
      let i' : Fin (Tree.link a₁ b₁).points := ⟨1 + i.val, by simp [Tree.points]; omega⟩
      let j' : Fin (Tree.link a₁ b₁).points := ⟨1 + j.val, by simp [Tree.points]; omega⟩
      have hsub := hiff i' j'
      have hi1 : treeBlockMin (Tree.link a₁ b₁) i' = 1 + treeBlockMin a₁ i := by
        simp [treeBlockMin, i']
      have hj1 : treeBlockMin (Tree.link a₁ b₁) j' = 1 + treeBlockMin a₁ j := by
        simp [treeBlockMin, j']
      have hi2 : treeBlockMin (Tree.link a₂ b₂) (i'.cast h) = 1 + treeBlockMin a₂ (i.cast ha_eq) := by
        have hlt : (i'.cast h).val - 1 < a₂.points := by dsimp [i']; omega
        simp only [treeBlockMin, show (i'.cast h).val ≠ 0 by dsimp [i']; omega, ↓reduceDIte, hlt]
        congr 2; exact Fin.ext (by dsimp [i']; omega)
      have hj2 : treeBlockMin (Tree.link a₂ b₂) (j'.cast h) = 1 + treeBlockMin a₂ (j.cast ha_eq) := by
        have hlt : (j'.cast h).val - 1 < a₂.points := by dsimp [j']; omega
        simp only [treeBlockMin, show (j'.cast h).val ≠ 0 by dsimp [j']; omega, ↓reduceDIte, hlt]
        congr 2; exact Fin.ext (by dsimp [j']; omega)
      omega
    have hb : b₁ = b₂ := by
      refine treeBlockMin_inj b₁ b₂ hb_eq (fun i j => ?_)
      let i' : Fin (Tree.link a₁ b₁).points := ⟨1 + a₁.points + i.val, by simp [Tree.points]⟩
      let j' : Fin (Tree.link a₁ b₁).points := ⟨1 + a₁.points + j.val, by simp [Tree.points]⟩
      have hsub := hiff i' j'
      have hconv1 : treeBlockMin (Tree.link a₁ b₁) i' = treeBlockMin (Tree.link a₁ b₁) j' ↔
          treeBlockMin b₁ i = treeBlockMin b₁ j := by
        have hi0 : i'.val ≠ 0 := by dsimp [i']; omega
        have hi1 : ¬ (i'.val - 1 < a₁.points) := by dsimp [i']; omega
        have hj0 : j'.val ≠ 0 := by dsimp [j']; omega
        have hj1 : ¬ (j'.val - 1 < a₁.points) := by dsimp [j']; omega
        simp only [treeBlockMin, hi0, hi1, hj0, hj1, ↓reduceDIte]
        have hi_eq : (⟨i'.val - 1 - a₁.points, by have _h := i'.isLt; simp [Tree.points] at _h; omega⟩ : Fin b₁.points) = i :=
          Fin.ext (by dsimp [i']; omega)
        have hj_eq : (⟨j'.val - 1 - a₁.points, by have _h := j'.isLt; simp [Tree.points] at _h; omega⟩ : Fin b₁.points) = j :=
          Fin.ext (by dsimp [j']; omega)
        rw [hi_eq, hj_eq]
        split_ifs <;> omega
      have hconv2 : treeBlockMin (Tree.link a₂ b₂) (i'.cast h) = treeBlockMin (Tree.link a₂ b₂) (j'.cast h) ↔
          treeBlockMin b₂ (i.cast hb_eq) = treeBlockMin b₂ (j.cast hb_eq) := by
        have hi0 : (i'.cast h).val ≠ 0 := by dsimp [i']; omega
        have hi1 : ¬ ((i'.cast h).val - 1 < a₂.points) := by dsimp [i']; omega
        have hj0 : (j'.cast h).val ≠ 0 := by dsimp [j']; omega
        have hj1 : ¬ ((j'.cast h).val - 1 < a₂.points) := by dsimp [j']; omega
        simp only [treeBlockMin, hi0, hi1, hj0, hj1, ↓reduceDIte]
        have hi_eq : (⟨(i'.cast h).val - 1 - a₂.points, by
            have h1 := i'.isLt; simp [Tree.points] at h1; dsimp [i']; omega⟩ : Fin b₂.points) =
            i.cast hb_eq := Fin.ext (by dsimp [i']; omega)
        have hj_eq : (⟨(j'.cast h).val - 1 - a₂.points, by
            have h1 := j'.isLt; simp [Tree.points] at h1; dsimp [j']; omega⟩ : Fin b₂.points) =
            j.cast hb_eq := Fin.ext (by dsimp [j']; omega)
        rw [hi_eq, hj_eq]
        split_ifs <;> omega
      exact hconv1.symm.trans (hsub.trans hconv2)
    rw [ha, hb]

def treeZeroCount (t : Tree) : ℕ :=
  (Finset.univ.filter (fun i : Fin t.points => treeBlockMin t i = 0)).card

lemma treeZeroCount_leaf : treeZeroCount .leaf = 0 := rfl

lemma treeZeroCount_link (a b : Tree) :
    treeZeroCount (Tree.link a b) = 1 + treeZeroCount b := by
  let emb : Fin b.points ↪ Fin (Tree.link a b).points :=
    ⟨fun i => ⟨1 + a.points + i.val, by simp [Tree.points]⟩,
     fun i j hij => Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)⟩
  have hemb : ∀ i, (emb i).val = 1 + a.points + i.val := fun _ => rfl
  have hset : Finset.univ.filter (fun i : Fin (Tree.link a b).points => treeBlockMin (Tree.link a b) i = 0) =
      insert ⟨0, by simp [Tree.points]⟩
        ((Finset.univ.filter (fun i : Fin b.points => treeBlockMin b i = 0)).map emb) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro hx
      by_cases hx0 : x.val = 0
      · left; exact Fin.ext hx0
      · right
        have hge : 1 + a.points ≤ x.val := by
          by_contra hlt
          have := (treeBlockMin_in_gap (a := a) (b := b) (i := x) (by omega) (by omega)).1
          omega
        refine ⟨⟨x.val - 1 - a.points, by have _h := x.isLt; simp [Tree.points] at _h; omega⟩, ?_, Fin.ext (by rw [hemb]; dsimp; omega)⟩
        exact (treeBlockMin_eq_zero_of_pos_link hge).1 hx
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact treeBlockMin_zero
      · rw [treeBlockMin_eq_zero_of_pos_link (by rw [hemb]; omega)]
        have hidx : (⟨(emb i).val - 1 - a.points, by rw [hemb]; omega⟩ : Fin b.points) = i :=
          Fin.ext (by change (emb i).val - 1 - a.points = i.val; rw [hemb]; omega)
        rw [hidx]
        exact hi
  have hnotmem : (⟨0, by simp [Tree.points]⟩ : Fin (Tree.link a b).points) ∉
      (Finset.univ.filter (fun i : Fin b.points => treeBlockMin b i = 0)).map emb := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro i _ h
    have := congrArg Fin.val h
    rw [hemb] at this
    dsimp at this
    omega
  simp only [treeZeroCount]
  rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  omega

lemma treeToNC_nonZeroParts_profile : ∀ (t : Tree) (acc : ℕ),
    ((treeToNC t).1.parts.filter (fun B => ∀ h0 : 0 < t.points, (⟨0, h0⟩ : Fin t.points) ∉ B)).val.map Finset.card +
      (if treeZeroCount t + acc = 0 then 0 else {treeZeroCount t + acc}) = t.profile acc
  | .leaf, acc => by
    have hparts : (treeToNC .leaf).1.parts = ∅ := by
      ext B
      simp only [Finset.notMem_empty, iff_false]
      intro hB
      obtain ⟨x, _⟩ := (treeToNC .leaf).1.nonempty_of_mem_parts hB
      exact Fin.elim0 x
    simp [hparts, treeZeroCount_leaf, Tree.profile]
  | .link a b, acc => by
    let π := (treeToNC (Tree.link a b)).1
    let πa := (treeToNC a).1
    let πb := (treeToNC b).1
    let embA : Fin a.points ↪ Fin (Tree.link a b).points :=
      ⟨fun i => ⟨1 + i.val, by simp [Tree.points]; omega⟩,
       fun i j hij => Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)⟩
    let embB : Fin b.points ↪ Fin (Tree.link a b).points :=
      ⟨fun i => ⟨1 + a.points + i.val, by simp [Tree.points]⟩,
       fun i j hij => Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)⟩
    have hembA : ∀ i, (embA i).val = 1 + i.val := fun _ => rfl
    have hembB : ∀ i, (embB i).val = 1 + a.points + i.val := fun _ => rfl
    have hminA : ∀ u, treeBlockMin (Tree.link a b) (embA u) = 1 + treeBlockMin a u := fun u => by
      have h0 : (embA u).val ≠ 0 := by rw [hembA]; omega
      have h1 : (embA u).val - 1 < a.points := by rw [hembA]; omega
      simp only [treeBlockMin, h0, ↓reduceDIte, h1]
      congr 2; exact Fin.ext (by change (embA u).val - 1 = u.val; rw [hembA]; omega)
    have hminB : ∀ u, treeBlockMin b u ≠ 0 →
        treeBlockMin (Tree.link a b) (embB u) = 1 + a.points + treeBlockMin b u := fun u hu => by
      have h0 : (embB u).val ≠ 0 := by rw [hembB]; omega
      have h1 : ¬ ((embB u).val - 1 < a.points) := by rw [hembB]; omega
      simp only [treeBlockMin, h0, h1, ↓reduceDIte]
      have hidx : (⟨(embB u).val - 1 - a.points, by rw [hembB]; omega⟩ : Fin b.points) = u :=
        Fin.ext (by change (embB u).val - 1 - a.points = u.val; rw [hembB]; omega)
      rw [hidx, if_neg hu]
    let mapA : Finset (Fin a.points) → Finset (Fin (Tree.link a b).points) := fun S => S.map embA
    let mapB : Finset (Fin b.points) → Finset (Fin (Tree.link a b).points) := fun S => S.map embB
    let nzB := πb.parts.filter (fun B => ∀ h0 : 0 < b.points, (⟨0, h0⟩ : Fin b.points) ∉ B)
    have hdisj : Disjoint (πa.parts.image mapA) (nzB.image mapB) := by
      rw [Finset.disjoint_left]
      intro S hSa hSb
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hSa
      obtain ⟨B, hB, hAB⟩ := Finset.mem_image.1 hSb
      obtain ⟨i, hi⟩ := πa.nonempty_of_mem_parts hA
      have h1 : embA i ∈ mapA A := Finset.mem_map.2 ⟨i, hi, rfl⟩
      rw [← hAB] at h1
      obtain ⟨j, _, hj⟩ := Finset.mem_map.1 h1
      have := congrArg Fin.val hj
      rw [hembA, hembB] at this
      omega
    have hparts_eq : π.parts.filter (fun B => ∀ h0 : 0 < (Tree.link a b).points, (⟨0, h0⟩ : Fin (Tree.link a b).points) ∉ B) =
        (πa.parts.image mapA) ∪ (nzB.image mapB) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hS, h0S⟩
        obtain ⟨x, hxS⟩ := π.nonempty_of_mem_parts hS
        have hx0 : x.val ≠ 0 := by
          intro hxz
          have : (⟨0, by simp [Tree.points]⟩ : Fin (Tree.link a b).points) = x := Fin.ext hxz.symm
          exact h0S (by simp [Tree.points]) (this ▸ hxS)
        by_cases hx1 : x.val - 1 < a.points
        · left
          let x' : Fin a.points := ⟨x.val - 1, hx1⟩
          refine ⟨πa.part x', part_mem_univ πa x', ?_⟩
          ext y
          rw [← (π.part_eq_iff_mem hS).2 hxS, ← part_eq_part_iff]
          simp only [mapA, Finset.mem_map]
          constructor
          · rintro ⟨u, hu, rfl⟩
            change (treeToNC (Tree.link a b)).1.part (embA u) = (treeToNC (Tree.link a b)).1.part x
            rw [treeToNC_part_eq]
            have hfu := hminA u
            have hfx : treeBlockMin (Tree.link a b) x = 1 + treeBlockMin a x' := by
              simp [treeBlockMin, hx0, hx1, x']
            rw [hfu, hfx]
            congr 1
            exact (treeToNC_part_eq a u x').1 ((part_eq_part_iff πa u x').2 hu)
          · intro hyx
            have hyx' := (treeToNC_part_eq (Tree.link a b) y x).1 hyx
            have hxb := treeBlockMin_in_gap (a := a) (b := b) (i := x) (by omega) hx1
            have hy0 : y.val ≠ 0 := by
              intro h; have hyz : treeBlockMin (Tree.link a b) y = 0 := by simp [treeBlockMin, h]
              omega
            have hy1 : y.val - 1 < a.points := by
              by_contra hge
              have := treeBlockMin_in_rest (a := a) (b := b) (i := y) (by omega)
              omega
            refine ⟨⟨y.val - 1, hy1⟩, ?_, Fin.ext (by change (embA ⟨y.val - 1, hy1⟩).val = y.val; rw [hembA]; dsimp; omega)⟩
            rw [← part_eq_part_iff]
            exact (treeToNC_part_eq a _ x').2 (by
              have hfy : treeBlockMin (Tree.link a b) y = 1 + treeBlockMin a ⟨y.val - 1, hy1⟩ := by
                simp [treeBlockMin, hy0, hy1]
              have hfx : treeBlockMin (Tree.link a b) x = 1 + treeBlockMin a x' := by
                simp [treeBlockMin, hx0, hx1, x']
              omega)
        · right
          have hge : 1 + a.points ≤ x.val := by omega
          let x' : Fin b.points := ⟨x.val - 1 - a.points, by have _h := x.isLt; simp [Tree.points] at _h; omega⟩
          have hx'_ne : treeBlockMin b x' ≠ 0 := by
            intro h0
            have hfx0 : treeBlockMin (Tree.link a b) x = 0 := (treeBlockMin_eq_zero_of_pos_link hge).2 h0
            have h0eq : π.part ⟨0, by simp [Tree.points]⟩ = π.part x :=
              (treeToNC_part_eq (Tree.link a b) _ _).2 (treeBlockMin_zero.trans hfx0.symm)
            have h0in : (⟨0, by simp [Tree.points]⟩ : Fin (Tree.link a b).points) ∈ S := by
              rw [← (π.part_eq_iff_mem hS).2 hxS, ← part_eq_part_iff]
              exact h0eq
            exact h0S (by simp [Tree.points]) h0in
          refine ⟨πb.part x', ?_, ?_⟩
          · simp only [nzB, Finset.mem_filter]
            refine ⟨part_mem_univ πb x', fun hb0 hmem => ?_⟩
            have h0eq := (treeToNC_part_eq b ⟨0, hb0⟩ x').1 ((part_eq_part_iff πb _ _).2 hmem)
            have hb0z : treeBlockMin b ⟨0, hb0⟩ = 0 := by
              cases b with
              | leaf => simp [Tree.points] at hb0
              | link _ _ => exact treeBlockMin_zero
            exact hx'_ne (h0eq.symm.trans hb0z)
          · ext y
            rw [← (π.part_eq_iff_mem hS).2 hxS, ← part_eq_part_iff]
            simp only [mapB, Finset.mem_map]
            constructor
            · rintro ⟨u, hu, rfl⟩
              change (treeToNC (Tree.link a b)).1.part (embB u) = (treeToNC (Tree.link a b)).1.part x
              rw [treeToNC_part_eq]
              have hu_eq := (treeToNC_part_eq b u x').1 ((part_eq_part_iff πb u x').2 hu)
              have hu_ne : treeBlockMin b u ≠ 0 := hu_eq ▸ hx'_ne
              have hfu := hminB u hu_ne
              have hfx : treeBlockMin (Tree.link a b) x = 1 + a.points + treeBlockMin b x' := by
                simp only [treeBlockMin, hx0, hx1, ↓reduceDIte]
                exact if_neg hx'_ne
              rw [hfu, hfx, hu_eq]
            · intro hyx
              have hyx' := (treeToNC_part_eq (Tree.link a b) y x).1 hyx
              have hfx : treeBlockMin (Tree.link a b) x = 1 + a.points + treeBlockMin b x' := by
                simp only [treeBlockMin, hx0, hx1, ↓reduceDIte]
                exact if_neg hx'_ne
              have hy0 : y.val ≠ 0 := by
                intro h; have hyz : treeBlockMin (Tree.link a b) y = 0 := by simp [treeBlockMin, h]
                omega
              have hy1 : ¬ (y.val - 1 < a.points) := by
                intro hlt
                have := (treeBlockMin_in_gap (a := a) (b := b) (i := y) (by omega) hlt).2
                omega
              let y' : Fin b.points := ⟨y.val - 1 - a.points, by have _h := y.isLt; simp [Tree.points] at _h; omega⟩
              have hy'_ne : treeBlockMin b y' ≠ 0 := by
                intro h0
                have hfy0 : treeBlockMin (Tree.link a b) y = 0 :=
                  (treeBlockMin_eq_zero_of_pos_link (by omega)).2 h0
                omega
              have hfy : treeBlockMin (Tree.link a b) y = 1 + a.points + treeBlockMin b y' := by
                simp only [treeBlockMin, hy0, hy1, ↓reduceDIte]
                exact if_neg hy'_ne
              refine ⟨y', ?_, Fin.ext (by change (embB y').val = y.val; rw [hembB]; dsimp [y']; omega)⟩
              rw [← part_eq_part_iff]
              exact (treeToNC_part_eq b y' x').2 (by omega)
      · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
        · obtain ⟨u, hu⟩ := πa.nonempty_of_mem_parts hA
          have hpart : π.part (embA u) = mapA A := by
            ext y
            simp only [mapA, Finset.mem_map]
            rw [← part_eq_part_iff]
            constructor
            · intro hy
              have hy' := (treeToNC_part_eq (Tree.link a b) y (embA u)).1 hy
              have hfu := hminA u
              have hub := treeBlockMin_in_gap (a := a) (b := b) (i := embA u) (by rw [hembA]; omega) (by rw [hembA]; omega)
              have hy0 : y.val ≠ 0 := by intro h; rw [hfu] at hy'; simp [treeBlockMin, h] at hy'; omega
              have hy1 : y.val - 1 < a.points := by
                by_contra hge
                have := treeBlockMin_in_rest (a := a) (b := b) (i := y) (by omega)
                omega
              refine ⟨⟨y.val - 1, hy1⟩, ?_, Fin.ext (by change (embA ⟨y.val - 1, hy1⟩).val = y.val; rw [hembA]; dsimp; omega)⟩
              rw [← (πa.part_eq_iff_mem hA).2 hu, ← part_eq_part_iff]
              exact (treeToNC_part_eq a _ u).2 (by
                have hfy : treeBlockMin (Tree.link a b) y = 1 + treeBlockMin a ⟨y.val - 1, hy1⟩ := by
                  simp [treeBlockMin, hy0, hy1]
                omega)
            · rintro ⟨v, hv, rfl⟩
              rw [treeToNC_part_eq, hminA v, hminA u]
              congr 1
              rw [← treeToNC_part_eq, (πa.part_eq_iff_mem hA).2 hv, (πa.part_eq_iff_mem hA).2 hu]
          refine ⟨hpart ▸ part_mem_univ π (embA u), fun _ hmem => ?_⟩
          obtain ⟨v, _, hv⟩ := Finset.mem_map.1 hmem
          have := congrArg Fin.val hv; rw [hembA] at this; dsimp at this; omega
        · simp only [nzB, Finset.mem_filter] at hB
          obtain ⟨hBparts, hB0⟩ := hB
          obtain ⟨u, hu⟩ := πb.nonempty_of_mem_parts hBparts
          have hu_ne : treeBlockMin b u ≠ 0 := by
            intro h0
            have hb0 : 0 < b.points := Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
            have hb0z := treeBlockMin_zero_of_pos b hb0
            have hmem : (⟨0, hb0⟩ : Fin b.points) ∈ B := by
              rw [← (πb.part_eq_iff_mem hBparts).2 hu, ← part_eq_part_iff]
              exact (treeToNC_part_eq b _ u).2 (hb0z.trans h0.symm)
            exact hB0 hb0 hmem
          have hpart : π.part (embB u) = mapB B := by
            ext y
            simp only [mapB, Finset.mem_map]
            rw [← part_eq_part_iff]
            constructor
            · intro hy
              have hy' := (treeToNC_part_eq (Tree.link a b) y (embB u)).1 hy
              have hfu := hminB u hu_ne
              have hy0 : y.val ≠ 0 := by intro h; rw [hfu] at hy'; simp [treeBlockMin, h] at hy'; omega
              have hy1 : ¬ (y.val - 1 < a.points) := by
                intro hlt
                have := (treeBlockMin_in_gap (a := a) (b := b) (i := y) (by omega) hlt).2
                omega
              let y' : Fin b.points := ⟨y.val - 1 - a.points, by have _h := y.isLt; simp [Tree.points] at _h; omega⟩
              have hy'_ne : treeBlockMin b y' ≠ 0 := by
                intro h0
                have := (treeBlockMin_eq_zero_of_pos_link (a := a) (b := b) (i := y) (by omega)).2 h0
                omega
              have hfy : treeBlockMin (Tree.link a b) y = 1 + a.points + treeBlockMin b y' := by
                simp only [treeBlockMin, hy0, hy1, ↓reduceDIte]
                exact if_neg hy'_ne
              refine ⟨y', ?_, Fin.ext (by change (embB y').val = y.val; rw [hembB]; dsimp [y']; omega)⟩
              rw [← (πb.part_eq_iff_mem hBparts).2 hu, ← part_eq_part_iff]
              exact (treeToNC_part_eq b y' u).2 (by omega)
            · rintro ⟨v, hv, rfl⟩
              rw [treeToNC_part_eq]
              have hv_eq : treeBlockMin b v = treeBlockMin b u :=
                (treeToNC_part_eq b v u).1 (by rw [(πb.part_eq_iff_mem hBparts).2 hv, (πb.part_eq_iff_mem hBparts).2 hu])
              have hv_ne : treeBlockMin b v ≠ 0 := hv_eq ▸ hu_ne
              rw [hminB v hv_ne, hminB u hu_ne, hv_eq]
          refine ⟨hpart ▸ part_mem_univ π (embB u), fun _ hmem => ?_⟩
          obtain ⟨v, _, hv⟩ := Finset.mem_map.1 hmem
          have := congrArg Fin.val hv; rw [hembB] at this; dsimp at this; omega
    have hinjA : Function.Injective mapA := fun S₁ S₂ h => Finset.map_injective embA h
    have hinjB : Function.Injective mapB := fun S₁ S₂ h => Finset.map_injective embB h
    have hcardA : (πa.parts.image mapA).val.map Finset.card = πa.parts.val.map Finset.card := by
      rw [Finset.image_val_of_injOn hinjA.injOn, Multiset.map_map]
      refine Multiset.map_congr rfl (fun S _ => Finset.card_map embA)
    have hcardB : (nzB.image mapB).val.map Finset.card = nzB.val.map Finset.card := by
      rw [Finset.image_val_of_injOn hinjB.injOn, Multiset.map_map]
      refine Multiset.map_congr rfl (fun S _ => Finset.card_map embB)
    have ha_all : πa.parts.val.map Finset.card = a.profile 0 := by
      have iha := treeToNC_nonZeroParts_profile a 0
      dsimp only [πa]
      cases a with
      | leaf =>
        have hparts : (treeToNC .leaf).1.parts = ∅ := by
          ext B; simp only [Finset.notMem_empty, iff_false]
          intro hB; obtain ⟨x, _⟩ := (treeToNC .leaf).1.nonempty_of_mem_parts hB; exact Fin.elim0 x
        simp [hparts, Tree.profile]
      | link a1 a2 =>
        have h0 : 0 < (Tree.link a1 a2).points := by simp [Tree.points]
        let πa' := (treeToNC (Tree.link a1 a2)).1
        let B0 := πa'.part ⟨0, h0⟩
        have hB0_card : B0.card = treeZeroCount (Tree.link a1 a2) := by
          dsimp [treeZeroCount]
          congr 1; ext i
          simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← part_eq_part_iff, treeToNC_part_eq, treeBlockMin_zero]
        have hB0_mem : B0 ∈ πa'.parts := part_mem_univ πa' ⟨0, h0⟩
        have hsplit : πa'.parts = insert B0 (πa'.parts.filter (fun B => ∀ h0' : 0 < (Tree.link a1 a2).points, (⟨0, h0'⟩ : Fin (Tree.link a1 a2).points) ∉ B)) := by
          ext B
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro hB
            by_cases hm : (⟨0, h0⟩ : Fin (Tree.link a1 a2).points) ∈ B
            · left; exact ((πa'.part_eq_iff_mem hB).2 hm).symm
            · right; exact ⟨hB, fun _ => hm⟩
          · rintro (rfl | ⟨hB, _⟩)
            · exact hB0_mem
            · exact hB
        have hnotmem : B0 ∉ πa'.parts.filter (fun B => ∀ h0' : 0 < (Tree.link a1 a2).points, (⟨0, h0'⟩ : Fin (Tree.link a1 a2).points) ∉ B) := fun h =>
          (Finset.mem_filter.1 h).2 h0 (mem_part_self _ _)
        have hpos : treeZeroCount (Tree.link a1 a2) ≠ 0 := by rw [treeZeroCount_link]; omega
        change πa'.parts.val.map Finset.card = _
        rw [hsplit, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, hB0_card]
        have iha' : (πa'.parts.filter (fun B => ∀ h0' : 0 < (Tree.link a1 a2).points, (⟨0, h0'⟩ : Fin (Tree.link a1 a2).points) ∉ B)).val.map Finset.card +
            {treeZeroCount (Tree.link a1 a2)} = (Tree.link a1 a2).profile 0 := by
          simpa [πa', hpos] using iha
        rw [← iha']
        simp [add_comm]
    have ihb := treeToNC_nonZeroParts_profile b (acc + 1)
    have hunion : ((πa.parts.image mapA) ∪ (nzB.image mapB)).val =
        (πa.parts.image mapA).val + (nzB.image mapB).val := by
      rw [← Finset.disjUnion_eq_union _ _ hdisj]; rfl
    change (π.parts.filter _).val.map Finset.card + _ = _
    rw [hparts_eq, hunion, Multiset.map_add, hcardA, hcardB,
      ha_all, treeZeroCount_link, show 1 + treeZeroCount b + acc = treeZeroCount b + (acc + 1) by omega,
      Tree.profile, ← ihb]
    ac_rfl

lemma treeToNC_profile (t : Tree) : blockProfile (treeToNC t).1 = t.profile 0 := by
  cases t with
  | leaf =>
    have hparts : (treeToNC .leaf).1.parts = ∅ := by
      ext B; simp only [Finset.notMem_empty, iff_false]
      intro hB; obtain ⟨x, _⟩ := (treeToNC .leaf).1.nonempty_of_mem_parts hB; exact Fin.elim0 x
    simp [blockProfile, hparts, Tree.profile]
  | link a b =>
    have h0 : 0 < (Tree.link a b).points := by simp [Tree.points]
    let π := (treeToNC (Tree.link a b)).1
    let B0 := π.part ⟨0, h0⟩
    have hB0_card : B0.card = treeZeroCount (Tree.link a b) := by
      dsimp [treeZeroCount]
      congr 1; ext i
      simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← part_eq_part_iff, treeToNC_part_eq, treeBlockMin_zero]
    have hsplit : π.parts = insert B0 (π.parts.filter (fun B => ∀ h0' : 0 < (Tree.link a b).points, (⟨0, h0'⟩ : Fin (Tree.link a b).points) ∉ B)) := by
      ext B
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hB
        by_cases hm : (⟨0, h0⟩ : Fin (Tree.link a b).points) ∈ B
        · left; exact ((π.part_eq_iff_mem hB).2 hm).symm
        · right; exact ⟨hB, fun _ => hm⟩
      · rintro (rfl | ⟨hB, _⟩)
        · exact part_mem_univ π ⟨0, h0⟩
        · exact hB
    have hnotmem : B0 ∉ π.parts.filter (fun B => ∀ h0' : 0 < (Tree.link a b).points, (⟨0, h0'⟩ : Fin (Tree.link a b).points) ∉ B) := fun h =>
      (Finset.mem_filter.1 h).2 h0 (mem_part_self _ _)
    have hpos : treeZeroCount (Tree.link a b) ≠ 0 := by rw [treeZeroCount_link]; omega
    have h := treeToNC_nonZeroParts_profile (Tree.link a b) 0
    simp only [blockProfile, π] at *
    rw [hsplit, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, hB0_card, ← h]
    simp [hpos, add_comm]

/- Section 4b: Interval restriction and ncToTree -/

noncomputable def restrictPart {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (lo len : ℕ) (h : lo + len ≤ n) : Finpartition (Finset.univ : Finset (Fin len)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (fun i : Fin len => π.part ⟨lo + i.val, by omega⟩))

lemma restrictPart_part_eq {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (lo len : ℕ) (h : lo + len ≤ n) (i j : Fin len) :
    (restrictPart π lo len h).part i = (restrictPart π lo len h).part j ↔
      π.part ⟨lo + i.val, by omega⟩ = π.part ⟨lo + j.val, by omega⟩ := by
  classical
  exact ofSetoid_ker_part_eq (fun k : Fin len => π.part ⟨lo + k.val, by omega⟩) i j

lemma restrictPart_isNoncrossing {n : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))}
    (hnc : IsNoncrossing π) (lo len : ℕ) (h : lo + len ≤ n) :
    IsNoncrossing (restrictPart π lo len h) := by
  rw [isNoncrossing_iff_part] at hnc ⊢
  intro a b c d hab hbc hcd hac hbd
  rw [restrictPart_part_eq] at hac hbd ⊢
  exact hnc ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩
    ⟨lo + c.val, by omega⟩ ⟨lo + d.val, by omega⟩
    (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) hac hbd

lemma restrictPart_mono {n : ℕ} {σ π : Finpartition (Finset.univ : Finset (Fin n))}
    (hle : σ ≤ π) (lo len : ℕ) (h : lo + len ≤ n) :
    restrictPart σ lo len h ≤ restrictPart π lo len h := by
  rw [le_iff_part] at hle ⊢
  intro i j hij
  rw [restrictPart_part_eq] at hij ⊢
  exact hle _ _ hij

noncomputable def nextInZeroBlock {n : ℕ} (hn : 0 < n)
    (π : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  let S := (π.part ⟨0, hn⟩).filter (fun x : Fin n => 0 < x.val)
  if hS : S.Nonempty then (S.min' hS).val else n

lemma nextInZeroBlock_bounds {n : ℕ} (hn : 0 < n)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    1 ≤ nextInZeroBlock hn π ∧ nextInZeroBlock hn π ≤ n := by
  simp only [nextInZeroBlock]
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    simp only [Finset.mem_filter] at hm
    exact ⟨hm.2, le_of_lt (Finset.min' _ hS).isLt⟩
  · omega

lemma nextInZeroBlock_mem {n : ℕ} (hn : 0 < n)
    (π : Finpartition (Finset.univ : Finset (Fin n)))
    (hlt : nextInZeroBlock hn π < n) :
    π.part ⟨nextInZeroBlock hn π, hlt⟩ = π.part ⟨0, hn⟩ := by
  simp only [nextInZeroBlock] at hlt ⊢
  split_ifs at hlt with hS
  · have hm := Finset.min'_mem _ hS
    simp only [Finset.mem_filter] at hm
    have hfin : (⟨(Finset.min' _ hS).val, hlt⟩ : Fin n) = Finset.min' _ hS := Fin.ext rfl
    rw [part_eq_part_iff]
    convert hm.1 using 1
    exact Fin.ext (by simp [hS])
  · omega

lemma nextInZeroBlock_min {n : ℕ} (hn : 0 < n)
    (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) (hx0 : 0 < x.val) (hxb : x.val < nextInZeroBlock hn π) :
    π.part x ≠ π.part ⟨0, hn⟩ := by
  intro heq
  have hxS : x ∈ (π.part ⟨0, hn⟩).filter (fun y : Fin n => 0 < y.val) := by
    rw [Finset.mem_filter]
    exact ⟨(part_eq_part_iff π x ⟨0, hn⟩).1 heq, hx0⟩
  have hS : ((π.part ⟨0, hn⟩).filter (fun y : Fin n => 0 < y.val)).Nonempty := ⟨x, hxS⟩
  simp only [nextInZeroBlock, hS, ↓reduceDIte] at hxb
  have hle : Finset.min' _ hS ≤ x := Finset.min'_le _ x hxS
  exact absurd hle (not_le_of_gt (show x < Finset.min' _ hS from hxb))

lemma nextInZeroBlock_anti {n : ℕ} (hn : 0 < n)
    {σ π : Finpartition (Finset.univ : Finset (Fin n))} (hle : σ ≤ π) :
    nextInZeroBlock hn π ≤ nextInZeroBlock hn σ := by
  have hsub : (σ.part ⟨0, hn⟩).filter (fun x : Fin n => 0 < x.val) ⊆
      (π.part ⟨0, hn⟩).filter (fun x : Fin n => 0 < x.val) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨?_, hx.2⟩
    rw [← part_eq_part_iff] at hx ⊢
    exact (le_iff_part σ π).1 hle x ⟨0, hn⟩ hx.1
  simp only [nextInZeroBlock]
  by_cases hπ : ((π.part ⟨0, hn⟩).filter (fun x : Fin n => 0 < x.val)).Nonempty
  · by_cases hσ : ((σ.part ⟨0, hn⟩).filter (fun x : Fin n => 0 < x.val)).Nonempty
    · simp only [hπ, hσ, ↓reduceDIte]
      exact Finset.min'_le _ _ (hsub (Finset.min'_mem _ hσ))
    · simp only [hπ, hσ, ↓reduceDIte]
      exact le_of_lt (Finset.min' _ hπ).isLt
  · by_cases hσ : ((σ.part ⟨0, hn⟩).filter (fun x : Fin n => 0 < x.val)).Nonempty
    · obtain ⟨x, hx⟩ := hσ
      exact absurd ⟨x, hsub hx⟩ hπ
    · simp only [hπ, hσ, ↓reduceDIte]
      exact le_rfl

lemma noncrossing_interval_sep {n : ℕ} (hn : 0 < n)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hnc : IsNoncrossing π)
    (x y : Fin n) (hx0 : 0 < x.val) (hxb : x.val < nextInZeroBlock hn π)
    (hby : nextInZeroBlock hn π ≤ y.val) :
    π.part x ≠ π.part y := by
  intro hxy
  have hlt : nextInZeroBlock hn π < n := lt_of_le_of_lt hby y.isLt
  have hbn := nextInZeroBlock_mem hn π hlt
  by_cases hyeq : nextInZeroBlock hn π = y.val
  · have hy : y = ⟨nextInZeroBlock hn π, hlt⟩ := Fin.ext hyeq.symm
    rw [hy, hbn] at hxy
    exact nextInZeroBlock_min hn π x hx0 hxb hxy
  · have hcross := (isNoncrossing_iff_part π).1 hnc ⟨0, hn⟩ x ⟨nextInZeroBlock hn π, hlt⟩ y
      (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) hbn.symm hxy
    exact nextInZeroBlock_min hn π x hx0 hxb hcross.symm

noncomputable def ncToTree : (n : ℕ) → NC n → Tree
  | 0, _ => .leaf
  | n + 1, π =>
    let b := nextInZeroBlock (Nat.succ_pos n) π.1
    have hb := nextInZeroBlock_bounds (Nat.succ_pos n) π.1
    let a := ncToTree (b - 1) ⟨restrictPart π.1 1 (b - 1) (by omega),
      restrictPart_isNoncrossing π.2 1 (b - 1) (by omega)⟩
    let r := ncToTree (n + 1 - b) ⟨restrictPart π.1 b (n + 1 - b) (by omega),
      restrictPart_isNoncrossing π.2 b (n + 1 - b) (by omega)⟩
    .link a r
termination_by n => n
decreasing_by all_goals omega

lemma ncToTree_points : ∀ (n : ℕ) (π : NC n), (ncToTree n π).points = n
  | 0, _ => by simp [ncToTree, Tree.points]
  | n + 1, π => by
    rw [ncToTree, Tree.points]
    have hb := nextInZeroBlock_bounds (Nat.succ_pos n) π.1
    rw [ncToTree_points (nextInZeroBlock (Nat.succ_pos n) π.1 - 1),
      ncToTree_points (n + 1 - nextInZeroBlock (Nat.succ_pos n) π.1)]
    omega
termination_by n => n
decreasing_by all_goals omega

lemma treeToNC_ncToTree : ∀ (n : ℕ) (π : NC n) (i j : Fin n),
    treeBlockMin (ncToTree n π) (i.cast (ncToTree_points n π).symm) =
      treeBlockMin (ncToTree n π) (j.cast (ncToTree_points n π).symm) ↔
      π.1.part i = π.1.part j
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, π, i, j => by
    let b := nextInZeroBlock (Nat.succ_pos n) π.1
    have hb := nextInZeroBlock_bounds (Nat.succ_pos n) π.1
    let πa : NC (b - 1) := ⟨restrictPart π.1 1 (b - 1) (by omega),
      restrictPart_isNoncrossing π.2 1 (b - 1) (by omega)⟩
    let πr : NC (n + 1 - b) := ⟨restrictPart π.1 b (n + 1 - b) (by omega),
      restrictPart_isNoncrossing π.2 b (n + 1 - b) (by omega)⟩
    let ta := ncToTree (b - 1) πa
    let tr := ncToTree (n + 1 - b) πr
    have hta : ta.points = b - 1 := ncToTree_points (b - 1) πa
    have htr : tr.points = n + 1 - b := ncToTree_points (n + 1 - b) πr
    have hlink : ncToTree (n + 1) π = Tree.link ta tr := by rw [ncToTree]
    -- Show equivalence for `Tree.link ta tr` by casing on whether i, j are 0, in [1, b), or in [b, n+1)
    have hkey : ∀ (x y : Fin (n + 1)),
        treeBlockMin (Tree.link ta tr) ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩ =
          treeBlockMin (Tree.link ta tr) ⟨y.val, by simp [Tree.points, hta, htr]; omega⟩ ↔
          π.1.part x = π.1.part y := by
      have hzero : ∀ x : Fin (n + 1),
          treeBlockMin (Tree.link ta tr) ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩ = 0 ↔
            π.1.part x = π.1.part ⟨0, Nat.succ_pos n⟩ := by
        intro x
        by_cases hx0 : x.val = 0
        · have hx : x = ⟨0, Nat.succ_pos n⟩ := Fin.ext hx0
          simp [treeBlockMin, hx0, hx]
        · by_cases hxb : x.val < b
          · have h1 : x.val - 1 < ta.points := by omega
            have hpos := (treeBlockMin_in_gap (a := ta) (b := tr)
              (i := ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩) (by dsimp; omega) h1).1
            exact ⟨fun h => by omega, fun h => absurd h (nextInZeroBlock_min (Nat.succ_pos n) π.1 x (by omega) hxb)⟩
          · have hge : 1 + ta.points ≤ x.val := by omega
            rw [treeBlockMin_eq_zero_of_pos_link hge]
            have hblt : b < n + 1 := by omega
            have htr_pos : 0 < tr.points := by omega
            have hb0z := treeBlockMin_zero_of_pos tr htr_pos
            have ihr := treeToNC_ncToTree (n + 1 - b) πr ⟨x.val - b, by omega⟩ ⟨0, by omega⟩
            have hxlt : x.val - 1 - ta.points < tr.points := by have _h := x.isLt; omega
            have hc1 : (⟨x.val - 1 - ta.points, hxlt⟩ : Fin tr.points) =
                (⟨x.val - b, by omega⟩ : Fin (n + 1 - b)).cast htr.symm := Fin.ext (by dsimp; omega)
            have hc2 : (⟨0, htr_pos⟩ : Fin tr.points) =
                (⟨0, by omega⟩ : Fin (n + 1 - b)).cast htr.symm := Fin.ext rfl
            have hgoal : treeBlockMin tr ⟨x.val - 1 - ta.points, hxlt⟩ = 0 ↔
                treeBlockMin tr ⟨x.val - 1 - ta.points, hxlt⟩ = treeBlockMin tr ⟨0, htr_pos⟩ := by
              rw [hb0z]
            rw [hgoal, hc1, hc2]
            dsimp only [tr]
            rw [ihr]
            simp only [πr, restrictPart_part_eq]
            have hx_eq : (⟨b + (x.val - b), by omega⟩ : Fin (n + 1)) = x := Fin.ext (by dsimp; omega)
            have hb_eq : (⟨b + 0, by omega⟩ : Fin (n + 1)) = ⟨b, hblt⟩ := Fin.ext (by simp)
            rw [hx_eq, hb_eq, nextInZeroBlock_mem (Nat.succ_pos n) π.1 hblt]
      intro x y
      by_cases hx0 : x.val = 0
      · have hx : x = ⟨0, Nat.succ_pos n⟩ := Fin.ext hx0
        have hfx : treeBlockMin (Tree.link ta tr) ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩ = 0 := by
          simp [treeBlockMin, hx0]
        rw [hfx, eq_comm, hzero y, hx, eq_comm]
      · by_cases hy0 : y.val = 0
        · have hy : y = ⟨0, Nat.succ_pos n⟩ := Fin.ext hy0
          have hfy : treeBlockMin (Tree.link ta tr) ⟨y.val, by simp [Tree.points, hta, htr]; omega⟩ = 0 := by
            simp [treeBlockMin, hy0]
          rw [hfy, hzero x, hy]
        · by_cases hxb : x.val < b
          · by_cases hyb : y.val < b
            · have hfx : treeBlockMin (Tree.link ta tr) ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩ =
                  1 + treeBlockMin ta ⟨x.val - 1, by omega⟩ := by
                simp [treeBlockMin, hx0, show x.val - 1 < ta.points by omega]
              have hfy : treeBlockMin (Tree.link ta tr) ⟨y.val, by simp [Tree.points, hta, htr]; omega⟩ =
                  1 + treeBlockMin ta ⟨y.val - 1, by omega⟩ := by
                simp [treeBlockMin, hy0, show y.val - 1 < ta.points by omega]
              rw [hfx, hfy]
              have iha := treeToNC_ncToTree (b - 1) πa ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩
              simp only [πa, restrictPart_part_eq] at iha
              have hx_eq : (⟨1 + (x.val - 1), by omega⟩ : Fin (n + 1)) = x := Fin.ext (by dsimp; omega)
              have hy_eq : (⟨1 + (y.val - 1), by omega⟩ : Fin (n + 1)) = y := Fin.ext (by dsimp; omega)
              rw [hx_eq, hy_eq] at iha
              rw [← iha]
              dsimp only [ta]
              have hxlt : x.val - 1 < (ncToTree (b - 1) πa).points := by have h1 : (ncToTree (b - 1) πa).points = b - 1 := hta; omega
              have hylt : y.val - 1 < (ncToTree (b - 1) πa).points := by have h1 : (ncToTree (b - 1) πa).points = b - 1 := hta; omega
              have hc1 : (⟨x.val - 1, hxlt⟩ : Fin (ncToTree (b - 1) πa).points) =
                  (⟨x.val - 1, by omega⟩ : Fin (b - 1)).cast hta.symm := Fin.ext rfl
              have hc2 : (⟨y.val - 1, hylt⟩ : Fin (ncToTree (b - 1) πa).points) =
                  (⟨y.val - 1, by omega⟩ : Fin (b - 1)).cast hta.symm := Fin.ext rfl
              rw [hc1, hc2]
              exact Nat.add_left_cancel_iff
            · have hxb' := treeBlockMin_in_gap (a := ta) (b := tr)
                (i := ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩) (by dsimp; omega) (by dsimp; omega)
              have hyb' := treeBlockMin_in_rest (a := ta) (b := tr)
                (i := ⟨y.val, by simp [Tree.points, hta, htr]; omega⟩) (by dsimp; omega)
              exact ⟨fun h => by omega, fun h => absurd h (noncrossing_interval_sep (Nat.succ_pos n) π.2 x y (by omega) hxb (by omega))⟩
          · by_cases hyb : y.val < b
            · have hyb' := treeBlockMin_in_gap (a := ta) (b := tr)
                (i := ⟨y.val, by simp [Tree.points, hta, htr]; omega⟩) (by dsimp; omega) (by dsimp; omega)
              have hxb' := treeBlockMin_in_rest (a := ta) (b := tr)
                (i := ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩) (by dsimp; omega)
              exact ⟨fun h => by omega, fun h => absurd h.symm (noncrossing_interval_sep (Nat.succ_pos n) π.2 y x (by omega) hyb (by omega))⟩
            · have ihr := treeToNC_ncToTree (n + 1 - b) πr ⟨x.val - b, by omega⟩ ⟨y.val - b, by omega⟩
              simp only [πr, restrictPart_part_eq] at ihr
              have hx_eq : (⟨b + (x.val - b), by omega⟩ : Fin (n + 1)) = x := Fin.ext (by dsimp; omega)
              have hy_eq : (⟨b + (y.val - b), by omega⟩ : Fin (n + 1)) = y := Fin.ext (by dsimp; omega)
              rw [hx_eq, hy_eq] at ihr
              rw [← ihr]
              have hx1 : ¬ (x.val - 1 < ta.points) := by omega
              have hy1 : ¬ (y.val - 1 < ta.points) := by omega
              simp only [treeBlockMin, hx0, hy0, hx1, hy1, ↓reduceDIte]
              have hc1 : (⟨x.val - 1 - ta.points, by have _h := x.isLt; omega⟩ : Fin tr.points) =
                  (⟨x.val - b, by omega⟩ : Fin (n + 1 - b)).cast htr.symm := Fin.ext (by dsimp; omega)
              have hc2 : (⟨y.val - 1 - ta.points, by have _h := y.isLt; omega⟩ : Fin tr.points) =
                  (⟨y.val - b, by omega⟩ : Fin (n + 1 - b)).cast htr.symm := Fin.ext (by dsimp; omega)
              rw [hc1, hc2]
              dsimp only [tr]
              set vx := treeBlockMin (ncToTree (n + 1 - b) πr) ((⟨x.val - b, by omega⟩ : Fin (n + 1 - b)).cast htr.symm)
              set vy := treeBlockMin (ncToTree (n + 1 - b) πr) ((⟨y.val - b, by omega⟩ : Fin (n + 1 - b)).cast htr.symm)
              change (if vx = 0 then 0 else 1 + ta.points + vx) = (if vy = 0 then 0 else 1 + ta.points + vy) ↔ vx = vy
              split_ifs <;> omega
    have hcast : ∀ (t : Tree) (ht : t = Tree.link ta tr) (htp : t.points = n + 1) (x : Fin (n + 1)),
        treeBlockMin t (x.cast htp.symm) =
          treeBlockMin (Tree.link ta tr) ⟨x.val, by simp [Tree.points, hta, htr]; omega⟩ := by
      rintro _ rfl htp x; rfl
    rw [hcast (ncToTree (n + 1) π) hlink (ncToTree_points (n + 1) π) i,
        hcast (ncToTree (n + 1) π) hlink (ncToTree_points (n + 1) π) j]
    exact hkey i j
termination_by n => n
decreasing_by all_goals omega

/- Section 5: MTree m <-> NCChain m n bijection -/

def mtreeOff {m : ℕ} (kids : Fin (m + 1) → MTree m) (s : ℕ) : ℕ :=
  1 + ∑ u : Fin (m + 1) with u.val < s, (kids u).points

lemma mtreeOff_zero {m : ℕ} (kids : Fin (m + 1) → MTree m) : mtreeOff kids 0 = 1 := by
  simp [mtreeOff]

lemma mtreeOff_succ {m : ℕ} (kids : Fin (m + 1) → MTree m) (s : Fin (m + 1)) :
    mtreeOff kids (s.val + 1) = mtreeOff kids s.val + (kids s).points := by
  simp only [mtreeOff]
  have hset : Finset.univ.filter (fun u : Fin (m + 1) => u.val < s.val + 1) =
      insert s (Finset.univ.filter (fun u : Fin (m + 1) => u.val < s.val)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : s ∉ Finset.univ.filter (fun u : Fin (m + 1) => u.val < s.val) := by simp
  rw [hset, Finset.sum_insert hnotmem]
  omega

lemma mtreeOff_last {m : ℕ} (kids : Fin (m + 1) → MTree m) :
    mtreeOff kids (m + 1) = (MTree.node kids).points := by
  simp only [mtreeOff, MTree.points]
  rw [Finset.filter_true_of_mem (fun u _ => u.isLt)]

lemma mtreeOff_mono {m : ℕ} (kids : Fin (m + 1) → MTree m) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    mtreeOff kids s₁ ≤ mtreeOff kids s₂ := by
  simp only [mtreeOff]
  have hsub : Finset.univ.filter (fun u : Fin (m + 1) => u.val < s₁) ⊆
      Finset.univ.filter (fun u : Fin (m + 1) => u.val < s₂) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    omega
  have := Finset.sum_le_sum_of_subset (f := fun u : Fin (m + 1) => (kids u).points) hsub
  omega

def mtreeFindKid {m : ℕ} (kids : Fin (m + 1) → MTree m) (x : ℕ)
    (hx0 : 0 < x) (_hx : x < (MTree.node kids).points) : Fin (m + 1) :=
  let S := Finset.univ.filter (fun s : Fin (m + 1) => mtreeOff kids s.val ≤ x)
  have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; rw [mtreeOff_zero]; omega⟩
  S.max' ⟨_, h0⟩

lemma mtreeFindKid_spec {m : ℕ} (kids : Fin (m + 1) → MTree m) (x : ℕ)
    (hx0 : 0 < x) (hx : x < (MTree.node kids).points) :
    mtreeOff kids (mtreeFindKid kids x hx0 hx).val ≤ x ∧
      x < mtreeOff kids ((mtreeFindKid kids x hx0 hx).val + 1) := by
  let S := Finset.univ.filter (fun s : Fin (m + 1) => mtreeOff kids s.val ≤ x)
  have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; rw [mtreeOff_zero]; omega⟩
  let s := S.max' ⟨_, h0⟩
  have hsmem : s ∈ S := Finset.max'_mem S ⟨_, h0⟩
  have hle : mtreeOff kids s.val ≤ x := (Finset.mem_filter.1 hsmem).2
  refine ⟨hle, ?_⟩
  by_cases hlt : s.val + 1 < m + 1
  · by_contra hge
    push_neg at hge
    have hmem : (⟨s.val + 1, hlt⟩ : Fin (m + 1)) ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
    have hmax := Finset.le_max' S ⟨s.val + 1, hlt⟩ hmem
    have : s.val + 1 ≤ s.val := hmax
    omega
  · have hseq : s.val + 1 = m + 1 := by omega
    change x < mtreeOff kids (s.val + 1)
    rw [hseq, mtreeOff_last]
    exact hx

lemma mtreeFindKid_lt_kid {m : ℕ} (kids : Fin (m + 1) → MTree m) (x : ℕ)
    (hx0 : 0 < x) (hx : x < (MTree.node kids).points) :
    x - mtreeOff kids (mtreeFindKid kids x hx0 hx).val <
      (kids (mtreeFindKid kids x hx0 hx)).points := by
  have hs := mtreeFindKid_spec kids x hx0 hx
  rw [mtreeOff_succ] at hs
  omega

lemma mtreeFindKid_unique {m : ℕ} (kids : Fin (m + 1) → MTree m) (x : ℕ)
    (hx0 : 0 < x) (hx : x < (MTree.node kids).points) (s : Fin (m + 1))
    (h1 : mtreeOff kids s.val ≤ x) (h2 : x < mtreeOff kids (s.val + 1)) :
    mtreeFindKid kids x hx0 hx = s := by
  have hs := mtreeFindKid_spec kids x hx0 hx
  set t := mtreeFindKid kids x hx0 hx
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := mtreeOff_mono kids (show t.val + 1 ≤ s.val by omega)
    omega
  · have := mtreeOff_mono kids (show s.val + 1 ≤ t.val by omega)
    omega

lemma mtreeFindKid_mono {m : ℕ} (kids : Fin (m + 1) → MTree m) {x y : ℕ}
    (hx0 : 0 < x) (hx : x < (MTree.node kids).points)
    (hy0 : 0 < y) (hy : y < (MTree.node kids).points) (hxy : x ≤ y) :
    mtreeFindKid kids x hx0 hx ≤ mtreeFindKid kids y hy0 hy := by
  have hsx := mtreeFindKid_spec kids x hx0 hx
  have hsy := mtreeFindKid_spec kids y hy0 hy
  by_contra hgt
  push_neg at hgt
  have := mtreeOff_mono kids (show (mtreeFindKid kids y hy0 hy).val + 1 ≤ (mtreeFindKid kids x hx0 hx).val by omega)
  omega

def mtreeBlockMin {m : ℕ} : (d : MTree m) → Fin m → Fin d.points → ℕ
  | .empty, _, i => Fin.elim0 i
  | .node kids, r, i =>
    if h0 : i.val = 0 then 0
    else
      let s := mtreeFindKid kids i.val (by omega) i.isLt
      let j := mtreeBlockMin (kids s) r ⟨i.val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids i.val (by omega) i.isLt⟩
      if m - r.val ≤ s.val ∧ j = 0 then 0 else mtreeOff kids s.val + j

lemma mtreeBlockMin_zero {m : ℕ} (kids : Fin (m + 1) → MTree m) (r : Fin m) :
    mtreeBlockMin (MTree.node kids) r ⟨0, by simp [MTree.points]⟩ = 0 := by
  simp [mtreeBlockMin]

lemma mtreeBlockMin_zero_of_pos {m : ℕ} (d : MTree m) (r : Fin m) (hd : 0 < d.points) :
    mtreeBlockMin d r ⟨0, hd⟩ = 0 := by
  cases d with
  | empty => simp [MTree.points] at hd
  | node kids => exact mtreeBlockMin_zero kids r

lemma mtreeBlockMin_le {m : ℕ} : ∀ (d : MTree m) (r : Fin m) (i : Fin d.points),
    mtreeBlockMin d r i ≤ i.val
  | .empty, _, i => Fin.elim0 i
  | .node kids, r, i => by
    simp only [mtreeBlockMin]
    split_ifs with h0 h1
    · omega
    · omega
    · have hs := mtreeFindKid_spec kids i.val (by omega) i.isLt
      have ih := mtreeBlockMin_le (kids (mtreeFindKid kids i.val (by omega) i.isLt)) r
        ⟨i.val - mtreeOff kids (mtreeFindKid kids i.val (by omega) i.isLt).val,
          mtreeFindKid_lt_kid kids i.val (by omega) i.isLt⟩
      dsimp at ih
      omega

lemma mtreeBlockMin_lt {m : ℕ} (d : MTree m) (r : Fin m) (i : Fin d.points) :
    mtreeBlockMin d r i < d.points :=
  lt_of_le_of_lt (mtreeBlockMin_le d r i) i.isLt

lemma mtreeOff_pos {m : ℕ} (kids : Fin (m + 1) → MTree m) (s : ℕ) : 1 ≤ mtreeOff kids s := by
  simp [mtreeOff]

lemma mtreeBlockMin_pos_range {m : ℕ} (kids : Fin (m + 1) → MTree m) (r : Fin m)
    (i : Fin (MTree.node kids).points) (hi0 : 0 < i.val) :
    mtreeBlockMin (MTree.node kids) r i = 0 ∨
      (mtreeOff kids (mtreeFindKid kids i.val hi0 i.isLt).val ≤ mtreeBlockMin (MTree.node kids) r i ∧
        mtreeBlockMin (MTree.node kids) r i < mtreeOff kids ((mtreeFindKid kids i.val hi0 i.isLt).val + 1)) := by
  have hne : i.val ≠ 0 := by omega
  simp only [mtreeBlockMin, hne, ↓reduceDIte]
  split_ifs with h
  · left; rfl
  · right
    have hlt := mtreeBlockMin_lt (kids (mtreeFindKid kids i.val hi0 i.isLt)) r
      ⟨i.val - mtreeOff kids (mtreeFindKid kids i.val hi0 i.isLt).val, mtreeFindKid_lt_kid kids i.val hi0 i.isLt⟩
    rw [mtreeOff_succ]
    omega

lemma mtreeBlockMin_eq_zero_iff {m : ℕ} (kids : Fin (m + 1) → MTree m) (r : Fin m)
    (i : Fin (MTree.node kids).points) (hi0 : 0 < i.val) :
    mtreeBlockMin (MTree.node kids) r i = 0 ↔
      m - r.val ≤ (mtreeFindKid kids i.val hi0 i.isLt).val ∧
        mtreeBlockMin (kids (mtreeFindKid kids i.val hi0 i.isLt)) r
          ⟨i.val - mtreeOff kids (mtreeFindKid kids i.val hi0 i.isLt).val,
            mtreeFindKid_lt_kid kids i.val hi0 i.isLt⟩ = 0 := by
  have hne : i.val ≠ 0 := by omega
  simp only [mtreeBlockMin, hne, ↓reduceDIte]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · have hge := mtreeOff_pos kids (mtreeFindKid kids i.val hi0 i.isLt).val
    exact ⟨fun h0 => by omega, fun h' => absurd h' h⟩

lemma mtreeBlockMin_node_at {m : ℕ} (kids : Fin (m + 1) → MTree m) (r : Fin m)
    (s : Fin (m + 1)) (u : Fin (kids s).points) :
    let i : Fin (MTree.node kids).points := ⟨mtreeOff kids s.val + u.val, by
      have h1 := mtreeOff_succ kids s
      have h2 := mtreeOff_mono kids (show s.val + 1 ≤ m + 1 by omega)
      rw [mtreeOff_last] at h2; omega⟩
    mtreeBlockMin (MTree.node kids) r i =
      if m - r.val ≤ s.val ∧ mtreeBlockMin (kids s) r u = 0 then 0
      else mtreeOff kids s.val + mtreeBlockMin (kids s) r u := by
  intro i
  have hi0 : 0 < i.val := by have := mtreeOff_pos kids s.val; dsimp [i]; omega
  have hne : i.val ≠ 0 := by omega
  have hfind : mtreeFindKid kids i.val hi0 i.isLt = s := by
    refine mtreeFindKid_unique kids i.val hi0 i.isLt s ?_ ?_
    · dsimp [i]; omega
    · rw [mtreeOff_succ]; dsimp [i]; omega
  simp only [mtreeBlockMin, hne, ↓reduceDIte]
  have hstep : ∀ (s₁ s₂ : Fin (m + 1)), s₁ = s₂ →
      ∀ (u₁ : Fin (kids s₁).points) (u₂ : Fin (kids s₂).points), u₁.val = u₂.val →
      (if m - r.val ≤ s₁.val ∧ mtreeBlockMin (kids s₁) r u₁ = 0 then 0
       else mtreeOff kids s₁.val + mtreeBlockMin (kids s₁) r u₁) =
      (if m - r.val ≤ s₂.val ∧ mtreeBlockMin (kids s₂) r u₂ = 0 then 0
       else mtreeOff kids s₂.val + mtreeBlockMin (kids s₂) r u₂) := by
    rintro s₁ _ rfl u₁ u₂ hu
    have : u₁ = u₂ := Fin.ext hu
    rw [this]
  exact hstep _ s hfind _ u (by dsimp [i]; rw [hfind]; omega)

lemma mtreeBlockMin_at_eq {m : ℕ} (kids : Fin (m + 1) → MTree m) (r : Fin m)
    (v : Fin (MTree.node kids).points) (s : Fin (m + 1)) (u : Fin (kids s).points)
    (hv : v.val = mtreeOff kids s.val + u.val) :
    mtreeBlockMin (MTree.node kids) r v =
      if m - r.val ≤ s.val ∧ mtreeBlockMin (kids s) r u = 0 then 0
      else mtreeOff kids s.val + mtreeBlockMin (kids s) r u := by
  have hveq : v = ⟨mtreeOff kids s.val + u.val, by
      have h1 := mtreeOff_succ kids s
      have h2 := mtreeOff_mono kids (show s.val + 1 ≤ m + 1 by omega)
      rw [mtreeOff_last] at h2; omega⟩ := Fin.ext hv
  rw [hveq]
  exact mtreeBlockMin_node_at kids r s u

lemma mtreeBlockMin_noncrossing {m : ℕ} : ∀ (d : MTree m) (r : Fin m) (x y z w : Fin d.points),
    x < y → y < z → z < w →
    mtreeBlockMin d r x = mtreeBlockMin d r z →
    mtreeBlockMin d r y = mtreeBlockMin d r w →
    mtreeBlockMin d r x = mtreeBlockMin d r y
  | .empty, _, x, _, _, _, _, _, _, _, _ => Fin.elim0 x
  | .node kids, r, x, y, z, w, hxy, hyz, hzw, hxz, hyw => by
    by_cases hfx0 : mtreeBlockMin (MTree.node kids) r x = 0
    · by_cases hfy0 : mtreeBlockMin (MTree.node kids) r y = 0
      · rw [hfx0, hfy0]
      · exfalso
        have hfz0 : mtreeBlockMin (MTree.node kids) r z = 0 := hxz.symm.trans hfx0
        have hfw0 : mtreeBlockMin (MTree.node kids) r w ≠ 0 := hyw ▸ hfy0
        have hy0 : 0 < y.val := by
          by_contra h; have hyz' : y.val = 0 := by omega
          simp [mtreeBlockMin, hyz'] at hfy0
        have hz0 : 0 < z.val := by omega
        have hw0 : 0 < w.val := by omega
        set sy := mtreeFindKid kids y.val hy0 y.isLt
        set sz := mtreeFindKid kids z.val hz0 z.isLt
        set sw := mtreeFindKid kids w.val hw0 w.isLt
        have hsy : mtreeOff kids sy.val ≤ y.val ∧ y.val < mtreeOff kids (sy.val + 1) := mtreeFindKid_spec kids y.val hy0 y.isLt
        have hsz : mtreeOff kids sz.val ≤ z.val ∧ z.val < mtreeOff kids (sz.val + 1) := mtreeFindKid_spec kids z.val hz0 z.isLt
        have hsw : mtreeOff kids sw.val ≤ w.val ∧ w.val < mtreeOff kids (sw.val + 1) := mtreeFindKid_spec kids w.val hw0 w.isLt
        have hyr : mtreeOff kids sy.val ≤ mtreeBlockMin (MTree.node kids) r y ∧
            mtreeBlockMin (MTree.node kids) r y < mtreeOff kids (sy.val + 1) :=
          (mtreeBlockMin_pos_range kids r y hy0).resolve_left hfy0
        have hwr : mtreeOff kids sw.val ≤ mtreeBlockMin (MTree.node kids) r w ∧
            mtreeBlockMin (MTree.node kids) r w < mtreeOff kids (sw.val + 1) :=
          (mtreeBlockMin_pos_range kids r w hw0).resolve_left hfw0
        have hsy_eq_sw : sy = sw := by
          by_contra hne
          have hlt : sy.val < sw.val := lt_of_le_of_ne (mtreeFindKid_mono kids hy0 y.isLt hw0 w.isLt (by omega)) (Fin.val_ne_of_ne hne)
          have := mtreeOff_mono kids (show sy.val + 1 ≤ sw.val by omega)
          omega
        have hsy_eq_sz : sy = sz := le_antisymm
          (mtreeFindKid_mono kids hy0 y.isLt hz0 z.isLt (by omega))
          (hsy_eq_sw ▸ mtreeFindKid_mono kids hz0 z.isLt hw0 w.isLt (by omega))
        -- Now y, z, w all lie in kids sy!
        have hsy_sp : mtreeOff kids sy.val ≤ y.val ∧ y.val < mtreeOff kids sy.val + (kids sy).points := by
          rw [← mtreeOff_succ]; exact hsy
        have hsz_sp : mtreeOff kids sy.val ≤ z.val ∧ z.val < mtreeOff kids sy.val + (kids sy).points := by
          rw [← mtreeOff_succ, hsy_eq_sz]; exact hsz
        have hsw_sp : mtreeOff kids sy.val ≤ w.val ∧ w.val < mtreeOff kids sy.val + (kids sy).points := by
          rw [← mtreeOff_succ, hsy_eq_sw]; exact hsw
        have hkid_pos : 0 < (kids sy).points := by omega
        let u0 : Fin (kids sy).points := ⟨0, hkid_pos⟩
        let uy : Fin (kids sy).points := ⟨y.val - mtreeOff kids sy.val, by omega⟩
        let uz : Fin (kids sy).points := ⟨z.val - mtreeOff kids sy.val, by omega⟩
        let uw : Fin (kids sy).points := ⟨w.val - mtreeOff kids sy.val, by omega⟩
        have hy_at := mtreeBlockMin_at_eq kids r y sy uy (by dsimp [uy]; omega)
        have hz_at := mtreeBlockMin_at_eq kids r z sy uz (by dsimp [uz]; omega)
        have hw_at := mtreeBlockMin_at_eq kids r w sy uw (by dsimp [uw]; omega)
        have hpos_off := mtreeOff_pos kids sy.val
        have hfz_cond : m - r.val ≤ sy.val ∧ mtreeBlockMin (kids sy) r uz = 0 := by
          rw [hz_at] at hfz0; split_ifs at hfz0 with hc; exact hc; omega
        have huy_ne : mtreeBlockMin (kids sy) r uy ≠ 0 := by
          intro h; rw [hy_at, if_pos ⟨hfz_cond.1, h⟩] at hfy0; exact hfy0 rfl
        have huw_ne : mtreeBlockMin (kids sy) r uw ≠ 0 := by
          intro h; rw [hw_at, if_pos ⟨hfz_cond.1, h⟩] at hfw0; exact hfw0 rfl
        have hu0_zero : mtreeBlockMin (kids sy) r u0 = 0 := mtreeBlockMin_zero_of_pos (kids sy) r hkid_pos
        have huy_pos : 0 < uy.val := by
          by_contra h
          have huy0 : uy = u0 := Fin.ext (by change uy.val = 0; omega)
          exact huy_ne (huy0 ▸ hu0_zero)
        have huy_eq_uw : mtreeBlockMin (kids sy) r uy = mtreeBlockMin (kids sy) r uw := by
          rw [if_neg (by tauto)] at hy_at hw_at; rw [hy_at, hw_at] at hyw; omega
        have hcross := mtreeBlockMin_noncrossing (kids sy) r u0 uy uz uw
          (Fin.mk_lt_mk.2 (by omega))
          (Fin.mk_lt_mk.2 (by omega))
          (Fin.mk_lt_mk.2 (by omega))
          (hu0_zero.trans hfz_cond.2.symm) huy_eq_uw
        rw [hu0_zero] at hcross
        exact huy_ne hcross.symm
    · -- f x ≠ 0, so x, y, z, w all lie in the same kid sx!
      have hfz0 : mtreeBlockMin (MTree.node kids) r z ≠ 0 := hxz ▸ hfx0
      have hx0 : 0 < x.val := by
        by_contra h; have hxz' : x.val = 0 := by omega
        simp [mtreeBlockMin, hxz'] at hfx0
      have hy0 : 0 < y.val := by omega
      have hz0 : 0 < z.val := by omega
      have hw0 : 0 < w.val := by omega
      set sx := mtreeFindKid kids x.val hx0 x.isLt
      set sy := mtreeFindKid kids y.val hy0 y.isLt
      set sz := mtreeFindKid kids z.val hz0 z.isLt
      set sw := mtreeFindKid kids w.val hw0 w.isLt
      have hsx : mtreeOff kids sx.val ≤ x.val ∧ x.val < mtreeOff kids (sx.val + 1) := mtreeFindKid_spec kids x.val hx0 x.isLt
      have hsy : mtreeOff kids sy.val ≤ y.val ∧ y.val < mtreeOff kids (sy.val + 1) := mtreeFindKid_spec kids y.val hy0 y.isLt
      have hsz : mtreeOff kids sz.val ≤ z.val ∧ z.val < mtreeOff kids (sz.val + 1) := mtreeFindKid_spec kids z.val hz0 z.isLt
      have hsw : mtreeOff kids sw.val ≤ w.val ∧ w.val < mtreeOff kids (sw.val + 1) := mtreeFindKid_spec kids w.val hw0 w.isLt
      have hxr : mtreeOff kids sx.val ≤ mtreeBlockMin (MTree.node kids) r x ∧
          mtreeBlockMin (MTree.node kids) r x < mtreeOff kids (sx.val + 1) :=
        (mtreeBlockMin_pos_range kids r x hx0).resolve_left hfx0
      have hzr : mtreeOff kids sz.val ≤ mtreeBlockMin (MTree.node kids) r z ∧
          mtreeBlockMin (MTree.node kids) r z < mtreeOff kids (sz.val + 1) :=
        (mtreeBlockMin_pos_range kids r z hz0).resolve_left hfz0
      have hsx_eq_sz : sx = sz := by
        by_contra hne
        have hlt : sx.val < sz.val := lt_of_le_of_ne (mtreeFindKid_mono kids hx0 x.isLt hz0 z.isLt (by omega)) (Fin.val_ne_of_ne hne)
        have := mtreeOff_mono kids (show sx.val + 1 ≤ sz.val by omega)
        omega
      have hsx_eq_sy : sx = sy := le_antisymm
        (mtreeFindKid_mono kids hx0 x.isLt hy0 y.isLt (by omega))
        (hsx_eq_sz ▸ mtreeFindKid_mono kids hy0 y.isLt hz0 z.isLt (by omega))
      have hsx_sp : mtreeOff kids sx.val ≤ x.val ∧ x.val < mtreeOff kids sx.val + (kids sx).points := by
        rw [← mtreeOff_succ]; exact hsx
      have hsy_sp : mtreeOff kids sx.val ≤ y.val ∧ y.val < mtreeOff kids sx.val + (kids sx).points := by
        rw [← mtreeOff_succ, hsx_eq_sy]; exact hsy
      have hsz_sp : mtreeOff kids sx.val ≤ z.val ∧ z.val < mtreeOff kids sx.val + (kids sx).points := by
        rw [← mtreeOff_succ, hsx_eq_sz]; exact hsz
      have hpos_off := mtreeOff_pos kids sx.val
      by_cases hfy0 : mtreeBlockMin (MTree.node kids) r y = 0
      · exfalso
        have hkid_pos : 0 < (kids sx).points := by omega
        let u0 : Fin (kids sx).points := ⟨0, hkid_pos⟩
        let ux : Fin (kids sx).points := ⟨x.val - mtreeOff kids sx.val, by omega⟩
        let uy : Fin (kids sx).points := ⟨y.val - mtreeOff kids sx.val, by omega⟩
        let uz : Fin (kids sx).points := ⟨z.val - mtreeOff kids sx.val, by omega⟩
        have hx_at := mtreeBlockMin_at_eq kids r x sx ux (by dsimp [ux]; omega)
        have hy_at := mtreeBlockMin_at_eq kids r y sx uy (by dsimp [uy]; omega)
        have hz_at := mtreeBlockMin_at_eq kids r z sx uz (by dsimp [uz]; omega)
        have hfy_cond : m - r.val ≤ sx.val ∧ mtreeBlockMin (kids sx) r uy = 0 := by
          rw [hy_at] at hfy0; split_ifs at hfy0 with hc; exact hc; omega
        have hux_ne : mtreeBlockMin (kids sx) r ux ≠ 0 := by
          intro h; rw [hx_at, if_pos ⟨hfy_cond.1, h⟩] at hfx0; exact hfx0 rfl
        have huz_ne : mtreeBlockMin (kids sx) r uz ≠ 0 := by
          intro h; rw [hz_at, if_pos ⟨hfy_cond.1, h⟩] at hfz0; exact hfz0 rfl
        have hu0_zero : mtreeBlockMin (kids sx) r u0 = 0 := mtreeBlockMin_zero_of_pos (kids sx) r hkid_pos
        have hux_pos : 0 < ux.val := by
          by_contra h
          have hux0 : ux = u0 := Fin.ext (by change ux.val = 0; omega)
          exact hux_ne (hux0 ▸ hu0_zero)
        have hux_eq_uz : mtreeBlockMin (kids sx) r ux = mtreeBlockMin (kids sx) r uz := by
          rw [if_neg (by tauto)] at hx_at hz_at; rw [hx_at, hz_at] at hxz; omega
        have hcross := mtreeBlockMin_noncrossing (kids sx) r u0 ux uy uz
          (Fin.mk_lt_mk.2 (by omega))
          (Fin.mk_lt_mk.2 (by omega))
          (Fin.mk_lt_mk.2 (by omega))
          (hu0_zero.trans hfy_cond.2.symm) hux_eq_uz
        rw [hu0_zero] at hcross
        exact hux_ne hcross.symm
      · -- f y ≠ 0, so f w ≠ 0, so sw = sy = sx as well!
        have hfw0 : mtreeBlockMin (MTree.node kids) r w ≠ 0 := hyw ▸ hfy0
        have hyr : mtreeOff kids sy.val ≤ mtreeBlockMin (MTree.node kids) r y ∧
            mtreeBlockMin (MTree.node kids) r y < mtreeOff kids (sy.val + 1) :=
          (mtreeBlockMin_pos_range kids r y hy0).resolve_left hfy0
        have hwr : mtreeOff kids sw.val ≤ mtreeBlockMin (MTree.node kids) r w ∧
            mtreeBlockMin (MTree.node kids) r w < mtreeOff kids (sw.val + 1) :=
          (mtreeBlockMin_pos_range kids r w hw0).resolve_left hfw0
        have hsy_eq_sw : sy = sw := by
          by_contra hne
          have hlt : sy.val < sw.val := lt_of_le_of_ne (mtreeFindKid_mono kids hy0 y.isLt hw0 w.isLt (by omega)) (Fin.val_ne_of_ne hne)
          have := mtreeOff_mono kids (show sy.val + 1 ≤ sw.val by omega)
          omega
        have hsx_eq_sw : sx = sw := hsx_eq_sy.trans hsy_eq_sw
        have hsw_sp : mtreeOff kids sx.val ≤ w.val ∧ w.val < mtreeOff kids sx.val + (kids sx).points := by
          rw [← mtreeOff_succ, hsx_eq_sw]; exact hsw
        let ux : Fin (kids sx).points := ⟨x.val - mtreeOff kids sx.val, by omega⟩
        let uy : Fin (kids sx).points := ⟨y.val - mtreeOff kids sx.val, by omega⟩
        let uz : Fin (kids sx).points := ⟨z.val - mtreeOff kids sx.val, by omega⟩
        let uw : Fin (kids sx).points := ⟨w.val - mtreeOff kids sx.val, by omega⟩
        have hx_at := mtreeBlockMin_at_eq kids r x sx ux (by dsimp [ux]; omega)
        have hy_at := mtreeBlockMin_at_eq kids r y sx uy (by dsimp [uy]; omega)
        have hz_at := mtreeBlockMin_at_eq kids r z sx uz (by dsimp [uz]; omega)
        have hw_at := mtreeBlockMin_at_eq kids r w sx uw (by dsimp [uw]; omega)
        have hx_v : mtreeBlockMin (MTree.node kids) r x = mtreeOff kids sx.val + mtreeBlockMin (kids sx) r ux := by
          split_ifs at hx_at; exact absurd hx_at hfx0; exact hx_at
        have hy_v : mtreeBlockMin (MTree.node kids) r y = mtreeOff kids sx.val + mtreeBlockMin (kids sx) r uy := by
          split_ifs at hy_at; exact absurd hy_at hfy0; exact hy_at
        have hz_v : mtreeBlockMin (MTree.node kids) r z = mtreeOff kids sx.val + mtreeBlockMin (kids sx) r uz := by
          split_ifs at hz_at; exact absurd hz_at hfz0; exact hz_at
        have hw_v : mtreeBlockMin (MTree.node kids) r w = mtreeOff kids sx.val + mtreeBlockMin (kids sx) r uw := by
          split_ifs at hw_at; exact absurd hw_at hfw0; exact hw_at
        rw [hx_v, hy_v]
        congr 1
        exact mtreeBlockMin_noncrossing (kids sx) r ux uy uz uw
          (Fin.mk_lt_mk.2 (by omega))
          (Fin.mk_lt_mk.2 (by omega))
          (Fin.mk_lt_mk.2 (by omega))
          (by omega) (by omega)

lemma mtreeBlockMin_mono {m : ℕ} : ∀ (d : MTree m) {r₁ r₂ : Fin m} (_hr : r₁ ≤ r₂)
    (i j : Fin d.points),
    mtreeBlockMin d r₁ i = mtreeBlockMin d r₁ j →
    mtreeBlockMin d r₂ i = mtreeBlockMin d r₂ j
  | .empty, _, _, _, i, _, _ => Fin.elim0 i
  | .node kids, r₁, r₂, hr, i, j, hij => by
    have hzero : ∀ (x : Fin (MTree.node kids).points),
        mtreeBlockMin (MTree.node kids) r₁ x = 0 →
        mtreeBlockMin (MTree.node kids) r₂ x = 0 := by
      intro x hx
      by_cases hx0 : x.val = 0
      · simp [mtreeBlockMin, hx0]
      · have hxpos : 0 < x.val := by omega
        rw [mtreeBlockMin_eq_zero_iff kids r₁ x hxpos] at hx
        rw [mtreeBlockMin_eq_zero_iff kids r₂ x hxpos]
        refine ⟨by omega, ?_⟩
        set s := mtreeFindKid kids x.val hxpos x.isLt
        let u : Fin (kids s).points := ⟨x.val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids x.val hxpos x.isLt⟩
        have hkid_pos : 0 < (kids s).points := Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
        let u0 : Fin (kids s).points := ⟨0, hkid_pos⟩
        have hu0_1 : mtreeBlockMin (kids s) r₁ u0 = 0 := mtreeBlockMin_zero_of_pos (kids s) r₁ hkid_pos
        have hu0_2 : mtreeBlockMin (kids s) r₂ u0 = 0 := mtreeBlockMin_zero_of_pos (kids s) r₂ hkid_pos
        rw [← hu0_2]
        exact mtreeBlockMin_mono (kids s) hr u u0 (hx.2.trans hu0_1.symm)
    by_cases hi0 : mtreeBlockMin (MTree.node kids) r₁ i = 0
    · rw [hzero i hi0, hzero j (hij.symm.trans hi0)]
    · have hj0 : mtreeBlockMin (MTree.node kids) r₁ j ≠ 0 := hij ▸ hi0
      have hipos : 0 < i.val := by
        by_contra h; have hz : i.val = 0 := by omega
        exact hi0 (by simp [mtreeBlockMin, hz])
      have hjpos : 0 < j.val := by
        by_contra h; have hz : j.val = 0 := by omega
        exact hj0 (by simp [mtreeBlockMin, hz])
      set si := mtreeFindKid kids i.val hipos i.isLt
      set sj := mtreeFindKid kids j.val hjpos j.isLt
      have hsi : mtreeOff kids si.val ≤ i.val ∧ i.val < mtreeOff kids (si.val + 1) := mtreeFindKid_spec kids i.val hipos i.isLt
      have hsj : mtreeOff kids sj.val ≤ j.val ∧ j.val < mtreeOff kids (sj.val + 1) := mtreeFindKid_spec kids j.val hjpos j.isLt
      have hir : mtreeOff kids si.val ≤ mtreeBlockMin (MTree.node kids) r₁ i ∧
          mtreeBlockMin (MTree.node kids) r₁ i < mtreeOff kids (si.val + 1) :=
        (mtreeBlockMin_pos_range kids r₁ i hipos).resolve_left hi0
      have hjr : mtreeOff kids sj.val ≤ mtreeBlockMin (MTree.node kids) r₁ j ∧
          mtreeBlockMin (MTree.node kids) r₁ j < mtreeOff kids (sj.val + 1) :=
        (mtreeBlockMin_pos_range kids r₁ j hjpos).resolve_left hj0
      have hsi_eq_sj : si = sj := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := mtreeOff_mono kids (show si.val + 1 ≤ sj.val by omega); omega
        · have := mtreeOff_mono kids (show sj.val + 1 ≤ si.val by omega); omega
      have hsi_sp : mtreeOff kids si.val ≤ i.val ∧ i.val < mtreeOff kids si.val + (kids si).points := by
        rw [← mtreeOff_succ]; exact hsi
      have hsj_sp : mtreeOff kids si.val ≤ j.val ∧ j.val < mtreeOff kids si.val + (kids si).points := by
        rw [← mtreeOff_succ, hsi_eq_sj]; exact hsj
      let ui : Fin (kids si).points := ⟨i.val - mtreeOff kids si.val, by omega⟩
      let uj : Fin (kids si).points := ⟨j.val - mtreeOff kids si.val, by omega⟩
      have h1i := mtreeBlockMin_at_eq kids r₁ i si ui (by dsimp [ui]; omega)
      have h1j := mtreeBlockMin_at_eq kids r₁ j si uj (by dsimp [uj]; omega)
      split_ifs at h1i with hc1i
      · exact absurd h1i hi0
      split_ifs at h1j with hc1j
      · exact absurd h1j hj0
      have huij : mtreeBlockMin (kids si) r₁ ui = mtreeBlockMin (kids si) r₁ uj := by omega
      have huij2 := mtreeBlockMin_mono (kids si) hr ui uj huij
      have h2i := mtreeBlockMin_at_eq kids r₂ i si ui (by dsimp [ui]; omega)
      have h2j := mtreeBlockMin_at_eq kids r₂ j si uj (by dsimp [uj]; omega)
      rw [h2i, h2j, huij2]

noncomputable def mtreeToChain {m : ℕ} (d : MTree m) : NCChain m d.points := by
  classical
  exact ⟨fun r => ⟨Finpartition.ofSetoid (Setoid.ker (mtreeBlockMin d r)), by
    rw [isNoncrossing_iff_part]
    intro a b c d' hab hbc hcd hac hbd
    rw [ofSetoid_ker_part_eq] at hac hbd ⊢
    exact mtreeBlockMin_noncrossing d r a b c d' hab hbc hcd hac hbd⟩,
   fun r₁ r₂ hr => by
     rw [le_iff_part]
     intro i j hij
     rw [ofSetoid_ker_part_eq] at hij ⊢
     exact mtreeBlockMin_mono d hr i j hij⟩

lemma mtreeToChain_part_eq {m : ℕ} (d : MTree m) (r : Fin m) (i j : Fin d.points) :
    ((mtreeToChain d).1 r).1.part i = ((mtreeToChain d).1 r).1.part j ↔
      mtreeBlockMin d r i = mtreeBlockMin d r j := by
  classical
  exact ofSetoid_ker_part_eq (mtreeBlockMin d r) i j

lemma nextInZeroBlock_mtreeToChain {m : ℕ} (kids : Fin (m + 1) → MTree m) (r : Fin m) :
    nextInZeroBlock (by simp [MTree.points] : 0 < (MTree.node kids).points)
      ((mtreeToChain (MTree.node kids)).1 r).1 = mtreeOff kids (m - r.val) := by
  have h0 : 0 < (MTree.node kids).points := by simp [MTree.points]
  by_cases hlt : mtreeOff kids (m - r.val) < (MTree.node kids).points
  · have hpos : 0 < mtreeOff kids (m - r.val) := by
      have := mtreeOff_mono kids (Nat.zero_le (m - r.val))
      rw [mtreeOff_zero] at this; omega
    let x0 : Fin (MTree.node kids).points := ⟨mtreeOff kids (m - r.val), hlt⟩
    set s0 := mtreeFindKid kids x0.val hpos x0.isLt
    have hs0 : mtreeOff kids s0.val ≤ x0.val ∧ x0.val < mtreeOff kids (s0.val + 1) :=
      mtreeFindKid_spec kids x0.val hpos x0.isLt
    have hs0_ge : m - r.val ≤ s0.val := by
      by_contra h
      have := mtreeOff_mono kids (show s0.val + 1 ≤ m - r.val by omega)
      dsimp [x0] at hs0; omega
    have hs0_eq : mtreeOff kids s0.val = mtreeOff kids (m - r.val) :=
      le_antisymm hs0.1 (mtreeOff_mono kids hs0_ge)
    have hkid_pos : 0 < (kids s0).points := by rw [mtreeOff_succ] at hs0; omega
    have hx0_zero : mtreeBlockMin (MTree.node kids) r x0 = 0 := by
      rw [mtreeBlockMin_at_eq kids r x0 s0 ⟨0, hkid_pos⟩ (by dsimp [x0]; omega)]
      rw [if_pos ⟨hs0_ge, mtreeBlockMin_zero_of_pos (kids s0) r hkid_pos⟩]
    have hx0_mem : x0 ∈ (((mtreeToChain (MTree.node kids)).1 r).1.part ⟨0, h0⟩).filter (fun y => 0 < y.val) := by
      rw [Finset.mem_filter, ← part_eq_part_iff, mtreeToChain_part_eq, hx0_zero, mtreeBlockMin_zero]
      exact ⟨rfl, hpos⟩
    have hS : ((((mtreeToChain (MTree.node kids)).1 r).1.part ⟨0, h0⟩).filter (fun y => 0 < y.val)).Nonempty :=
      ⟨x0, hx0_mem⟩
    simp only [nextInZeroBlock, hS, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.min'_le _ x0 hx0_mem
    · have hm := Finset.min'_mem _ hS
      rw [Finset.mem_filter, ← part_eq_part_iff, mtreeToChain_part_eq, mtreeBlockMin_zero] at hm
      have hloc := (mtreeBlockMin_eq_zero_iff kids r _ hm.2).1 hm.1
      have hsp := mtreeFindKid_spec kids _ hm.2 (Finset.min' _ hS).isLt
      have hmono := mtreeOff_mono kids hloc.1
      omega
  · have heq : mtreeOff kids (m - r.val) = (MTree.node kids).points :=
      le_antisymm (by rw [← mtreeOff_last]; exact mtreeOff_mono kids (by omega)) (by omega)
    rw [heq]
    simp only [nextInZeroBlock]
    split_ifs with hS
    · exfalso
      have hm := Finset.min'_mem _ hS
      rw [Finset.mem_filter, ← part_eq_part_iff, mtreeToChain_part_eq, mtreeBlockMin_zero] at hm
      have hloc := (mtreeBlockMin_eq_zero_iff kids r _ hm.2).1 hm.1
      have hsp := mtreeFindKid_spec kids _ hm.2 (Finset.min' _ hS).isLt
      have hmono := mtreeOff_mono kids hloc.1
      have hlt' := (Finset.min' _ hS).isLt
      omega
    · rfl

lemma mtreeBlockMin_inj {m : ℕ} : ∀ (d₁ d₂ : MTree m) (h : d₁.points = d₂.points),
    (∀ (r : Fin m) (i j : Fin d₁.points),
      mtreeBlockMin d₁ r i = mtreeBlockMin d₁ r j ↔
        mtreeBlockMin d₂ r (i.cast h) = mtreeBlockMin d₂ r (j.cast h)) →
    d₁ = d₂
  | .empty, .empty, _, _ => rfl
  | .empty, .node _, h, _ => by simp [MTree.points] at h; omega
  | .node _, .empty, h, _ => by simp [MTree.points] at h
  | .node kids₁, .node kids₂, h, hiff => by
    have hoff : ∀ s : ℕ, s ≤ m + 1 → mtreeOff kids₁ s = mtreeOff kids₂ s := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [mtreeOff_zero]
      · by_cases hsm : s = m + 1
        · subst hsm; rw [mtreeOff_last, mtreeOff_last]; exact h
        · let r : Fin m := ⟨m - s, by omega⟩
          have hr_eq : m - r.val = s := by dsimp [r]; omega
          rw [← hr_eq, ← nextInZeroBlock_mtreeToChain kids₁ r, ← nextInZeroBlock_mtreeToChain kids₂ r]
          have h01 : 0 < (MTree.node kids₁).points := by simp [MTree.points]
          have h02 : 0 < (MTree.node kids₂).points := by simp [MTree.points]
          -- Show nextInZeroBlock agrees because the 0-blocks match under Fin.cast h!
          let S₁ := (((mtreeToChain (MTree.node kids₁)).1 r).1.part ⟨0, h01⟩).filter (fun x => 0 < x.val)
          let S₂ := (((mtreeToChain (MTree.node kids₂)).1 r).1.part ⟨0, h02⟩).filter (fun x => 0 < x.val)
          have hmem : ∀ (x : Fin (MTree.node kids₁).points), x ∈ S₁ ↔ x.cast h ∈ S₂ := by
            intro x
            simp only [S₁, S₂, Finset.mem_filter, ← part_eq_part_iff, mtreeToChain_part_eq,
              Fin.val_cast]
            constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
            · exact (hiff r x ⟨0, h01⟩).1 h1
            · exact (hiff r x ⟨0, h01⟩).2 h1
          simp only [nextInZeroBlock]
          change (if hS1 : S₁.Nonempty then (S₁.min' hS1).val else (MTree.node kids₁).points) =
            (if hS2 : S₂.Nonempty then (S₂.min' hS2).val else (MTree.node kids₂).points)
          by_cases hS1 : S₁.Nonempty
          · by_cases hS2 : S₂.Nonempty
            · simp only [hS1, hS2, ↓reduceDIte]
              apply le_antisymm
              · have hm2 : ((S₂.min' hS2).cast h.symm) ∈ S₁ := by
                  rw [hmem]; simpa using Finset.min'_mem S₂ hS2
                exact Finset.min'_le S₁ _ hm2
              · have hm1 : (S₁.min' hS1).cast h ∈ S₂ := (hmem _).1 (Finset.min'_mem S₁ hS1)
                exact Finset.min'_le S₂ _ hm1
            · obtain ⟨x, hx⟩ := hS1
              exact absurd ⟨x.cast h, (hmem x).1 hx⟩ hS2
          · by_cases hS2 : S₂.Nonempty
            · obtain ⟨y, hy⟩ := hS2
              have hy' : y.cast h.symm ∈ S₁ := by rw [hmem]; simpa using hy
              exact absurd ⟨_, hy'⟩ hS1
            · simp only [hS1, hS2, ↓reduceDIte]
              exact h
    congr 1
    ext s
    have hpts : (kids₁ s).points = (kids₂ s).points := by
      have h1 := hoff s.val (by omega)
      have h2 := hoff (s.val + 1) (by omega)
      rw [mtreeOff_succ, mtreeOff_succ] at h2
      omega
    refine mtreeBlockMin_inj (kids₁ s) (kids₂ s) hpts (fun r u v => ?_)
    let i : Fin (MTree.node kids₁).points := ⟨mtreeOff kids₁ s.val + u.val, by
      have h1 := mtreeOff_succ kids₁ s; have h2 := mtreeOff_mono kids₁ (show s.val + 1 ≤ m + 1 by omega)
      rw [mtreeOff_last] at h2; omega⟩
    let j : Fin (MTree.node kids₁).points := ⟨mtreeOff kids₁ s.val + v.val, by
      have h1 := mtreeOff_succ kids₁ s; have h2 := mtreeOff_mono kids₁ (show s.val + 1 ≤ m + 1 by omega)
      rw [mtreeOff_last] at h2; omega⟩
    have hsub := hiff r i j
    have h1i := mtreeBlockMin_node_at kids₁ r s u
    have h1j := mtreeBlockMin_node_at kids₁ r s v
    have h2i := mtreeBlockMin_node_at kids₂ r s (u.cast hpts)
    have h2j := mtreeBlockMin_node_at kids₂ r s (v.cast hpts)
    have hic : i.cast h = ⟨mtreeOff kids₂ s.val + (u.cast hpts).val, by
      have h1 := mtreeOff_succ kids₂ s; have h2 := mtreeOff_mono kids₂ (show s.val + 1 ≤ m + 1 by omega)
      rw [mtreeOff_last] at h2; omega⟩ := Fin.ext (by dsimp [i]; rw [hoff s.val (by omega)])
    have hjc : j.cast h = ⟨mtreeOff kids₂ s.val + (v.cast hpts).val, by
      have h1 := mtreeOff_succ kids₂ s; have h2 := mtreeOff_mono kids₂ (show s.val + 1 ≤ m + 1 by omega)
      rw [mtreeOff_last] at h2; omega⟩ := Fin.ext (by dsimp [j]; rw [hoff s.val (by omega)])
    rw [← hic] at h2i; rw [← hjc] at h2j
    have hge1 := mtreeOff_pos kids₁ s.val
    have hge2 := mtreeOff_pos kids₂ s.val
    rw [h1i, h1j, h2i, h2j] at hsub
    by_cases hmr : m - r.val ≤ s.val
    · simp only [hmr, true_and] at hsub
      split_ifs at hsub <;> omega
    · simp only [hmr, false_and, ↓reduceIte] at hsub
      omega

noncomputable def chainBound {m n : ℕ} (hn : 0 < n) (c : NCChain m n) (s : ℕ) : ℕ :=
  if h0 : s = 0 then 1
  else if h : s ≤ m then nextInZeroBlock hn (c.1 ⟨m - s, by omega⟩).1
  else n

lemma chainBound_mono {m n : ℕ} (hn : 0 < n) (c : NCChain m n) :
    ∀ s₁ s₂, s₁ ≤ s₂ → s₂ ≤ m + 1 → chainBound hn c s₁ ≤ chainBound hn c s₂ := by
  intro s₁ s₂ h12 h2
  simp only [chainBound]
  split_ifs with h10 h1m h20 h2m
  · exact le_rfl
  · exact (nextInZeroBlock_bounds hn _).1
  · omega
  · omega
  · exact nextInZeroBlock_anti hn (c.2 (show (⟨m - s₂, by omega⟩ : Fin m) ≤ ⟨m - s₁, by omega⟩ by
      change m - s₂ ≤ m - s₁; omega))
  · exact (nextInZeroBlock_bounds hn _).2
  · omega
  · omega
  · exact le_rfl

lemma chainBound_zero {m n : ℕ} (hn : 0 < n) (c : NCChain m n) : chainBound hn c 0 = 1 := by
  simp [chainBound]

lemma chainBound_last {m n : ℕ} (hn : 0 < n) (c : NCChain m n) : chainBound hn c (m + 1) = n := by
  simp [chainBound]

lemma chainBound_pos {m n : ℕ} (hn : 0 < n) (c : NCChain m n) (s : ℕ) (hs : s ≤ m + 1) :
    1 ≤ chainBound hn c s := by
  have h := chainBound_mono hn c 0 s (Nat.zero_le _) hs
  rwa [chainBound_zero] at h

lemma chainBound_le_n {m n : ℕ} (hn : 0 < n) (c : NCChain m n) (s : ℕ) (hs : s ≤ m + 1) :
    chainBound hn c s ≤ n := by
  have h := chainBound_mono hn c s (m + 1) hs le_rfl
  rwa [chainBound_last] at h

noncomputable def chainToMTree (m : ℕ) : (n : ℕ) → NCChain m n → MTree m
  | 0, _ => .empty
  | n + 1, c =>
    .node fun s : Fin (m + 1) =>
      let lo := chainBound (Nat.succ_pos n) c s.val
      let hi := chainBound (Nat.succ_pos n) c (s.val + 1)
      have hlo : 1 ≤ lo := chainBound_pos (Nat.succ_pos n) c s.val (by omega)
      have hle : lo ≤ hi := chainBound_mono (Nat.succ_pos n) c s.val (s.val + 1) (by omega) (by omega)
      have hhi : hi ≤ n + 1 := chainBound_le_n (Nat.succ_pos n) c (s.val + 1) (by omega)
      chainToMTree m (hi - lo)
        ⟨fun r => ⟨restrictPart (c.1 r).1 lo (hi - lo) (by omega),
          restrictPart_isNoncrossing (c.1 r).2 lo (hi - lo) (by omega)⟩,
         fun r₁ r₂ hr => restrictPart_mono (c.2 hr) lo (hi - lo) (by omega)⟩
termination_by n => n
decreasing_by
  omega

lemma chainToMTree_off (m : ℕ) (n : ℕ) (c : NCChain m (n + 1)) :
    ∀ s : ℕ, s ≤ m + 1 →
      (∀ k < n + 1, ∀ c' : NCChain m k, (chainToMTree m k c').points = k) →
      mtreeOff (fun u : Fin (m + 1) =>
        let lo := chainBound (Nat.succ_pos n) c u.val
        let hi := chainBound (Nat.succ_pos n) c (u.val + 1)
        have hlo : 1 ≤ lo := chainBound_pos (Nat.succ_pos n) c u.val (by omega)
        have hle : lo ≤ hi := chainBound_mono (Nat.succ_pos n) c u.val (u.val + 1) (by omega) (by omega)
        have hhi : hi ≤ n + 1 := chainBound_le_n (Nat.succ_pos n) c (u.val + 1) (by omega)
        chainToMTree m (hi - lo)
          ⟨fun r => ⟨restrictPart (c.1 r).1 lo (hi - lo) (by omega),
            restrictPart_isNoncrossing (c.1 r).2 lo (hi - lo) (by omega)⟩,
           fun r₁ r₂ hr => restrictPart_mono (c.2 hr) lo (hi - lo) (by omega)⟩) s =
        chainBound (Nat.succ_pos n) c s := by
  intro s
  induction s with
  | zero => intro _ _; rw [mtreeOff_zero, chainBound_zero]
  | succ s ih =>
    intro hs hpts
    have h1 := mtreeOff_succ (fun u : Fin (m + 1) =>
      let lo := chainBound (Nat.succ_pos n) c u.val
      let hi := chainBound (Nat.succ_pos n) c (u.val + 1)
      have hlo : 1 ≤ lo := by
        rw [← chainBound_zero (Nat.succ_pos n) c]
        exact chainBound_mono (Nat.succ_pos n) c 0 u.val (Nat.zero_le _) (by omega)
      have hle : lo ≤ hi := chainBound_mono (Nat.succ_pos n) c u.val (u.val + 1) (by omega) (by omega)
      have hhi : hi ≤ n + 1 := chainBound_le_n (Nat.succ_pos n) c (u.val + 1) (by omega)
      chainToMTree m (hi - lo)
        ⟨fun r => ⟨restrictPart (c.1 r).1 lo (hi - lo) (by omega),
          restrictPart_isNoncrossing (c.1 r).2 lo (hi - lo) (by omega)⟩,
         fun r₁ r₂ hr => restrictPart_mono (c.2 hr) lo (hi - lo) (by omega)⟩) ⟨s, by omega⟩
    dsimp at h1
    rw [h1, ih (by omega) hpts]
    have hlo : 1 ≤ chainBound (Nat.succ_pos n) c s := chainBound_pos (Nat.succ_pos n) c s (by omega)
    have hle := chainBound_mono (Nat.succ_pos n) c s (s + 1) (by omega) (by omega)
    have hhi := chainBound_le_n (Nat.succ_pos n) c (s + 1) (by omega)
    rw [hpts (chainBound (Nat.succ_pos n) c (s + 1) - chainBound (Nat.succ_pos n) c s) (by omega)]
    omega

lemma chainToMTree_points (m : ℕ) : ∀ (n : ℕ) (c : NCChain m n), (chainToMTree m n c).points = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => intro c; simp [chainToMTree, MTree.points]
    | succ n =>
      intro c
      rw [chainToMTree, ← mtreeOff_last]
      rw [chainToMTree_off m n c (m + 1) le_rfl ih, chainBound_last]

lemma mtreeToChain_chainToMTree (m : ℕ) :
    ∀ (n : ℕ) (c : NCChain m n) (r : Fin m) (i j : Fin n),
      mtreeBlockMin (chainToMTree m n c) r (i.cast (chainToMTree_points m n c).symm) =
        mtreeBlockMin (chainToMTree m n c) r (j.cast (chainToMTree_points m n c).symm) ↔
        (c.1 r).1.part i = (c.1 r).1.part j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => intro _ _ i _; exact Fin.elim0 i
    | succ n =>
      intro c r i j
      let kids : Fin (m + 1) → MTree m := fun s =>
        let lo := chainBound (Nat.succ_pos n) c s.val
        let hi := chainBound (Nat.succ_pos n) c (s.val + 1)
        have hlo : 1 ≤ lo := chainBound_pos (Nat.succ_pos n) c s.val (by omega)
        have hle : lo ≤ hi := chainBound_mono (Nat.succ_pos n) c s.val (s.val + 1) (by omega) (by omega)
        have hhi : hi ≤ n + 1 := chainBound_le_n (Nat.succ_pos n) c (s.val + 1) (by omega)
        chainToMTree m (hi - lo)
          ⟨fun r' => ⟨restrictPart (c.1 r').1 lo (hi - lo) (by omega),
            restrictPart_isNoncrossing (c.1 r').2 lo (hi - lo) (by omega)⟩,
           fun r₁ r₂ hr => restrictPart_mono (c.2 hr) lo (hi - lo) (by omega)⟩
      have hnode : chainToMTree m (n + 1) c = MTree.node kids := by rw [chainToMTree]
      have hoff : ∀ s : ℕ, s ≤ m + 1 → mtreeOff kids s = chainBound (Nat.succ_pos n) c s :=
        fun s hs => chainToMTree_off m n c s hs (fun k _ c' => chainToMTree_points m k c')
      have hpts : (MTree.node kids).points = n + 1 := by
        rw [← mtreeOff_last, hoff (m + 1) le_rfl, chainBound_last]
      have hcast : ∀ (d : MTree m) (hd : d = MTree.node kids) (hdp : d.points = n + 1) (x : Fin (n + 1)),
          mtreeBlockMin d r (x.cast hdp.symm) = mtreeBlockMin (MTree.node kids) r (x.cast hpts.symm) := by
        rintro _ rfl hdp x; rfl
      rw [hcast _ hnode (chainToMTree_points m (n + 1) c) i,
          hcast _ hnode (chainToMTree_points m (n + 1) c) j]
      have hkid_pts : ∀ s : Fin (m + 1),
          (kids s).points = chainBound (Nat.succ_pos n) c (s.val + 1) - chainBound (Nat.succ_pos n) c s.val :=
        fun s => chainToMTree_points m _ _
      have hbound_mem : ∀ (s : ℕ) (_hs1 : 1 ≤ s) (_hsm : s ≤ m)
          (h : chainBound (Nat.succ_pos n) c s < n + 1),
          (c.1 ⟨m - s, by omega⟩).1.part ⟨chainBound (Nat.succ_pos n) c s, h⟩ =
            (c.1 ⟨m - s, by omega⟩).1.part ⟨0, Nat.succ_pos n⟩ := by
        intro s hs1 hsm hlt
        have hcb : chainBound (Nat.succ_pos n) c s = nextInZeroBlock (Nat.succ_pos n) (c.1 ⟨m - s, by omega⟩).1 := by
          simp [chainBound, show s ≠ 0 by omega, hsm]
        have hlt' : nextInZeroBlock (Nat.succ_pos n) (c.1 ⟨m - s, by omega⟩).1 < n + 1 := hcb ▸ hlt
        have hmem := nextInZeroBlock_mem (Nat.succ_pos n) (c.1 ⟨m - s, by omega⟩).1 hlt'
        convert hmem using 2
        exact Fin.ext hcb
      have hzero : ∀ x : Fin (n + 1),
          mtreeBlockMin (MTree.node kids) r (x.cast hpts.symm) = 0 ↔
            (c.1 r).1.part x = (c.1 r).1.part ⟨0, Nat.succ_pos n⟩ := by
        intro x
        by_cases hx0 : x.val = 0
        · have hx : x = ⟨0, Nat.succ_pos n⟩ := Fin.ext hx0
          simp [mtreeBlockMin, hx0, hx]
        · have hxpos : 0 < (x.cast hpts.symm).val := by rw [Fin.val_cast]; omega
          rw [mtreeBlockMin_eq_zero_iff kids r (x.cast hpts.symm) hxpos]
          set s := mtreeFindKid kids (x.cast hpts.symm).val hxpos (x.cast hpts.symm).isLt
          have hs : mtreeOff kids s.val ≤ x.val ∧ x.val < mtreeOff kids (s.val + 1) :=
            mtreeFindKid_spec kids (x.cast hpts.symm).val hxpos (x.cast hpts.symm).isLt
          have hlo_eq : mtreeOff kids s.val = chainBound (Nat.succ_pos n) c s.val := hoff s.val (by omega)
          have hhi_eq : mtreeOff kids (s.val + 1) = chainBound (Nat.succ_pos n) c (s.val + 1) := hoff (s.val + 1) (by omega)
          have hlo_le : chainBound (Nat.succ_pos n) c s.val ≤ x.val := by rw [← hlo_eq]; exact hs.1
          have hx_lt : x.val < chainBound (Nat.succ_pos n) c (s.val + 1) := by rw [← hhi_eq]; exact hs.2
          have hcb_r : chainBound (Nat.succ_pos n) c (m - r.val) = nextInZeroBlock (Nat.succ_pos n) (c.1 r).1 := by
            have hne : m - r.val ≠ 0 := by omega
            have hle : m - r.val ≤ m := by omega
            simp only [chainBound, hne, ↓reduceDIte, hle]
            have hmr_fin : (⟨m - (m - r.val), by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
            rw [hmr_fin]
          have hlo1 := chainBound_pos (Nat.succ_pos n) c s.val (by omega)
          have hhi1 := chainBound_le_n (Nat.succ_pos n) c (s.val + 1) (by omega)
          have hlo_le_hi := chainBound_mono (Nat.succ_pos n) c s.val (s.val + 1) (by omega) (by omega)
          have hlen_lt : chainBound (Nat.succ_pos n) c (s.val + 1) - chainBound (Nat.succ_pos n) c s.val < n + 1 := by omega
          constructor
          · rintro ⟨hmr, hloc⟩
            have hlo_lt : chainBound (Nat.succ_pos n) c s.val < n + 1 := lt_of_le_of_lt hlo_le x.isLt
            have hkid_pos : 0 < (kids s).points := by rw [hkid_pts]; omega
            let u0 : Fin (kids s).points := ⟨0, hkid_pos⟩
            have hu0_z : mtreeBlockMin (kids s) r u0 = 0 := mtreeBlockMin_zero_of_pos (kids s) r hkid_pos
            have ihs := ih _ hlen_lt
              ⟨fun r' => ⟨restrictPart (c.1 r').1 (chainBound (Nat.succ_pos n) c s.val)
                  (chainBound (Nat.succ_pos n) c (s.val + 1) - chainBound (Nat.succ_pos n) c s.val) (by omega),
                restrictPart_isNoncrossing (c.1 r').2 _ _ (by omega)⟩,
               fun r₁ r₂ hr => restrictPart_mono (c.2 hr) _ _ (by omega)⟩
              r ⟨x.val - chainBound (Nat.succ_pos n) c s.val, by omega⟩ ⟨0, by omega⟩
            have heq_loc : mtreeBlockMin (kids s) r ((⟨x.val - chainBound (Nat.succ_pos n) c s.val, by omega⟩ : Fin _).cast (hkid_pts s).symm) =
                mtreeBlockMin (kids s) r ((⟨0, by omega⟩ : Fin _).cast (hkid_pts s).symm) := by
              have hu0_cast : (⟨0, by omega⟩ : Fin _).cast (hkid_pts s).symm = u0 := Fin.ext rfl
              rw [hu0_cast, hu0_z]
              have hidx : ((⟨x.val - chainBound (Nat.succ_pos n) c s.val, by omega⟩ : Fin _).cast (hkid_pts s).symm) =
                  ⟨(x.cast hpts.symm).val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids (x.cast hpts.symm).val hxpos (x.cast hpts.symm).isLt⟩ :=
                Fin.ext (by simp [hlo_eq])
              rw [hidx]
              exact hloc
            have hpart_loc := ihs.1 heq_loc
            simp only [restrictPart_part_eq] at hpart_loc
            have hxe : (⟨chainBound (Nat.succ_pos n) c s.val + (x.val - chainBound (Nat.succ_pos n) c s.val), by omega⟩ : Fin (n + 1)) = x :=
              Fin.ext (by dsimp; omega)
            have hbe : (⟨chainBound (Nat.succ_pos n) c s.val + 0, by omega⟩ : Fin (n + 1)) =
                ⟨chainBound (Nat.succ_pos n) c s.val, hlo_lt⟩ := Fin.ext (by simp)
            rw [hxe, hbe] at hpart_loc
            rw [hpart_loc]
            have hs1 : 1 ≤ s.val := by omega
            have hsm : s.val ≤ m := by omega
            have hbm := hbound_mem s.val hs1 hsm hlo_lt
            exact (le_iff_part _ _).1 (c.2 (show (⟨m - s.val, by omega⟩ : Fin m) ≤ r by change m - s.val ≤ r.val; omega)) _ _ hbm
          · intro hxpart
            have hmr : m - r.val ≤ s.val := by
              by_contra hlt_s
              have hx_lt_b : x.val < nextInZeroBlock (Nat.succ_pos n) (c.1 r).1 := by
                rw [← hcb_r]
                exact lt_of_lt_of_le hx_lt (chainBound_mono (Nat.succ_pos n) c (s.val + 1) (m - r.val) (by omega) (by omega))
              exact nextInZeroBlock_min (Nat.succ_pos n) (c.1 r).1 x (by omega) hx_lt_b hxpart
            refine ⟨hmr, ?_⟩
            have hlo_lt : chainBound (Nat.succ_pos n) c s.val < n + 1 := lt_of_le_of_lt hlo_le x.isLt
            have hkid_pos : 0 < (kids s).points := by rw [hkid_pts]; omega
            let u0 : Fin (kids s).points := ⟨0, hkid_pos⟩
            have hu0_z : mtreeBlockMin (kids s) r u0 = 0 := mtreeBlockMin_zero_of_pos (kids s) r hkid_pos
            have ihs := ih _ hlen_lt
              ⟨fun r' => ⟨restrictPart (c.1 r').1 (chainBound (Nat.succ_pos n) c s.val)
                  (chainBound (Nat.succ_pos n) c (s.val + 1) - chainBound (Nat.succ_pos n) c s.val) (by omega),
                restrictPart_isNoncrossing (c.1 r').2 _ _ (by omega)⟩,
               fun r₁ r₂ hr => restrictPart_mono (c.2 hr) _ _ (by omega)⟩
              r ⟨x.val - chainBound (Nat.succ_pos n) c s.val, by omega⟩ ⟨0, by omega⟩
            have hbm : (c.1 r).1.part ⟨chainBound (Nat.succ_pos n) c s.val, hlo_lt⟩ = (c.1 r).1.part ⟨0, Nat.succ_pos n⟩ :=
              (le_iff_part _ _).1 (c.2 (show (⟨m - s.val, by omega⟩ : Fin m) ≤ r by change m - s.val ≤ r.val; omega)) _ _
                (hbound_mem s.val (by omega) (by omega) hlo_lt)
            have hpart_loc : (c.1 r).1.part ⟨chainBound (Nat.succ_pos n) c s.val + (x.val - chainBound (Nat.succ_pos n) c s.val), by omega⟩ =
                (c.1 r).1.part ⟨chainBound (Nat.succ_pos n) c s.val + 0, by omega⟩ := by
              have hxe : (⟨chainBound (Nat.succ_pos n) c s.val + (x.val - chainBound (Nat.succ_pos n) c s.val), by omega⟩ : Fin (n + 1)) = x :=
                Fin.ext (by dsimp; omega)
              have hbe : (⟨chainBound (Nat.succ_pos n) c s.val + 0, by omega⟩ : Fin (n + 1)) =
                  ⟨chainBound (Nat.succ_pos n) c s.val, hlo_lt⟩ := Fin.ext (by simp)
              rw [hxe, hbe, hxpart, hbm]
            have hloc := ihs.2 (by simp only [restrictPart_part_eq]; exact hpart_loc)
            have hu0_cast : (⟨0, by omega⟩ : Fin _).cast (hkid_pts s).symm = u0 := Fin.ext rfl
            rw [hu0_cast, hu0_z] at hloc
            have hidx : (⟨(x.cast hpts.symm).val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids (x.cast hpts.symm).val hxpos (x.cast hpts.symm).isLt⟩ : Fin (kids s).points) =
                (⟨x.val - chainBound (Nat.succ_pos n) c s.val, by omega⟩ : Fin _).cast (hkid_pts s).symm :=
              Fin.ext (by simp [hlo_eq])
            rw [hidx]
            exact hloc
      -- Now prove the main iff for i and j!
      by_cases hi0 : mtreeBlockMin (MTree.node kids) r (i.cast hpts.symm) = 0
      · rw [hi0, eq_comm, hzero j, (hzero i).1 hi0, eq_comm]
      · by_cases hj0 : mtreeBlockMin (MTree.node kids) r (j.cast hpts.symm) = 0
        · rw [hj0, hzero i, (hzero j).1 hj0]
        · have hipos : 0 < (i.cast hpts.symm).val := by
            by_contra h; have hz : (i.cast hpts.symm).val = 0 := by omega
            have h0' : mtreeBlockMin (MTree.node kids) r (i.cast hpts.symm) = 0 := by
              simp only [mtreeBlockMin, hz, ↓reduceDIte]
            exact hi0 h0'
          have hjpos : 0 < (j.cast hpts.symm).val := by
            by_contra h; have hz : (j.cast hpts.symm).val = 0 := by omega
            have h0' : mtreeBlockMin (MTree.node kids) r (j.cast hpts.symm) = 0 := by
              simp only [mtreeBlockMin, hz, ↓reduceDIte]
            exact hj0 h0'
          set si := mtreeFindKid kids (i.cast hpts.symm).val hipos (i.cast hpts.symm).isLt
          set sj := mtreeFindKid kids (j.cast hpts.symm).val hjpos (j.cast hpts.symm).isLt
          have hsi : mtreeOff kids si.val ≤ i.val ∧ i.val < mtreeOff kids (si.val + 1) :=
            mtreeFindKid_spec kids (i.cast hpts.symm).val hipos (i.cast hpts.symm).isLt
          have hsj : mtreeOff kids sj.val ≤ j.val ∧ j.val < mtreeOff kids (sj.val + 1) :=
            mtreeFindKid_spec kids (j.cast hpts.symm).val hjpos (j.cast hpts.symm).isLt
          have hir : mtreeOff kids si.val ≤ mtreeBlockMin (MTree.node kids) r (i.cast hpts.symm) ∧
              mtreeBlockMin (MTree.node kids) r (i.cast hpts.symm) < mtreeOff kids (si.val + 1) :=
            (mtreeBlockMin_pos_range kids r (i.cast hpts.symm) hipos).resolve_left hi0
          have hjr : mtreeOff kids sj.val ≤ mtreeBlockMin (MTree.node kids) r (j.cast hpts.symm) ∧
              mtreeBlockMin (MTree.node kids) r (j.cast hpts.symm) < mtreeOff kids (sj.val + 1) :=
            (mtreeBlockMin_pos_range kids r (j.cast hpts.symm) hjpos).resolve_left hj0
          by_cases hseq : si = sj
          · -- Same kid si!
            have hlo_eq : mtreeOff kids si.val = chainBound (Nat.succ_pos n) c si.val := hoff si.val (by omega)
            have hhi_eq : mtreeOff kids (si.val + 1) = chainBound (Nat.succ_pos n) c (si.val + 1) := hoff (si.val + 1) (by omega)
            have hlo_i : chainBound (Nat.succ_pos n) c si.val ≤ i.val := by rw [← hlo_eq]; exact hsi.1
            have hi_lt : i.val < chainBound (Nat.succ_pos n) c (si.val + 1) := by rw [← hhi_eq]; exact hsi.2
            have hlo_j : chainBound (Nat.succ_pos n) c si.val ≤ j.val := by rw [← hlo_eq, hseq]; exact hsj.1
            have hj_lt : j.val < chainBound (Nat.succ_pos n) c (si.val + 1) := by rw [← hhi_eq, hseq]; exact hsj.2
            have hlo1 := chainBound_pos (Nat.succ_pos n) c si.val (by omega)
            have hhi1 := chainBound_le_n (Nat.succ_pos n) c (si.val + 1) (by omega)
            have hlo_le_hi := chainBound_mono (Nat.succ_pos n) c si.val (si.val + 1) (by omega) (by omega)
            have hlen_lt : chainBound (Nat.succ_pos n) c (si.val + 1) - chainBound (Nat.succ_pos n) c si.val < n + 1 := by omega
            have ihs := ih _ hlen_lt
              ⟨fun r' => ⟨restrictPart (c.1 r').1 (chainBound (Nat.succ_pos n) c si.val)
                  (chainBound (Nat.succ_pos n) c (si.val + 1) - chainBound (Nat.succ_pos n) c si.val) (by omega),
                restrictPart_isNoncrossing (c.1 r').2 _ _ (by omega)⟩,
               fun r₁ r₂ hr => restrictPart_mono (c.2 hr) _ _ (by omega)⟩
              r ⟨i.val - chainBound (Nat.succ_pos n) c si.val, by omega⟩
              ⟨j.val - chainBound (Nat.succ_pos n) c si.val, by omega⟩
            simp only [restrictPart_part_eq] at ihs
            have hix : (⟨chainBound (Nat.succ_pos n) c si.val + (i.val - chainBound (Nat.succ_pos n) c si.val), by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by dsimp; omega)
            have hjx : (⟨chainBound (Nat.succ_pos n) c si.val + (j.val - chainBound (Nat.succ_pos n) c si.val), by omega⟩ : Fin (n + 1)) = j :=
              Fin.ext (by dsimp; omega)
            rw [hix, hjx] at ihs
            rw [← ihs]
            let ui : Fin (kids si).points := (⟨i.val - chainBound (Nat.succ_pos n) c si.val, by omega⟩ : Fin _).cast (hkid_pts si).symm
            let uj : Fin (kids si).points := (⟨j.val - chainBound (Nat.succ_pos n) c si.val, by omega⟩ : Fin _).cast (hkid_pts si).symm
            have hni := mtreeBlockMin_at_eq kids r (i.cast hpts.symm) si ui (by dsimp [ui]; rw [hlo_eq]; omega)
            have hnj := mtreeBlockMin_at_eq kids r (j.cast hpts.symm) si uj (by dsimp [uj]; rw [hlo_eq]; omega)
            split_ifs at hni with hc1
            · exact absurd hni hi0
            split_ifs at hnj with hc2
            · exact absurd hnj hj0
            rw [hni, hnj]
            change mtreeOff kids si.val + mtreeBlockMin (kids si) r ui = mtreeOff kids si.val + mtreeBlockMin (kids si) r uj ↔ _
            exact Nat.add_left_cancel_iff
          · -- Different kids si ≠ sj! Both sides are FALSE!
            have hne_lhs : mtreeBlockMin (MTree.node kids) r (i.cast hpts.symm) ≠
                mtreeBlockMin (MTree.node kids) r (j.cast hpts.symm) := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hseq) with hlt | hgt
              · have := mtreeOff_mono kids (show si.val + 1 ≤ sj.val by omega); omega
              · have := mtreeOff_mono kids (show sj.val + 1 ≤ si.val by omega); omega
            have hne_rhs : (c.1 r).1.part i ≠ (c.1 r).1.part j := by
              have hsep : ∀ (a b : Fin (n + 1)) (sa sb : Fin (m + 1)),
                  sa.val < sb.val →
                  chainBound (Nat.succ_pos n) c sa.val ≤ a.val →
                  a.val < chainBound (Nat.succ_pos n) c (sa.val + 1) →
                  chainBound (Nat.succ_pos n) c sb.val ≤ b.val →
                  (c.1 r).1.part a ≠ (c.1 r).1.part ⟨0, Nat.succ_pos n⟩ →
                  (c.1 r).1.part a ≠ (c.1 r).1.part b := by
                intro a b sa sb hlt ha1 ha2 hb1 ha_ne hab
                have ha0 : 0 < a.val := by
                  have hlo1 := chainBound_pos (Nat.succ_pos n) c sa.val (by omega)
                  omega
                have hbd_le : chainBound (Nat.succ_pos n) c (sa.val + 1) ≤ b.val :=
                  le_trans (chainBound_mono (Nat.succ_pos n) c (sa.val + 1) sb.val (by omega) (by omega)) hb1
                have hbd_lt : chainBound (Nat.succ_pos n) c (sa.val + 1) < n + 1 := lt_of_le_of_lt hbd_le b.isLt
                have hcb_eq : chainBound (Nat.succ_pos n) c (sa.val + 1) =
                    nextInZeroBlock (Nat.succ_pos n) (c.1 ⟨m - (sa.val + 1), by omega⟩).1 := by
                  simp [chainBound, show sa.val + 1 ≤ m by omega]
                by_cases hmr : m - r.val ≤ sa.val
                · -- sa + 1 > m - r, so m - (sa + 1) < r, hence c (m - (sa + 1)) ≤ c r!
                  have hbm : (c.1 r).1.part ⟨chainBound (Nat.succ_pos n) c (sa.val + 1), hbd_lt⟩ =
                      (c.1 r).1.part ⟨0, Nat.succ_pos n⟩ :=
                    (le_iff_part _ _).1 (c.2 (show (⟨m - (sa.val + 1), by omega⟩ : Fin m) ≤ r by
                      change m - (sa.val + 1) ≤ r.val; omega)) _ _
                      (hbound_mem (sa.val + 1) (by omega) (by omega) hbd_lt)
                  by_cases hbeq : chainBound (Nat.succ_pos n) c (sa.val + 1) = b.val
                  · have hbf : b = ⟨chainBound (Nat.succ_pos n) c (sa.val + 1), hbd_lt⟩ := Fin.ext hbeq.symm
                    rw [hbf, hbm] at hab
                    exact ha_ne hab
                  · have hcross := (isNoncrossing_iff_part (c.1 r).1).1 (c.1 r).2
                      ⟨0, Nat.succ_pos n⟩ a ⟨chainBound (Nat.succ_pos n) c (sa.val + 1), hbd_lt⟩ b
                      (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) hbm.symm hab
                    exact ha_ne hcross.symm
                · -- sa < m - r, so r ≤ m - (sa + 1), hence c r ≤ c (m - (sa + 1))!
                  have hab' := (le_iff_part _ _).1 (c.2 (show r ≤ ⟨m - (sa.val + 1), by omega⟩ by
                    change r.val ≤ m - (sa.val + 1); omega)) a b hab
                  exact noncrossing_interval_sep (Nat.succ_pos n) (c.1 ⟨m - (sa.val + 1), by omega⟩).2
                    a b ha0 (hcb_eq ▸ ha2) (hcb_eq ▸ hbd_le) hab'
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hseq) with hlt | hgt
              · exact hsep i j si sj hlt
                  (by rw [← hoff si.val (by omega)]; exact hsi.1)
                  (by rw [← hoff (si.val + 1) (by omega)]; exact hsi.2)
                  (by rw [← hoff sj.val (by omega)]; exact hsj.1)
                  (fun h => hi0 ((hzero i).2 h))
              · exact fun h => hsep j i sj si hgt
                  (by rw [← hoff sj.val (by omega)]; exact hsj.1)
                  (by rw [← hoff (sj.val + 1) (by omega)]; exact hsj.2)
                  (by rw [← hoff si.val (by omega)]; exact hsi.1)
                  (fun h' => hj0 ((hzero j).2 h')) h.symm
            exact iff_of_false hne_lhs hne_rhs

/- Section 6: Connecting DivisibleNC, MTree, and decomposeLevel -/

def castPart {a b : ℕ} (h : a = b) (π : Finpartition (Finset.univ : Finset (Fin a))) :
    Finpartition (Finset.univ : Finset (Fin b)) := by
  subst h; exact π

lemma castPart_part_eq {a b : ℕ} (h : a = b) (π : Finpartition (Finset.univ : Finset (Fin a)))
    (x y : Fin b) :
    (castPart h π).part x = (castPart h π).part y ↔
      π.part (x.cast h.symm) = π.part (y.cast h.symm) := by
  subst h; rfl

lemma castPart_isNoncrossing {a b : ℕ} (h : a = b)
    {π : Finpartition (Finset.univ : Finset (Fin a))} (hnc : IsNoncrossing π) :
    IsNoncrossing (castPart h π) := by
  subst h; exact hnc

lemma castPart_profile {a b : ℕ} (h : a = b) (π : Finpartition (Finset.univ : Finset (Fin a))) :
    blockProfile (castPart h π) = blockProfile π := by
  subst h; rfl

lemma castPart_divisible {m a b : ℕ} (h : a = b)
    {π : Finpartition (Finset.univ : Finset (Fin a))}
    (hdiv : ∀ B ∈ π.parts, m ∣ B.card) :
    ∀ B ∈ (castPart h π).parts, m ∣ B.card := by
  subst h; exact hdiv

noncomputable def divOfMTree {m : ℕ} (d : MTree m) : DivisibleNC m d.points :=
  ⟨⟨castPart (expand_points d) (treeToNC (expand d)).1,
    castPart_isNoncrossing (expand_points d) (treeToNC (expand d)).2⟩,
   castPart_divisible (expand_points d) (fun B hB => by
     have hmem : B.card ∈ blockProfile (treeToNC (expand d)).1 :=
       Multiset.mem_map.2 ⟨B, hB, rfl⟩
     rw [treeToNC_profile] at hmem
     simpa using expand_profile_dvd d 0 B.card hmem)⟩

lemma divOfMTree_part_eq {m : ℕ} (d : MTree m) (x y : Fin (m * d.points)) :
    (divOfMTree d).1.1.part x = (divOfMTree d).1.1.part y ↔
      treeBlockMin (expand d) (x.cast (expand_points d).symm) =
        treeBlockMin (expand d) (y.cast (expand_points d).symm) := by
  change (castPart (expand_points d) (treeToNC (expand d)).1).part x =
    (castPart (expand_points d) (treeToNC (expand d)).1).part y ↔ _
  rw [castPart_part_eq, treeToNC_part_eq]

lemma divOfMTree_surj {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) :
    ∃ (d : MTree m) (hd : d.points = n),
      castPart (by rw [hd]) (divOfMTree d).1.1 = τ.1.1 := by
  let t := ncToTree (m * n) τ.1
  have htp : t.points = m * n := ncToTree_points (m * n) τ.1
  have htree_eq : castPart htp (treeToNC t).1 = τ.1.1 := by
    rw [ext_iff_part]
    intro x y
    rw [castPart_part_eq, treeToNC_part_eq]
    exact treeToNC_ncToTree (m * n) τ.1 x y
  have ht_dvd : ∀ p ∈ t.profile (m * 0), m ∣ p := by
    intro p hp
    rw [Nat.mul_zero, ← treeToNC_profile, ← castPart_profile htp, htree_eq] at hp
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hp
    exact τ.2 B hB
  let d := contract m hm t
  have hexp : expand d = t := expand_contract hm t 0 ht_dvd
  have hd : d.points = n := by
    have h1 := expand_points d
    rw [hexp, htp] at h1
    exact Nat.eq_of_mul_eq_mul_left hm h1.symm
  refine ⟨d, hd, ?_⟩
  rw [ext_iff_part]
  intro x y
  rw [castPart_part_eq, divOfMTree_part_eq]
  have hsame : ∀ (t₁ t₂ : Tree) (ht : t₁ = t₂) (h1 : t₁.points = m * n) (h2 : t₂.points = m * n)
      (u : Fin (m * n)), treeBlockMin t₁ (u.cast h1.symm) = treeBlockMin t₂ (u.cast h2.symm) := by
    rintro _ _ rfl _ _ _; rfl
  have hx : treeBlockMin (expand d) ((x.cast (by rw [hd])).cast (expand_points d).symm) =
      treeBlockMin t (x.cast htp.symm) := hsame (expand d) t hexp (by rw [expand_points, hd]) htp x
  have hy : treeBlockMin (expand d) ((y.cast (by rw [hd])).cast (expand_points d).symm) =
      treeBlockMin t (y.cast htp.symm) := hsame (expand d) t hexp (by rw [expand_points, hd]) htp y
  rw [hx, hy]
  exact treeToNC_ncToTree (m * n) τ.1 x y

lemma strictMono_eq_of_range_eq {n N : ℕ} {f g : Fin n → Fin N}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) :
    ∀ i : Fin n, f i = g i := by
  intro i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    have hmem : ∀ a b : Fin n, f a = g b → a = b → f a = g a := fun _ _ h1 h2 => h2 ▸ h1
    -- Show f i ≤ g i and g i ≤ f i
    have hle : f i ≤ g i := by
      obtain ⟨j, hj⟩ := (Set.ext_iff.1 hr (g i)).2 ⟨i, rfl⟩
      by_cases hji : j < i
      · have := ih j.val (by omega) j rfl
        have : g j = g i := this.symm.trans hj
        exact absurd (hg.injective this) (ne_of_lt hji)
      · exact hj ▸ hf.monotone (le_of_not_gt hji)
    have hge : g i ≤ f i := by
      obtain ⟨j, hj⟩ := (Set.ext_iff.1 hr (f i)).1 ⟨i, rfl⟩
      by_cases hji : j < i
      · have := ih j.val (by omega) j rfl
        have : f j = f i := this.trans hj
        exact absurd (hf.injective this) (ne_of_lt hji)
      · exact hj ▸ hg.monotone (le_of_not_gt hji)
    exact le_antisymm hle hge

lemma strictMono_eq_orderEmbOfFin {n N : ℕ} (S : Finset (Fin N)) (hcard : S.card = n)
    (F : Fin n → Fin N) (hF : StrictMono F) (hmem : ∀ i, F i ∈ S) :
    ∀ i : Fin n, F i = S.orderEmbOfFin hcard i := by
  have himg : Finset.univ.image F = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hmem i
    · rw [Finset.card_image_of_injective _ hF.injective, Finset.card_univ, Fintype.card_fin, hcard]
  have hr : Set.range F = Set.range (S.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin, ← himg]
    ext x; simp
  exact strictMono_eq_of_range_eq hF (S.orderEmbOfFin hcard).strictMono hr

/- Section 6b: chainLinks offsets and block-min characterization -/

def clOff {m : ℕ} (f : Fin (m + 1) → Tree) (k s : ℕ) : ℕ :=
  s + ∑ u : Fin (m + 1) with m - k ≤ u.val ∧ u.val < m - k + s, (f u).points

lemma clOff_zero {m : ℕ} (f : Fin (m + 1) → Tree) (k : ℕ) : clOff f k 0 = 0 := by
  simp [clOff]

lemma clOff_succ {m : ℕ} (f : Fin (m + 1) → Tree) (k s : ℕ) (hk : k ≤ m) (hs : s < k) :
    clOff f k (s + 1) = clOff f k s + 1 + (f ⟨m - k + s, by omega⟩).points := by
  simp only [clOff]
  have hset : Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + (s + 1)) =
      insert ⟨m - k + s, by omega⟩
        (Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + s)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnm : (⟨m - k + s, by omega⟩ : Fin (m + 1)) ∉
      Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + s) := by simp
  rw [hset, Finset.sum_insert hnm]
  omega

lemma clOff_mono {m : ℕ} (f : Fin (m + 1) → Tree) (k : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    clOff f k s₁ ≤ clOff f k s₂ := by
  simp only [clOff]
  have hsub : Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + s₁) ⊆
      Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + s₂) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    omega
  have := Finset.sum_le_sum_of_subset (f := fun u : Fin (m + 1) => (f u).points) hsub
  omega

lemma clOff_end {m : ℕ} (f : Fin (m + 1) → Tree) (k : ℕ) (hk : k ≤ m) :
    clOff f k k + (f ⟨m, Nat.lt_succ_self m⟩).points = (chainLinks f k hk).points := by
  rw [chainLinks_points, clOff]
  have hset : Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + k) =
      Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hset]
  omega

lemma clOff_step {m : ℕ} (f : Fin (m + 1) → Tree) (k s : ℕ) (hk : k + 1 ≤ m) :
    clOff f (k + 1) (s + 1) = 1 + (f ⟨m - 1 - k, by omega⟩).points + clOff f k s := by
  simp only [clOff]
  have hset : Finset.univ.filter (fun u : Fin (m + 1) => m - (k + 1) ≤ u.val ∧ u.val < m - (k + 1) + (s + 1)) =
      insert ⟨m - 1 - k, by omega⟩
        (Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + s)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnm : (⟨m - 1 - k, by omega⟩ : Fin (m + 1)) ∉
      Finset.univ.filter (fun u : Fin (m + 1) => m - k ≤ u.val ∧ u.val < m - k + s) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hset, Finset.sum_insert hnm]
  omega

lemma treeBlockMin_chainLinks_link {m : ℕ} (f : Fin (m + 1) → Tree) :
    ∀ (k : ℕ) (hk : k ≤ m) (s : ℕ) (hs : s < k) (hlt : clOff f k s < (chainLinks f k hk).points),
      treeBlockMin (chainLinks f k hk) ⟨clOff f k s, hlt⟩ = 0
  | 0, _, _, hs, _ => by omega
  | k + 1, hk, 0, _, hlt => by
    simp only [chainLinks]
    have hz : (⟨clOff f (k + 1) 0, hlt⟩ : Fin (Tree.link _ _).points) = ⟨0, by simp [Tree.points]⟩ :=
      Fin.ext (by simp [clOff_zero])
    rw [hz, treeBlockMin_zero]
  | k + 1, hk, s + 1, hs, hlt => by
    simp only [chainLinks]
    have hstep := clOff_step f k s hk
    have hge : 1 + (f ⟨m - 1 - k, by omega⟩).points ≤ clOff f (k + 1) (s + 1) := by omega
    rw [treeBlockMin_eq_zero_of_pos_link hge]
    have hlt' : clOff f k s < (chainLinks f k (by omega)).points := by
      have h1 := clOff_end f k (by omega)
      have h2 := clOff_mono f k (show s + 1 ≤ k by omega)
      have h3 := clOff_succ f k s (by omega) (by omega)
      omega
    have hidx : (⟨clOff f (k + 1) (s + 1) - 1 - (f ⟨m - 1 - k, by omega⟩).points, by
        have _h := hlt; simp [chainLinks, Tree.points] at _h; omega⟩ : Fin (chainLinks f k (by omega)).points) =
        ⟨clOff f k s, hlt'⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact treeBlockMin_chainLinks_link f k (by omega) s (by omega) hlt'

lemma treeBlockMin_chainLinks_gap {m : ℕ} (f : Fin (m + 1) → Tree) :
    ∀ (k : ℕ) (hk : k ≤ m) (s : ℕ) (hs : s < k)
      (u : Fin (f ⟨m - k + s, by omega⟩).points)
      (hlt : clOff f k s + 1 + u.val < (chainLinks f k hk).points),
      treeBlockMin (chainLinks f k hk) ⟨clOff f k s + 1 + u.val, hlt⟩ =
        clOff f k s + 1 + treeBlockMin (f ⟨m - k + s, by omega⟩) u
  | 0, _, _, hs, _, _ => by omega
  | k + 1, hk, 0, _, u, hlt => by
    simp only [chainLinks]
    have hz : clOff f (k + 1) 0 = 0 := clOff_zero f (k + 1)
    have hidx_eq : (⟨m - (k + 1) + 0, by omega⟩ : Fin (m + 1)) = ⟨m - 1 - k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h0 : clOff f (k + 1) 0 + 1 + u.val ≠ 0 := by omega
    have h1 : clOff f (k + 1) 0 + 1 + u.val - 1 < (f ⟨m - 1 - k, by omega⟩).points := by
      have hu := u.isLt
      have hpeq := congrArg (fun a => (f a).points) hidx_eq
      omega
    simp only [treeBlockMin, h0, ↓reduceDIte, h1]
    have hu_eq : treeBlockMin (f ⟨m - 1 - k, by omega⟩) ⟨clOff f (k + 1) 0 + 1 + u.val - 1, h1⟩ =
        treeBlockMin (f ⟨m - (k + 1) + 0, by omega⟩) u := by
      have : ∀ (a b : Fin (m + 1)), a = b → ∀ (x : Fin (f a).points) (y : Fin (f b).points),
          x.val = y.val → treeBlockMin (f a) x = treeBlockMin (f b) y := by
        rintro _ _ rfl x y hxy; congr 1; exact Fin.ext hxy
      exact this _ _ hidx_eq.symm _ u (by dsimp; omega)
    rw [hu_eq, hz, Nat.zero_add]
  | k + 1, hk, s + 1, hs, u, hlt => by
    simp only [chainLinks]
    have hstep := clOff_step f k s hk
    have h0 : clOff f (k + 1) (s + 1) + 1 + u.val ≠ 0 := by omega
    have h1 : ¬ (clOff f (k + 1) (s + 1) + 1 + u.val - 1 < (f ⟨m - 1 - k, by omega⟩).points) := by omega
    simp only [treeBlockMin, h0, h1, ↓reduceDIte]
    have hidx_eq : (⟨m - (k + 1) + (s + 1), by omega⟩ : Fin (m + 1)) = ⟨m - k + s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hu_lt : u.val < (f ⟨m - k + s, by omega⟩).points := by
      have hu := u.isLt
      have hpeq := congrArg (fun a => (f a).points) hidx_eq
      omega
    have hlt' : clOff f k s + 1 + u.val < (chainLinks f k (by omega)).points := by
      have := hlt; simp only [chainLinks, Tree.points] at this; omega
    have hsub_eq : (⟨clOff f (k + 1) (s + 1) + 1 + u.val - 1 - (f ⟨m - 1 - k, by omega⟩).points, by
        have := hlt; simp only [chainLinks, Tree.points] at this; omega⟩ : Fin (chainLinks f k (by omega)).points) =
        ⟨clOff f k s + 1 + u.val, hlt'⟩ := Fin.ext (by dsimp; omega)
    rw [hsub_eq, treeBlockMin_chainLinks_gap f k (by omega) s (by omega) ⟨u.val, hu_lt⟩ hlt']
    have hne : clOff f k s + 1 + treeBlockMin (f ⟨m - k + s, by omega⟩) ⟨u.val, hu_lt⟩ ≠ 0 := by omega
    rw [if_neg hne]
    have hu_min : treeBlockMin (f ⟨m - k + s, by omega⟩) ⟨u.val, hu_lt⟩ =
        treeBlockMin (f ⟨m - (k + 1) + (s + 1), by omega⟩) u := by
      have : ∀ (a b : Fin (m + 1)), a = b → ∀ (x : Fin (f a).points) (y : Fin (f b).points),
          x.val = y.val → treeBlockMin (f a) x = treeBlockMin (f b) y := by
        rintro _ _ rfl x y hxy; congr 1; exact Fin.ext hxy
      exact this _ _ hidx_eq.symm _ u rfl
    rw [hu_min]
    omega

lemma treeBlockMin_chainLinks_rest {m : ℕ} (f : Fin (m + 1) → Tree) :
    ∀ (k : ℕ) (hk : k ≤ m) (u : Fin (f ⟨m, Nat.lt_succ_self m⟩).points)
      (hlt : clOff f k k + u.val < (chainLinks f k hk).points),
      treeBlockMin (chainLinks f k hk) ⟨clOff f k k + u.val, hlt⟩ =
        if treeBlockMin (f ⟨m, Nat.lt_succ_self m⟩) u = 0 then 0
        else clOff f k k + treeBlockMin (f ⟨m, Nat.lt_succ_self m⟩) u
  | 0, _, u, hlt => by
    simp only [chainLinks, clOff_zero, Nat.zero_add]
    split_ifs with h
    · exact h
    · rfl
  | k + 1, hk, u, hlt => by
    simp only [chainLinks]
    have hstep := clOff_step f k k hk
    have h0 : clOff f (k + 1) (k + 1) + u.val ≠ 0 := by omega
    have h1 : ¬ (clOff f (k + 1) (k + 1) + u.val - 1 < (f ⟨m - 1 - k, by omega⟩).points) := by omega
    simp only [treeBlockMin, h0, h1, ↓reduceDIte]
    have hlt' : clOff f k k + u.val < (chainLinks f k (by omega)).points := by
      have := hlt; simp only [chainLinks, Tree.points] at this; omega
    have hsub_eq : (⟨clOff f (k + 1) (k + 1) + u.val - 1 - (f ⟨m - 1 - k, by omega⟩).points, by
        have := hlt; simp only [chainLinks, Tree.points] at this; omega⟩ : Fin (chainLinks f k (by omega)).points) =
        ⟨clOff f k k + u.val, hlt'⟩ := Fin.ext (by dsimp; omega)
    rw [hsub_eq, treeBlockMin_chainLinks_rest f k (by omega) u hlt']
    split_ifs with h2 h3
    · rfl
    · omega
    · omega
    · omega

lemma clOff_expand {m : ℕ} (kids : Fin (m + 1) → MTree m) (s : ℕ) (hs : s ≤ m) :
    clOff (fun u => expand (kids u)) m s = s + m * (mtreeOff kids s - 1) := by
  simp only [clOff, mtreeOff, Nat.sub_self, Nat.zero_le, true_and, Nat.zero_add, Nat.add_sub_cancel_left]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun u _ => expand_points (kids u))

/- Section 6c: Region decomposition of divOfMTree (.node kids), headEmb, and gapSignature -/

def expandKids {m : ℕ} (kids : Fin (m + 1) → MTree m) : Fin (m + 1) → Tree :=
  fun u => expand (kids u)

lemma divOfMTree_node_offsets {m : ℕ} (kids : Fin (m + 1) → MTree m) :
    (∀ s : ℕ, s < m → clOff (expandKids kids) m s < m * (MTree.node kids).points) ∧
    (∀ (s : ℕ) (_hs : s < m), clOff (expandKids kids) m (s + 1) = clOff (expandKids kids) m s + 1 + m * (kids ⟨s, by omega⟩).points) ∧
    clOff (expandKids kids) m m + m * (kids ⟨m, Nat.lt_succ_self m⟩).points = m * (MTree.node kids).points := by
  have hend := clOff_end (expandKids kids) m le_rfl
  have hexp : (chainLinks (expandKids kids) m le_rfl).points = m * (MTree.node kids).points := expand_points (.node kids)
  have hfm : (expandKids kids ⟨m, Nat.lt_succ_self m⟩).points = m * (kids ⟨m, Nat.lt_succ_self m⟩).points :=
    expand_points (kids ⟨m, Nat.lt_succ_self m⟩)
  refine ⟨fun s hs => ?_, fun s hs => ?_, by omega⟩
  · have h1 := clOff_succ (expandKids kids) m s le_rfl hs
    have h2 := clOff_mono (expandKids kids) m (show s + 1 ≤ m by omega)
    omega
  · have h1 := clOff_succ (expandKids kids) m s le_rfl hs
    simp only [Nat.sub_self, Nat.zero_add, expandKids] at h1 ⊢
    rw [h1, expand_points]

lemma divOfMTree_node_blockMin_link {m : ℕ} (kids : Fin (m + 1) → MTree m)
    (s : ℕ) (hs : s < m) :
    have hlt : clOff (expandKids kids) m s < m * (MTree.node kids).points := (divOfMTree_node_offsets kids).1 s hs
    treeBlockMin (expand (MTree.node kids)) ((⟨clOff (expandKids kids) m s, hlt⟩ : Fin _).cast (expand_points (.node kids)).symm) = 0 := by
  intro hlt
  exact treeBlockMin_chainLinks_link (expandKids kids) m le_rfl s hs _

lemma divOfMTree_node_blockMin_gap {m : ℕ} (kids : Fin (m + 1) → MTree m)
    (s : ℕ) (hs : s < m) (u : Fin (m * (kids ⟨s, by omega⟩).points)) :
    have hlt : clOff (expandKids kids) m s + 1 + u.val < m * (MTree.node kids).points := by
      have h1 := (divOfMTree_node_offsets kids).2.1 s hs
      have h2 := clOff_mono (expandKids kids) m (show s + 1 ≤ m by omega)
      have h3 := (divOfMTree_node_offsets kids).2.2
      have hu := u.isLt
      omega
    treeBlockMin (expand (MTree.node kids)) ((⟨clOff (expandKids kids) m s + 1 + u.val, hlt⟩ : Fin _).cast (expand_points (.node kids)).symm) =
      clOff (expandKids kids) m s + 1 + treeBlockMin (expand (kids ⟨s, by omega⟩)) (u.cast (expand_points _).symm) := by
  intro hlt
  have hcl : (chainLinks (expandKids kids) m le_rfl).points = m * (MTree.node kids).points := expand_points (.node kids)
  have hu' : m * (kids ⟨s, by omega⟩).points = (expandKids kids ⟨m - m + s, by omega⟩).points := by
    have hidx : (⟨m - m + s, by omega⟩ : Fin (m + 1)) = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact (expand_points (kids ⟨s, by omega⟩)).symm
  have hg := treeBlockMin_chainLinks_gap (expandKids kids) m le_rfl s hs (u.cast hu') (hcl.symm ▸ hlt)
  have hEq : treeBlockMin (expand (MTree.node kids)) ((⟨clOff (expandKids kids) m s + 1 + u.val, hlt⟩ : Fin _).cast (expand_points (.node kids)).symm) =
      treeBlockMin (chainLinks (expandKids kids) m le_rfl) ⟨clOff (expandKids kids) m s + 1 + (u.cast hu').val, hcl.symm ▸ hlt⟩ := by
    change treeBlockMin (chainLinks (expandKids kids) m le_rfl) _ = _
    congr 1
  rw [hEq, hg]
  congr 1
  have hidx : (⟨m - m + s, by omega⟩ : Fin (m + 1)) = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
  have hstep : ∀ (a b : Fin (m + 1)), a = b →
      ∀ (x : Fin (expandKids kids a).points) (y : Fin (expandKids kids b).points),
      x.val = y.val → treeBlockMin (expandKids kids a) x = treeBlockMin (expandKids kids b) y := by
    rintro _ _ rfl x y hxy; congr 1; exact Fin.ext hxy
  exact hstep _ _ hidx _ _ rfl

lemma divOfMTree_node_blockMin_rest {m : ℕ} (kids : Fin (m + 1) → MTree m)
    (u : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)) :
    have hlt : clOff (expandKids kids) m m + u.val < m * (MTree.node kids).points := by
      have h3 := (divOfMTree_node_offsets kids).2.2; have hu := u.isLt; omega
    treeBlockMin (expand (MTree.node kids)) ((⟨clOff (expandKids kids) m m + u.val, hlt⟩ : Fin _).cast (expand_points (.node kids)).symm) =
      if treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (expand_points _).symm) = 0 then 0
      else clOff (expandKids kids) m m + treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (expand_points _).symm) := by
  intro hlt
  have hcl : (chainLinks (expandKids kids) m le_rfl).points = m * (MTree.node kids).points := expand_points (.node kids)
  have hEq : treeBlockMin (expand (MTree.node kids)) ((⟨clOff (expandKids kids) m m + u.val, hlt⟩ : Fin _).cast (expand_points (.node kids)).symm) =
      treeBlockMin (chainLinks (expandKids kids) m le_rfl) ⟨clOff (expandKids kids) m m + (u.cast (expand_points _).symm).val, hcl.symm ▸ hlt⟩ := by
    change treeBlockMin (chainLinks (expandKids kids) m le_rfl) _ = _
    congr 1
  rw [hEq]
  exact treeBlockMin_chainLinks_rest (expandKids kids) m le_rfl (u.cast (expand_points _).symm) (hcl.symm ▸ hlt)

/-- Classify every `x : Fin (m * (MTree.node kids).points)` into a link, a gap, or rest. -/
lemma divOfMTree_node_cases {m : ℕ} (kids : Fin (m + 1) → MTree m)
    (x : Fin (m * (MTree.node kids).points)) :
    (∃ (s : ℕ) (_hs : s < m), x.val = clOff (expandKids kids) m s) ∨
    (∃ (s : ℕ) (hs : s < m) (u : Fin (m * (kids ⟨s, by omega⟩).points)), x.val = clOff (expandKids kids) m s + 1 + u.val) ∨
    (∃ (u : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)), x.val = clOff (expandKids kids) m m + u.val) := by
  by_cases hrest : clOff (expandKids kids) m m ≤ x.val
  · right; right
    have h3 := (divOfMTree_node_offsets kids).2.2
    have hx := x.isLt
    exact ⟨⟨x.val - clOff (expandKids kids) m m, by omega⟩, by dsimp; omega⟩
  · -- x.val < clOff (expandKids kids) m m; pick maximal s < m with clOff (expandKids kids) m s ≤ x.val
    let S := (Finset.range m).filter (fun s => clOff (expandKids kids) m s ≤ x.val)
    have h0 : 0 ∈ S := by
      have hm0 : 0 < m := by
        by_contra h
        have hm0' : m = 0 := by omega
        subst hm0'
        simp [clOff_zero] at hrest
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hm0, by rw [clOff_zero]; exact Nat.zero_le _⟩
    let s := S.max' ⟨0, h0⟩
    have hsm : s ∈ S := Finset.max'_mem S ⟨0, h0⟩
    have hs_lt : s < m := Finset.mem_range.1 (Finset.mem_filter.1 hsm).1
    have hs_le : clOff (expandKids kids) m s ≤ x.val := (Finset.mem_filter.1 hsm).2
    have hx_lt : x.val < clOff (expandKids kids) m (s + 1) := by
      by_cases hs1 : s + 1 < m
      · by_contra hge
        push_neg at hge
        have hmem : s + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hs1, hge⟩
        have := Finset.le_max' S (s + 1) hmem
        omega
      · have : s + 1 = m := by omega
        rw [this]; omega
    by_cases heq : x.val = clOff (expandKids kids) m s
    · left; exact ⟨s, hs_lt, heq⟩
    · right; left
      have hsucc := (divOfMTree_node_offsets kids).2.1 s hs_lt
      exact ⟨s, hs_lt, ⟨x.val - clOff (expandKids kids) m s - 1, by omega⟩, by dsimp; omega⟩

/-- Main induction theorem: `decomposeLevel (divOfMTree d) r = ((mtreeToChain d).1 r).1`. -/
lemma decompose_divOfMTree_aux {m : ℕ} (hm : 0 < m) :
    ∀ (d : MTree m),
      (∀ (r : Fin m) (i j : Fin d.points),
        (decomposeLevel (divOfMTree d) r).part i = (decomposeLevel (divOfMTree d) r).part j ↔
          mtreeBlockMin d r i = mtreeBlockMin d r j) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (i : Fin d.points),
        gapSignature (m := m) (divOfMTree d).1.1 k (headEmb hm (divOfMTree d) i) = ∅ ↔
          mtreeBlockMin d ⟨m - k, by omega⟩ i = 0) := by
  intro d
  induction d with
  | empty =>
    refine ⟨fun _ i _ => Fin.elim0 i, fun _ _ _ i => Fin.elim0 i⟩
  | node kids ih =>
    let d := MTree.node kids
    let τ := divOfMTree d
    have hoff := divOfMTree_node_offsets kids
    have hcl_pos : 0 < clOff (expandKids kids) m m := by
      have h1 := clOff_succ (expandKids kids) m 0 le_rfl hm
      rw [Nat.zero_add] at h1
      have h2 := clOff_mono (expandKids kids) m (show 1 ≤ m by omega)
      omega
    have hpts_pos : 0 < m * d.points := Nat.mul_pos hm (by simp [d, MTree.points])
    let x0 : Fin (m * d.points) := ⟨0, hpts_pos⟩
    have hx0_val : x0.val = 0 := rfl
    let B0 : Finset (Fin (m * d.points)) := τ.1.1.part x0
    -- Characterize membership in B0
    have hmem_B0 : ∀ x : Fin (m * d.points),
        x ∈ B0 ↔ treeBlockMin (expand d) (x.cast (expand_points d).symm) = 0 := by
      intro x
      rw [← part_eq_part_iff, divOfMTree_part_eq]
      have hx0 : treeBlockMin (expand d) (x0.cast (expand_points d).symm) = 0 := by
        have h := divOfMTree_node_blockMin_link kids 0 hm
        convert h using 2
        exact Fin.ext (by simp [x0, clOff_zero])
      rw [hx0]
    -- Characterize blocks inside gap s (s < m) and inside rest (s = m)
    let embGap : ∀ (s : ℕ) (hs : s < m), Fin (m * (kids ⟨s, by omega⟩).points) ↪ Fin (m * d.points) :=
      fun s hs =>
        ⟨fun u => ⟨clOff (expandKids kids) m s + 1 + u.val, by
            dsimp only [d]
            have h1 := hoff.2.1 s hs
            have h2 := clOff_mono (expandKids kids) m (show s + 1 ≤ m by omega)
            have h3 := hoff.2.2; have hu := u.isLt; omega⟩,
         fun u v huv => Fin.ext (by have := congrArg Fin.val huv; dsimp at this; omega)⟩
    let embRest : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points) ↪ Fin (m * d.points) :=
      ⟨fun u => ⟨clOff (expandKids kids) m m + u.val, by dsimp only [d]; have h3 := hoff.2.2; have hu := u.isLt; omega⟩,
       fun u v huv => Fin.ext (by have := congrArg Fin.val huv; dsimp at this; omega)⟩
    have hembGap_val : ∀ (s : ℕ) (hs : s < m) (u), (embGap s hs u).val = clOff (expandKids kids) m s + 1 + u.val := fun _ _ _ => rfl
    have hembRest_val : ∀ u, (embRest u).val = clOff (expandKids kids) m m + u.val := fun _ => rfl
    have hbm_gap : ∀ (s : ℕ) (hs : s < m) (u : Fin (m * (kids ⟨s, by omega⟩).points)),
        treeBlockMin (expand d) ((embGap s hs u).cast (expand_points d).symm) =
          clOff (expandKids kids) m s + 1 + treeBlockMin (expand (kids ⟨s, by omega⟩)) (u.cast (expand_points _).symm) :=
      fun s hs u => divOfMTree_node_blockMin_gap kids s hs u
    have hbm_rest : ∀ (u : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)),
        treeBlockMin (expand d) ((embRest u).cast (expand_points d).symm) =
          if treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (expand_points _).symm) = 0 then 0
          else clOff (expandKids kids) m m + treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (expand_points _).symm) :=
      fun u => divOfMTree_node_blockMin_rest kids u
    have hflt_gap : ∀ (s : ℕ) (hs : s < m)
        (B' : Finset (Fin (m * (kids ⟨s, by omega⟩).points)))
        (v : Fin (m * (kids ⟨s, by omega⟩).points)),
        ((B'.map (embGap s hs)).filter (· < embGap s hs v)).card = (B'.filter (· < v)).card := by
      intro s hs B' v
      have hset : (B'.map (embGap s hs)).filter (· < embGap s hs v) = (B'.filter (· < v)).map (embGap s hs) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
          exact ⟨w, ⟨hw, Fin.lt_def.2 (by have : (embGap s hs w).val < (embGap s hs v).val := hlt; rw [hembGap_val s hs, hembGap_val s hs] at this; omega)⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, Fin.lt_def.2 (by rw [hembGap_val s hs, hembGap_val s hs]; have : w.val < v.val := hlt; omega)⟩
      rw [hset, Finset.card_map]
    have hflt_rest : ∀ (B' : Finset (Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)))
        (v : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)),
        ((B'.map embRest).filter (· < embRest v)).card = (B'.filter (· < v)).card := by
      intro B' v
      have hset : (B'.map embRest).filter (· < embRest v) = (B'.filter (· < v)).map embRest := by
        ext z; simp only [Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
          exact ⟨w, ⟨hw, Fin.lt_def.2 (by have : (embRest w).val < (embRest v).val := hlt; rw [hembRest_val, hembRest_val] at this; omega)⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, Fin.lt_def.2 (by rw [hembRest_val, hembRest_val]; have : w.val < v.val := hlt; omega)⟩
      rw [hset, Finset.card_map]
    have hmin_rest_zero : ∀ (h0' : 0 < m * (kids ⟨m, Nat.lt_succ_self m⟩).points),
        treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) ((⟨0, h0'⟩ : Fin _).cast (expand_points _).symm) = 0 := by
      intro h0'
      have hpos' : 0 < (expand (kids ⟨m, Nat.lt_succ_self m⟩)).points := by rw [expand_points]; exact h0'
      have heq0 : ((⟨0, h0'⟩ : Fin _).cast (expand_points _).symm) = ⟨0, hpos'⟩ := Fin.ext rfl
      rw [heq0]
      exact treeBlockMin_zero_of_pos _ hpos'
    have hmt_cast : ∀ (r : Fin m) (a b : Fin (m + 1)) (hab : a = b) (x : Fin (kids b).points),
        mtreeBlockMin (kids a) r (x.cast (by rw [hab])) = mtreeBlockMin (kids b) r x := by
      rintro r _ _ rfl x; rfl
    -- Part of embGap s hs u is the image of part u in divOfMTree (kids s)
    have hpart_gap : ∀ (s : ℕ) (hs : s < m) (u : Fin (m * (kids ⟨s, by omega⟩).points)),
        τ.1.1.part (embGap s hs u) =
          ((divOfMTree (kids ⟨s, by omega⟩)).1.1.part u).map (embGap s hs) := by
      intro s hs u
      ext y
      rw [← part_eq_part_iff, divOfMTree_part_eq, Finset.mem_map]
      have hfu := hbm_gap s hs u
      have hu_lt := treeBlockMin_lt (expand (kids ⟨s, by omega⟩)) (u.cast (expand_points _).symm)
      have hu_ep := expand_points (kids ⟨s, by omega⟩)
      have hsucc := hoff.2.1 s hs
      constructor
      · intro hy
        rcases divOfMTree_node_cases kids y with ⟨s', hs', hy_eq⟩ | ⟨s', hs', v, hy_eq⟩ | ⟨v, hy_eq⟩
        · have hy0 : treeBlockMin (expand d) (y.cast (expand_points d).symm) = 0 := by
            have := divOfMTree_node_blockMin_link kids s' hs'
            convert this using 2; exact Fin.ext hy_eq
          rw [hy0, hfu] at hy; omega
        · have hfv := hbm_gap s' hs' v
          have hy' : treeBlockMin (expand d) (y.cast (expand_points d).symm) =
              clOff (expandKids kids) m s' + 1 + treeBlockMin (expand (kids ⟨s', by omega⟩)) (v.cast (expand_points _).symm) := by
            convert hfv using 2; exact Fin.ext hy_eq
          have hv_lt := treeBlockMin_lt (expand (kids ⟨s', by omega⟩)) (v.cast (expand_points _).symm)
          have hv_ep := expand_points (kids ⟨s', by omega⟩)
          have hsucc' := hoff.2.1 s' hs'
          rw [hy', hfu] at hy
          have hs_eq : s' = s := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := clOff_mono (expandKids kids) m (show s' + 1 ≤ s by omega); omega
            · have := clOff_mono (expandKids kids) m (show s + 1 ≤ s' by omega); omega
          subst s'
          refine ⟨v, ?_, Fin.ext (by rw [hembGap_val s hs]; exact hy_eq.symm)⟩
          rw [← part_eq_part_iff, divOfMTree_part_eq]
          omega
        · have hfv := hbm_rest v
          have hy' : treeBlockMin (expand d) (y.cast (expand_points d).symm) =
              if treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) = 0 then 0
              else clOff (expandKids kids) m m + treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) := by
            convert hfv using 2; exact Fin.ext hy_eq
          rw [hy', hfu] at hy
          have hmono := clOff_mono (expandKids kids) m (show s + 1 ≤ m by omega)
          split_ifs at hy <;> omega
      · rintro ⟨v, hv, rfl⟩
        rw [← part_eq_part_iff, divOfMTree_part_eq] at hv
        rw [hbm_gap s hs v, hfu, hv]
    -- Part of embRest u when u is NOT in rest's 0-block
    have hpart_rest_nz : ∀ (u : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)),
        treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (expand_points _).symm) ≠ 0 →
        τ.1.1.part (embRest u) =
          ((divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part u).map embRest := by
      intro u hu_ne
      ext y
      rw [← part_eq_part_iff, divOfMTree_part_eq, Finset.mem_map]
      have hfu := hbm_rest u
      rw [if_neg hu_ne] at hfu
      constructor
      · intro hy
        rcases divOfMTree_node_cases kids y with ⟨s', hs', hy_eq⟩ | ⟨s', hs', v, hy_eq⟩ | ⟨v, hy_eq⟩
        · have hy0 : treeBlockMin (expand d) (y.cast (expand_points d).symm) = 0 := by
            have := divOfMTree_node_blockMin_link kids s' hs'
            convert this using 2; exact Fin.ext hy_eq
          rw [hy0, hfu] at hy; omega
        · have hfv := hbm_gap s' hs' v
          have hy' : treeBlockMin (expand d) (y.cast (expand_points d).symm) =
              clOff (expandKids kids) m s' + 1 + treeBlockMin (expand (kids ⟨s', by omega⟩)) (v.cast (expand_points _).symm) := by
            convert hfv using 2; exact Fin.ext hy_eq
          have hv_lt := treeBlockMin_lt (expand (kids ⟨s', by omega⟩)) (v.cast (expand_points _).symm)
          have hv_ep := expand_points (kids ⟨s', by omega⟩)
          have hsucc' := hoff.2.1 s' hs'
          have hmono := clOff_mono (expandKids kids) m (show s' + 1 ≤ m by omega)
          rw [hy', hfu] at hy; omega
        · have hfv := hbm_rest v
          have hy' : treeBlockMin (expand d) (y.cast (expand_points d).symm) =
              if treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) = 0 then 0
              else clOff (expandKids kids) m m + treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) := by
            convert hfv using 2; exact Fin.ext hy_eq
          rw [hy', hfu] at hy
          split_ifs at hy with hv0
          · omega
          · refine ⟨v, ?_, Fin.ext (by rw [hembRest_val]; exact hy_eq.symm)⟩
            rw [← part_eq_part_iff, divOfMTree_part_eq]
            omega
      · rintro ⟨v, hv, rfl⟩
        rw [← part_eq_part_iff, divOfMTree_part_eq] at hv
        have hv_ne : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) ≠ 0 :=
          hv ▸ hu_ne
        rw [hbm_rest v, if_neg hv_ne, hfu, hv]
    -- Compute (B0.filter (· < y)).card for each region!
    have hB0_links_lt : ∀ (s : ℕ) (hs : s < m) (y : Fin (m * d.points)),
        clOff (expandKids kids) m s < y.val → y.val < clOff (expandKids kids) m (s + 1) →
        (B0.filter (· < y)).card = s + 1 := by
      intro s hs y hy1 hy2
      let embL : Fin (s + 1) ↪ Fin (m * d.points) :=
        ⟨fun t => ⟨clOff (expandKids kids) m t.val, hoff.1 t.val (by omega)⟩,
         fun t₁ t₂ ht => Fin.ext (by
           have hval := congrArg Fin.val ht; dsimp at hval
           by_contra hne
           rcases lt_or_gt_of_ne hne with hlt | hgt
           · have := clOff_succ (expandKids kids) m t₁.val le_rfl (by omega)
             have := clOff_mono (expandKids kids) m (show t₁.val + 1 ≤ t₂.val by omega); omega
           · have := clOff_succ (expandKids kids) m t₂.val le_rfl (by omega)
             have := clOff_mono (expandKids kids) m (show t₂.val + 1 ≤ t₁.val by omega); omega)⟩
      have hembL_val : ∀ t, (embL t).val = clOff (expandKids kids) m t.val := fun _ => rfl
      have hset : B0.filter (· < y) = Finset.univ.map embL := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        rw [hmem_B0]
        constructor
        · rintro ⟨hz0, hzlt⟩
          rcases divOfMTree_node_cases kids z with ⟨t, ht, hz_eq⟩ | ⟨t, ht, v, hz_eq⟩ | ⟨v, hz_eq⟩
          · have ht_le : t ≤ s := by
              by_contra hgt
              have := clOff_mono (expandKids kids) m (show s + 1 ≤ t by omega)
              have : z.val < y.val := hzlt
              omega
            exact ⟨⟨t, by omega⟩, Fin.ext (by rw [hembL_val]; exact hz_eq.symm)⟩
          · have hfv := divOfMTree_node_blockMin_gap kids t ht v
            have : treeBlockMin (expand d) (z.cast (expand_points d).symm) =
                clOff (expandKids kids) m t + 1 + treeBlockMin (expand (kids ⟨t, by omega⟩)) (v.cast (expand_points _).symm) := by
              convert hfv using 2; exact Fin.ext hz_eq
            omega
          · have : clOff (expandKids kids) m (s + 1) ≤ clOff (expandKids kids) m m := clOff_mono (expandKids kids) m (by omega)
            have : z.val < y.val := hzlt
            omega
        · rintro ⟨t, rfl⟩
          refine ⟨divOfMTree_node_blockMin_link kids t.val (by omega), ?_⟩
          have : clOff (expandKids kids) m t.val ≤ clOff (expandKids kids) m s := clOff_mono (expandKids kids) m (by omega)
          exact Fin.lt_def.2 (by rw [hembL_val]; omega)
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hB0_rest_lt : ∀ (u : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)),
        (B0.filter (· < embRest u)).card =
          m + (((divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part
                ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt⟩).filter (· < u)).card := by
      intro u
      have hr_pos : 0 < m * (kids ⟨m, Nat.lt_succ_self m⟩).points :=
        Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
      let embL : Fin m ↪ Fin (m * d.points) :=
        ⟨fun t => ⟨clOff (expandKids kids) m t.val, hoff.1 t.val t.isLt⟩,
         fun t₁ t₂ ht => Fin.ext (by
           have hval := congrArg Fin.val ht; dsimp at hval
           by_contra hne
           rcases lt_or_gt_of_ne hne with hlt | hgt
           · have := clOff_succ (expandKids kids) m t₁.val le_rfl (by omega)
             have := clOff_mono (expandKids kids) m (show t₁.val + 1 ≤ t₂.val by omega); omega
           · have := clOff_succ (expandKids kids) m t₂.val le_rfl (by omega)
             have := clOff_mono (expandKids kids) m (show t₂.val + 1 ≤ t₁.val by omega); omega)⟩
      have hembL_val : ∀ t, (embL t).val = clOff (expandKids kids) m t.val := fun _ => rfl
      let S1 := (Finset.univ : Finset (Fin m)).map embL
      let S2 := (((divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part ⟨0, hr_pos⟩).filter (· < u)).map embRest
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.1 hz1
        obtain ⟨v, _, hv⟩ := Finset.mem_map.1 hz2
        have hval := congrArg Fin.val hv
        rw [hembRest_val, hembL_val] at hval
        have := clOff_succ (expandKids kids) m t.val le_rfl t.isLt
        have := clOff_mono (expandKids kids) m (show t.val + 1 ≤ m by omega)
        omega
      have hset : B0.filter (· < embRest u) = S1 ∪ S2 := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_union, S1, S2, Finset.mem_map, Finset.mem_univ, true_and]
        rw [hmem_B0]
        constructor
        · rintro ⟨hz0, hzlt⟩
          rcases divOfMTree_node_cases kids z with ⟨t, ht, hz_eq⟩ | ⟨t, ht, v, hz_eq⟩ | ⟨v, hz_eq⟩
          · left; exact ⟨⟨t, ht⟩, Fin.ext (by rw [hembL_val]; exact hz_eq.symm)⟩
          · have hfv := hbm_gap t ht v
            have : treeBlockMin (expand d) (z.cast (expand_points d).symm) =
                clOff (expandKids kids) m t + 1 + treeBlockMin (expand (kids ⟨t, by omega⟩)) (v.cast (expand_points _).symm) := by
              convert hfv using 2; exact Fin.ext hz_eq
            omega
          · right
            have hfv := hbm_rest v
            have hv0 : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) = 0 := by
              have : treeBlockMin (expand d) (z.cast (expand_points d).symm) =
                  if treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) = 0 then 0
                  else clOff (expandKids kids) m m + treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) := by
                convert hfv using 2; exact Fin.ext hz_eq
              rw [hz0] at this; split_ifs at this with hv; exact hv; omega
            have h0z := hmin_rest_zero hr_pos
            refine ⟨v, ⟨?_, Fin.lt_def.2 (by have : z.val < (embRest u).val := hzlt; rw [hembRest_val] at this; omega)⟩,
              Fin.ext (by rw [hembRest_val]; exact hz_eq.symm)⟩
            rw [← part_eq_part_iff, divOfMTree_part_eq, hv0, h0z]
        · rintro (⟨t, rfl⟩ | ⟨v, ⟨hvB, hvlt⟩, rfl⟩)
          · refine ⟨divOfMTree_node_blockMin_link kids t.val t.isLt, ?_⟩
            have := clOff_succ (expandKids kids) m t.val le_rfl t.isLt
            have := clOff_mono (expandKids kids) m (show t.val + 1 ≤ m by omega)
            exact Fin.lt_def.2 (by rw [hembRest_val, hembL_val]; omega)
          · rw [← part_eq_part_iff, divOfMTree_part_eq] at hvB
            have h0z := hmin_rest_zero hr_pos
            rw [h0z] at hvB
            refine ⟨by rw [hbm_rest v, if_pos hvB],
              Fin.lt_def.2 (by rw [hembRest_val, hembRest_val]; have : v.val < u.val := hvlt; omega)⟩
      rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    -- Now define F : Fin d.points → Fin (m * d.points) and prove F = headEmb hm τ!
    let F : Fin d.points → Fin (m * d.points) := fun i =>
      if h0 : i.val = 0 then x0
      else
        let s := mtreeFindKid kids i.val (by omega) i.isLt
        let u : Fin (kids s).points := ⟨i.val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids i.val (by omega) i.isLt⟩
        if hsm : s.val < m then
          embGap s.val hsm (headEmb hm (divOfMTree (kids ⟨s.val, by omega⟩)) (u.cast (by congr 1)))
        else
          embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (by
            have : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := s.isLt; omega); rw [this])))
    have hF_at : ∀ (s : Fin (m + 1)) (u : Fin (kids s).points) (i : Fin d.points),
        i.val = mtreeOff kids s.val + u.val →
        F i = if hsm : s.val < m then
            embGap s.val hsm (headEmb hm (divOfMTree (kids ⟨s.val, by omega⟩)) (u.cast (by congr 1)))
          else
            embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (by
              have : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := s.isLt; omega); rw [this]))) := by
      intro s u i hi
      have hpos := mtreeOff_pos kids s.val
      have hi0 : i.val ≠ 0 := by omega
      have hfind : mtreeFindKid kids i.val (by omega) i.isLt = s := by
        refine mtreeFindKid_unique kids i.val (by omega) i.isLt s (by omega) (by rw [mtreeOff_succ]; omega)
      simp only [F, hi0, ↓reduceDIte]
      have hstep : ∀ (s₁ s₂ : Fin (m + 1)), s₁ = s₂ →
          ∀ (u₁ : Fin (kids s₁).points) (u₂ : Fin (kids s₂).points), u₁.val = u₂.val →
          (if hsm : s₁.val < m then
              embGap s₁.val hsm (headEmb hm (divOfMTree (kids ⟨s₁.val, by omega⟩)) (u₁.cast (by congr 1)))
            else
              embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (u₁.cast (by
                have : s₁ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := s₁.isLt; omega); rw [this])))) =
          (if hsm : s₂.val < m then
              embGap s₂.val hsm (headEmb hm (divOfMTree (kids ⟨s₂.val, by omega⟩)) (u₂.cast (by congr 1)))
            else
              embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (u₂.cast (by
                have : s₂ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := s₂.isLt; omega); rw [this])))) := by
        rintro _ _ rfl u₁ u₂ hu; have : u₁ = u₂ := Fin.ext hu; rw [this]
      exact hstep _ s hfind _ u (by change i.val - mtreeOff kids (mtreeFindKid kids i.val (by omega) i.isLt).val = u.val; rw [hfind]; omega)
    have hF_mono : StrictMono F := by
      intro i j hij
      by_cases hi0 : i.val = 0
      · have hj0 : 0 < j.val := by omega
        have hFi : F i = x0 := by simp [F, hi0]
        rw [hFi]
        set sj := mtreeFindKid kids j.val hj0 j.isLt
        let uj : Fin (kids sj).points := ⟨j.val - mtreeOff kids sj.val, mtreeFindKid_lt_kid kids j.val hj0 j.isLt⟩
        have hsj : mtreeOff kids sj.val ≤ j.val ∧ j.val < mtreeOff kids (sj.val + 1) := mtreeFindKid_spec kids j.val hj0 j.isLt
        rw [hF_at sj uj j (by dsimp [uj]; omega)]
        by_cases hsm : sj.val < m
        · rw [dif_pos hsm]
          exact Fin.lt_def.2 (by rw [hembGap_val sj.val hsm, hx0_val]; omega)
        · rw [dif_neg hsm]
          exact Fin.lt_def.2 (by rw [hembRest_val, hx0_val]; omega)
      · have hi_pos : 0 < i.val := by omega
        have hj_pos : 0 < j.val := by omega
        obtain ⟨si, hsi_def⟩ : ∃ s, mtreeFindKid kids i.val hi_pos i.isLt = s := ⟨_, rfl⟩
        obtain ⟨sj, hsj_def⟩ : ∃ s, mtreeFindKid kids j.val hj_pos j.isLt = s := ⟨_, rfl⟩
        have hsi : mtreeOff kids si.val ≤ i.val ∧ i.val < mtreeOff kids (si.val + 1) :=
          hsi_def ▸ mtreeFindKid_spec kids i.val hi_pos i.isLt
        have hsj : mtreeOff kids sj.val ≤ j.val ∧ j.val < mtreeOff kids (sj.val + 1) :=
          hsj_def ▸ mtreeFindKid_spec kids j.val hj_pos j.isLt
        have hui_lt : i.val - mtreeOff kids si.val < (kids si).points :=
          hsi_def ▸ mtreeFindKid_lt_kid kids i.val hi_pos i.isLt
        have huj_lt : j.val - mtreeOff kids sj.val < (kids sj).points :=
          hsj_def ▸ mtreeFindKid_lt_kid kids j.val hj_pos j.isLt
        let ui : Fin (kids si).points := ⟨i.val - mtreeOff kids si.val, hui_lt⟩
        let uj : Fin (kids sj).points := ⟨j.val - mtreeOff kids sj.val, huj_lt⟩
        rw [hF_at si ui i (by dsimp [ui]; omega), hF_at sj uj j (by dsimp [uj]; omega)]
        have hle_s : si.val ≤ sj.val := by
          rw [← hsi_def, ← hsj_def]
          exact mtreeFindKid_mono kids hi_pos i.isLt hj_pos j.isLt (le_of_lt hij)
        by_cases hseq : si = sj
        · clear hsi_def hsj_def; subst sj
          have hu_lt : ui < uj := Fin.lt_def.2 (by dsimp [ui, uj]; have : i.val < j.val := hij; omega)
          by_cases hsm : si.val < m
          · rw [dif_pos hsm, dif_pos hsm]
            have hlt := (headEmb hm (divOfMTree (kids ⟨si.val, by omega⟩))).strictMono
              (show ui.cast (by congr 1) < uj.cast (by congr 1) from hu_lt)
            exact Fin.lt_def.2 (by rw [hembGap_val si.val hsm, hembGap_val si.val hsm]; have : (_ : Fin _).val < (_ : Fin _).val := hlt; omega)
          · rw [dif_neg hsm, dif_neg hsm]
            have hlt := (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩))).strictMono
              (show ui.cast (by have : si = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := si.isLt; omega); rw [this]) <
                uj.cast (by have : si = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := si.isLt; omega); rw [this]) from hu_lt)
            exact Fin.lt_def.2 (by rw [hembRest_val, hembRest_val]; have : (_ : Fin _).val < (_ : Fin _).val := hlt; omega)
        · have hlt_s : si.val < sj.val := lt_of_le_of_ne hle_s (Fin.val_ne_of_ne hseq)
          have hsi_m : si.val < m := by have := sj.isLt; omega
          have hsucc := hoff.2.1 si.val hsi_m
          rw [dif_pos hsi_m]
          by_cases hsj_m : sj.val < m
          · rw [dif_pos hsj_m]
            have hmono := clOff_mono (expandKids kids) m (show si.val + 1 ≤ sj.val by omega)
            have hbi := (headEmb hm (divOfMTree (kids ⟨si.val, by omega⟩)) (ui.cast (by congr 1))).isLt
            exact Fin.lt_def.2 (by rw [hembGap_val si.val hsi_m, hembGap_val sj.val hsj_m]; omega)
          · rw [dif_neg hsj_m]
            have hmono := clOff_mono (expandKids kids) m (show si.val + 1 ≤ m by omega)
            have hbi := (headEmb hm (divOfMTree (kids ⟨si.val, by omega⟩)) (ui.cast (by congr 1))).isLt
            exact Fin.lt_def.2 (by rw [hembGap_val si.val hsi_m, hembRest_val]; omega)
    have hF_mem : ∀ i : Fin d.points, F i ∈ chunkHeads (m := m) τ.1.1 := by
      intro i
      rw [mem_chunkHeads_iff]
      by_cases hi0 : i.val = 0
      · have hFi : F i = x0 := by simp [F, hi0]
        rw [hFi]
        have hflt : (τ.1.1.part x0).filter (· < x0) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hlt; have : z.val < 0 := hlt; omega
        rw [hflt, Finset.card_empty]
        exact dvd_zero m
      · have hi_pos : 0 < i.val := by omega
        set s := mtreeFindKid kids i.val hi_pos i.isLt
        have hs : mtreeOff kids s.val ≤ i.val ∧ i.val < mtreeOff kids (s.val + 1) := mtreeFindKid_spec kids i.val hi_pos i.isLt
        let u : Fin (kids s).points := ⟨i.val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids i.val hi_pos i.isLt⟩
        rw [hF_at s u i (by dsimp [u]; omega)]
        by_cases hsm : s.val < m
        · rw [dif_pos hsm]
          let v := headEmb hm (divOfMTree (kids ⟨s.val, Nat.lt_succ_of_lt hsm⟩)) (u.cast (by congr 1))
          have hvH : v ∈ chunkHeads (m := m) (divOfMTree (kids ⟨s.val, Nat.lt_succ_of_lt hsm⟩)).1.1 :=
            Finset.orderEmbOfFin_mem _ _ _
          rw [mem_chunkHeads_iff] at hvH
          rw [hpart_gap s.val hsm v, hflt_gap s.val hsm _ v]
          exact hvH
        · rw [dif_neg hsm]
          let v := headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩))
            (u.cast (by have : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := s.isLt; omega); rw [this]))
          have hvH : v ∈ chunkHeads (m := m) (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1 :=
            Finset.orderEmbOfFin_mem _ _ _
          rw [mem_chunkHeads_iff] at hvH
          by_cases hv0 : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (v.cast (expand_points _).symm) = 0
          · have hpartB0 : τ.1.1.part (embRest v) = B0 := by
              rw [part_eq_part_iff, hmem_B0, hbm_rest v, if_pos hv0]
            rw [hpartB0, hB0_rest_lt v]
            have hr_pos : 0 < m * (kids ⟨m, Nat.lt_succ_self m⟩).points :=
              Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
            have hvpart0 : (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part v =
                (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part ⟨0, hr_pos⟩ := by
              rw [divOfMTree_part_eq, hv0, hmin_rest_zero hr_pos]
            rw [← hvpart0]
            exact dvd_add (dvd_refl m) hvH
          · rw [hpart_rest_nz v hv0, hflt_rest _ v]
            exact hvH
    have hhead : ∀ i : Fin d.points, headEmb hm τ i = F i := fun i =>
      (strictMono_eq_orderEmbOfFin (chunkHeads (m := m) τ.1.1) (card_chunkHeads hm τ) F hF_mono hF_mem i).symm
    -- Helper: classify all blocks B ∈ τ.1.1.parts!
    have hparts_cases : ∀ B ∈ τ.1.1.parts,
        B = B0 ∨
        (∃ (s : ℕ) (hs : s < m) (B' : Finset (Fin (m * (kids ⟨s, Nat.lt_succ_of_lt hs⟩).points))),
          B' ∈ (divOfMTree (kids ⟨s, Nat.lt_succ_of_lt hs⟩)).1.1.parts ∧ B = B'.map (embGap s hs)) ∨
        (∃ (B' : Finset (Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points))),
          B' ∈ (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.parts ∧
          (∀ h0' : 0 < m * (kids ⟨m, Nat.lt_succ_self m⟩).points, (⟨0, h0'⟩ : Fin _) ∉ B') ∧
          B = B'.map embRest) := by
      intro B hB
      obtain ⟨y, hyB⟩ := τ.1.1.nonempty_of_mem_parts hB
      have hBy : τ.1.1.part y = B := (τ.1.1.part_eq_iff_mem hB).2 hyB
      rcases divOfMTree_node_cases kids y with ⟨s, hs, hy_eq⟩ | ⟨s, hs, u, hy_eq⟩ | ⟨u, hy_eq⟩
      · left
        rw [← hBy, part_eq_part_iff, hmem_B0]
        have := divOfMTree_node_blockMin_link kids s hs
        convert this using 2; exact Fin.ext hy_eq
      · right; left
        have hyu : y = embGap s hs u := Fin.ext (by rw [hembGap_val s hs]; exact hy_eq)
        refine ⟨s, hs, (divOfMTree (kids ⟨s, Nat.lt_succ_of_lt hs⟩)).1.1.part u, part_mem_univ _ u, ?_⟩
        rw [← hBy, hyu, hpart_gap s hs u]
      · have hyu : y = embRest u := Fin.ext (by rw [hembRest_val]; exact hy_eq)
        by_cases hu0 : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (u.cast (expand_points _).symm) = 0
        · left
          rw [← hBy, hyu, part_eq_part_iff, hmem_B0, hbm_rest u, if_pos hu0]
        · right; right
          refine ⟨(divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part u, part_mem_univ _ u, ?_, ?_⟩
          · intro h0' hmem
            rw [← part_eq_part_iff, divOfMTree_part_eq, hmin_rest_zero h0'] at hmem
            exact hu0 hmem.symm
          · rw [← hBy, hyu, hpart_rest_nz u hu0]
    -- Helper: count of elements of B strictly less than a point in another region is 0 mod m!
    have hcard_lt_dvd_of_disj : ∀ (B : Finset (Fin (m * d.points))) (hB : B ∈ τ.1.1.parts)
        (y : Fin (m * d.points)),
        ((∀ z ∈ B, z < y) ∨ (∀ z ∈ B, y ≤ z)) →
        (B.filter (· < y)).card % m = 0 := by
      intro B hB y hdisj
      rcases hdisj with hall | hnone
      · rw [Finset.filter_true_of_mem hall]
        exact Nat.mod_eq_zero_of_dvd (τ.2 B hB)
      · have hfl : B.filter (· < y) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hz; exact not_lt_of_ge (hnone z hz)
        rw [hfl, Finset.card_empty, Nat.zero_mod]
    -- Helper: membership in gapSignature τ.1.1 k y
    have hmem_gapSig : ∀ (k : ℕ) (y : Fin (m * d.points)) (B : Finset (Fin (m * d.points))) (c : ℕ),
        (B, c) ∈ gapSignature (m := m) τ.1.1 k y ↔
          B ∈ τ.1.1.parts ∧ c = (B.filter (· < y)).card ∧ 1 ≤ c % m ∧ c % m ≤ k := by
      intro k y B c
      simp only [gapSignature, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨B', hB', rfl, rfl⟩, h1, h2⟩
        exact ⟨hB', rfl, h1, h2⟩
      · rintro ⟨hB, rfl, h1, h2⟩
        exact ⟨⟨B, hB, rfl, rfl⟩, h1, h2⟩
    -- Helper: describe gapSignature at embGap s hs v!
    have hgapSig_at_gap : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s : ℕ) (hs : s < m)
        (v : Fin (m * (kids ⟨s, by omega⟩).points)),
        gapSignature (m := m) τ.1.1 k (embGap s hs v) =
          (if s < k then {(B0, s + 1)} else ∅) ∪
            (gapSignature (m := m) (divOfMTree (kids ⟨s, by omega⟩)).1.1 k v).image
              (fun p => (p.1.map (embGap s hs), p.2)) := by
      intro k hk1 hkm s hs v
      have hsucc := hoff.2.1 s hs
      have hv_lo : clOff (expandKids kids) m s < (embGap s hs v).val := by rw [hembGap_val s hs]; omega
      have hv_hi : (embGap s hs v).val < clOff (expandKids kids) m (s + 1) := by rw [hembGap_val s hs]; have hv := v.isLt; omega
      ext ⟨B, c⟩
      rw [hmem_gapSig, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hB, rfl, hc1, hc2⟩
        rcases hparts_cases B hB with rfl | ⟨s', hs', B', hB', rfl⟩ | ⟨B', hB', _, rfl⟩
        · left
          rw [hB0_links_lt s hs (embGap s hs v) hv_lo hv_hi] at hc1 hc2 ⊢
          have hs_lt_k : s < k := by
            by_cases hsm1 : s + 1 = m
            · rw [hsm1, Nat.mod_self] at hc1; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hc2; omega
          simp [hs_lt_k]
        · by_cases hss : s' = s
          · subst s'
            right
            rw [hflt_gap s hs B' v] at hc1 hc2 ⊢
            refine ⟨(B', (B'.filter (· < v)).card), ?_, rfl⟩
            simp only [gapSignature, Finset.mem_filter, Finset.mem_image]
            exact ⟨⟨B', hB', rfl⟩, hc1, hc2⟩
          · exfalso
            have hmod := hcard_lt_dvd_of_disj (B'.map (embGap s' hs')) hB (embGap s hs v) (by
              rcases lt_or_gt_of_ne hss with hlt | hgt
              · left; intro z hz
                obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hz
                have := hoff.2.1 s' hs'
                have := clOff_mono (expandKids kids) m (show s' + 1 ≤ s by omega)
                have hw := w.isLt
                exact Fin.lt_def.2 (by rw [hembGap_val s' hs', hembGap_val s hs]; omega)
              · right; intro z hz
                obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hz
                have := clOff_mono (expandKids kids) m (show s + 1 ≤ s' by omega)
                have hv := v.isLt
                exact Fin.le_def.2 (by rw [hembGap_val s hs, hembGap_val s' hs']; omega))
            omega
        · exfalso
          have hmod := hcard_lt_dvd_of_disj (B'.map embRest) hB (embGap s hs v) (by
            right; intro z hz
            obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hz
            have := clOff_mono (expandKids kids) m (show s + 1 ≤ m by omega)
            have hv := v.isLt
            exact Fin.le_def.2 (by rw [hembGap_val s hs, hembRest_val]; omega))
          omega
      · rintro (hleft | ⟨⟨B', c'⟩, hp, hpeq⟩)
        · split_ifs at hleft with hs_lt_k
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at hleft
            rcases hleft with ⟨rfl, rfl⟩
            refine ⟨part_mem_univ _ x0, (hB0_links_lt s hs _ hv_lo hv_hi).symm, ?_, ?_⟩
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · simp at hleft
        · simp only [Prod.mk.injEq] at hpeq
          rcases hpeq with ⟨rfl, rfl⟩
          simp only [gapSignature, Finset.mem_filter, Finset.mem_image] at hp
          obtain ⟨⟨B'', hB'', hBp⟩, hc1, hc2⟩ := hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBp
          have hBmap : B''.map (embGap s hs) ∈ τ.1.1.parts := by
            obtain ⟨w, hw⟩ := (divOfMTree (kids ⟨s, by omega⟩)).1.1.nonempty_of_mem_parts hB''
            have hpw : (divOfMTree (kids ⟨s, by omega⟩)).1.1.part w = B'' :=
              ((divOfMTree (kids ⟨s, by omega⟩)).1.1.part_eq_iff_mem hB'').2 hw
            rw [← hpw, ← hpart_gap s hs w]
            exact part_mem_univ _ _
          exact ⟨hBmap, (hflt_gap s hs B'' v).symm, hc1, hc2⟩
    -- Helper: describe gapSignature at embRest v!
    have hgapSig_at_rest : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m)
        (v : Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)),
        have hr_pos : 0 < m * (kids ⟨m, Nat.lt_succ_self m⟩).points :=
          Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
        let Br0 := (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part ⟨0, hr_pos⟩
        gapSignature (m := m) τ.1.1 k (embRest v) =
          (gapSignature (m := m) (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1 k v).image
            (fun p => if p.1 = Br0 then (B0, m + p.2) else (p.1.map embRest, p.2)) := by
      intro k hk1 hkm v hr_pos Br0
      ext ⟨B, c⟩
      rw [hmem_gapSig, Finset.mem_image]
      constructor
      · rintro ⟨hB, rfl, hc1, hc2⟩
        rcases hparts_cases B hB with rfl | ⟨s', hs', B', hB', rfl⟩ | ⟨B', hB', hB'0, rfl⟩
        · rw [hB0_rest_lt v] at hc1 hc2 ⊢
          rw [Nat.add_mod_left] at hc1 hc2
          refine ⟨(Br0, (Br0.filter (· < v)).card), ?_, by simp [Br0]⟩
          simp only [gapSignature, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨Br0, part_mem_univ _ ⟨0, hr_pos⟩, rfl⟩, hc1, hc2⟩
        · exfalso
          have hmod := hcard_lt_dvd_of_disj (B'.map (embGap s' hs')) hB (embRest v) (by
            left; intro z hz
            obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hz
            have := hoff.2.1 s' hs'
            have := clOff_mono (expandKids kids) m (show s' + 1 ≤ m by omega)
            have hw := w.isLt
            exact Fin.lt_def.2 (by rw [hembGap_val s' hs', hembRest_val]; omega))
          omega
        · have hne0 : B' ≠ Br0 := fun h => hB'0 hr_pos (h ▸ mem_part_self _ ⟨0, hr_pos⟩)
          rw [hflt_rest B' v] at hc1 hc2 ⊢
          refine ⟨(B', (B'.filter (· < v)).card), ?_, by simp [hne0]⟩
          simp only [gapSignature, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨B', hB', rfl⟩, hc1, hc2⟩
      · rintro ⟨⟨B', c'⟩, hp, hpeq⟩
        simp only [gapSignature, Finset.mem_filter, Finset.mem_image] at hp
        obtain ⟨⟨B'', hB'', hBp⟩, hc1, hc2⟩ := hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBp
        by_cases hB0eq : B'' = Br0
        · subst hB0eq
          simp only [↓reduceIte, Prod.mk.injEq] at hpeq
          rcases hpeq with ⟨rfl, rfl⟩
          refine ⟨part_mem_univ _ x0, (hB0_rest_lt v).symm, by rw [Nat.add_mod_left]; exact hc1, by rw [Nat.add_mod_left]; exact hc2⟩
        · simp only [hB0eq, ↓reduceIte, Prod.mk.injEq] at hpeq
          rcases hpeq with ⟨rfl, rfl⟩
          have hBmap : B''.map embRest ∈ τ.1.1.parts := by
            obtain ⟨w, hw⟩ := (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.nonempty_of_mem_parts hB''
            have hpw : (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part w = B'' :=
              ((divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part_eq_iff_mem hB'').2 hw
            have hw_ne : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) (w.cast (expand_points _).symm) ≠ 0 := by
              intro h0
              have h0z := hmin_rest_zero hr_pos
              have heq0 : (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part w = Br0 :=
                (divOfMTree_part_eq _ w ⟨0, hr_pos⟩).2 (h0.trans h0z.symm)
              exact hB0eq (hpw.symm.trans heq0)
            rw [← hpw, ← hpart_rest_nz w hw_ne]
            exact part_mem_univ _ _
          exact ⟨hBmap, (hflt_rest B'' v).symm, hc1, hc2⟩
    -- Prove part 2 (empty gapSignature iff mtreeBlockMin = 0)!
    have hgap_empty : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (i : Fin d.points),
        gapSignature (m := m) τ.1.1 k (headEmb hm τ i) = ∅ ↔
          mtreeBlockMin d ⟨m - k, by omega⟩ i = 0 := by
      intro k hk1 hkm i
      rw [hhead i]
      by_cases hi0 : i.val = 0
      · have hFi : F i = x0 := by simp [F, hi0]
        rw [hFi]
        have hmt0 : mtreeBlockMin d ⟨m - k, by omega⟩ i = 0 := by simp [d, mtreeBlockMin, hi0]
        rw [hmt0]
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        ext ⟨B, c⟩
        rw [hmem_gapSig]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro _ hc hc1 _
        have hflt : B.filter (· < x0) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hlt; have : z.val < 0 := hlt; omega
        rw [hflt, Finset.card_empty] at hc
        subst hc; simp at hc1
      · have hi_pos : 0 < i.val := by omega
        set s := mtreeFindKid kids i.val hi_pos i.isLt
        have hs : mtreeOff kids s.val ≤ i.val ∧ i.val < mtreeOff kids (s.val + 1) := mtreeFindKid_spec kids i.val hi_pos i.isLt
        let u : Fin (kids s).points := ⟨i.val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids i.val hi_pos i.isLt⟩
        rw [hF_at s u i (by dsimp [u]; omega)]
        rw [mtreeBlockMin_at_eq kids ⟨m - k, by omega⟩ i s u (by dsimp [u]; omega)]
        have hmr_eq : m - (⟨m - k, by omega⟩ : Fin m).val = k := by dsimp; omega
        rw [hmr_eq]
        have hoff_pos := mtreeOff_pos kids s.val
        by_cases hsm : s.val < m
        · rw [dif_pos hsm]
          let s' : Fin (m + 1) := ⟨s.val, by omega⟩
          have hs'_eq : s' = s := Fin.ext rfl
          let u' : Fin (kids s').points := u.cast (by rw [hs'_eq])
          rw [hgapSig_at_gap k hk1 hkm s.val hsm (headEmb hm (divOfMTree (kids s')) u')]
          by_cases hsk : s.val < k
          · simp only [hsk, ↓reduceIte, not_le_of_gt hsk, false_and]
            refine iff_of_false (fun h => ?_) (by omega)
            have := Finset.ext_iff.1 h (B0, s.val + 1)
            simp at this
          · have hk_le : k ≤ s.val := by omega
            simp only [hsk, ↓reduceIte, Finset.empty_union, Finset.image_eq_empty, hk_le, true_and]
            have ih_s := (ih s').2 k hk1 hkm u'
            rw [ih_s, hmt_cast ⟨m - k, by omega⟩ s' s hs'_eq u]
            split_ifs with h0 <;> omega
        · rw [dif_neg hsm]
          have hs_eq : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := s.isLt; omega)
          let u' : Fin (kids ⟨m, Nat.lt_succ_self m⟩).points := u.cast (by rw [hs_eq])
          rw [hgapSig_at_rest k hk1 hkm (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) u')]
          rw [Finset.image_eq_empty]
          have ih_m := (ih ⟨m, Nat.lt_succ_self m⟩).2 k hk1 hkm u'
          rw [ih_m, hmt_cast ⟨m - k, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ s hs_eq.symm u]
          have hk_le : k ≤ s.val := by omega
          simp only [hk_le, true_and]
          split_ifs with h0 <;> omega
    -- Now prove part 1 for all r : Fin m!
    refine ⟨fun r i j => ?_, hgap_empty⟩
    by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, hm⟩ := Fin.ext hr0
      subst hreq
      rw [decomposeLevel_zero_part_eq hm τ i j, hhead i, hhead j]
      have hzero_0 : ∀ x : Fin d.points,
          τ.1.1.part (F x) = B0 ↔ mtreeBlockMin d ⟨0, hm⟩ x = 0 := by
        intro x
        rw [part_eq_part_iff, hmem_B0]
        by_cases hx0 : x.val = 0
        · have hFx : F x = x0 := by simp [F, hx0]
          rw [hFx]
          have h1 : treeBlockMin (expand d) (x0.cast (expand_points d).symm) = 0 := by
            have := divOfMTree_node_blockMin_link kids 0 hm
            convert this using 2; exact Fin.ext (by simp [x0, clOff_zero])
          have h2 : mtreeBlockMin d ⟨0, hm⟩ x = 0 := by simp [d, mtreeBlockMin, hx0]
          rw [h1, h2]
        · have hx_pos : 0 < x.val := by omega
          set s := mtreeFindKid kids x.val hx_pos x.isLt
          have hs : mtreeOff kids s.val ≤ x.val ∧ x.val < mtreeOff kids (s.val + 1) := mtreeFindKid_spec kids x.val hx_pos x.isLt
          let u : Fin (kids s).points := ⟨x.val - mtreeOff kids s.val, mtreeFindKid_lt_kid kids x.val hx_pos x.isLt⟩
          rw [hF_at s u x (by dsimp [u]; omega), mtreeBlockMin_at_eq kids ⟨0, hm⟩ x s u (by dsimp [u]; omega)]
          have hoff_pos := mtreeOff_pos kids s.val
          by_cases hsm : s.val < m
          · rw [dif_pos hsm, hbm_gap s.val hsm _]
            have hnotm : ¬ (m - 0 ≤ s.val) := by omega
            simp only [Fin.val_zero, hnotm, false_and, ↓reduceIte]
            omega
          · rw [dif_neg hsm]
            have hs_eq : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := s.isLt; omega)
            let u' : Fin (kids ⟨m, Nat.lt_succ_self m⟩).points := u.cast (by rw [hs_eq])
            rw [hbm_rest _]
            have hle_m : m - (⟨0, hm⟩ : Fin m).val ≤ s.val := by dsimp; omega
            simp only [hle_m, true_and]
            have hbm_iff : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) ((headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) u').cast (expand_points _).symm) = 0 ↔
                mtreeBlockMin (kids ⟨m, Nat.lt_succ_self m⟩) ⟨0, hm⟩ u' = 0 := by
              have hkid_pos : 0 < (kids ⟨m, Nat.lt_succ_self m⟩).points :=
                Nat.lt_of_le_of_lt (Nat.zero_le u'.val) u'.isLt
              have ih_m := (ih ⟨m, Nat.lt_succ_self m⟩).1 ⟨0, hm⟩ u' ⟨0, hkid_pos⟩
              rw [decomposeLevel_zero_part_eq hm, divOfMTree_part_eq] at ih_m
              have h0_head : headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) ⟨0, hkid_pos⟩ =
                  ⟨0, Nat.mul_pos hm hkid_pos⟩ := by
                have h0mem : (⟨0, Nat.mul_pos hm hkid_pos⟩ : Fin _) ∈ chunkHeads (m := m) (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1 := by
                  rw [mem_chunkHeads_iff]
                  have : ((divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part ⟨0, Nat.mul_pos hm hkid_pos⟩).filter (· < ⟨0, Nat.mul_pos hm hkid_pos⟩) = ∅ := by
                    ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                    intro _ hlt; have : z.val < 0 := hlt; omega
                  rw [this, Finset.card_empty]; exact dvd_zero m
                have h0r : (⟨0, Nat.mul_pos hm hkid_pos⟩ : Fin _) ∈ Set.range (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩))) := by
                  dsimp [headEmb]; rw [Finset.range_orderEmbOfFin]; exact h0mem
                obtain ⟨q, hq⟩ := h0r
                have hle : headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) ⟨0, hkid_pos⟩ ≤
                    headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) q :=
                  (headEmb hm _).monotone (Fin.le_def.2 (Nat.zero_le q.val))
                rw [hq] at hle
                exact Fin.ext (Nat.eq_zero_of_le_zero hle)
              rw [h0_head, hmin_rest_zero (Nat.mul_pos hm hkid_pos),
                  mtreeBlockMin_zero_of_pos _ _ hkid_pos] at ih_m
              exact ih_m
            rw [hmt_cast ⟨0, hm⟩ ⟨m, Nat.lt_succ_self m⟩ s hs_eq.symm u] at hbm_iff
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd (hbm_iff.1 h1) h2
            · exact absurd (hbm_iff.2 h2) h1
            · exact ⟨fun h => by omega, fun h => by omega⟩
      by_cases hi0 : mtreeBlockMin d ⟨0, hm⟩ i = 0
      · rw [hi0, (hzero_0 i).2 hi0, eq_comm, hzero_0 j]; exact eq_comm
      · by_cases hj0 : mtreeBlockMin d ⟨0, hm⟩ j = 0
        · rw [hj0, (hzero_0 j).2 hj0, hzero_0 i]
        · have hipos : 0 < i.val := by
            by_contra h; have hz : i.val = 0 := by omega
            exact hi0 (by simp [d, mtreeBlockMin, hz])
          have hjpos : 0 < j.val := by
            by_contra h; have hz : j.val = 0 := by omega
            exact hj0 (by simp [d, mtreeBlockMin, hz])
          obtain ⟨si, hsi_def⟩ : ∃ s, mtreeFindKid kids i.val hipos i.isLt = s := ⟨_, rfl⟩
          obtain ⟨sj, hsj_def⟩ : ∃ s, mtreeFindKid kids j.val hjpos j.isLt = s := ⟨_, rfl⟩
          have hsi : mtreeOff kids si.val ≤ i.val ∧ i.val < mtreeOff kids (si.val + 1) :=
            hsi_def ▸ mtreeFindKid_spec kids i.val hipos i.isLt
          have hsj : mtreeOff kids sj.val ≤ j.val ∧ j.val < mtreeOff kids (sj.val + 1) :=
            hsj_def ▸ mtreeFindKid_spec kids j.val hjpos j.isLt
          have hui_lt : i.val - mtreeOff kids si.val < (kids si).points :=
            hsi_def ▸ mtreeFindKid_lt_kid kids i.val hipos i.isLt
          have huj_lt : j.val - mtreeOff kids sj.val < (kids sj).points :=
            hsj_def ▸ mtreeFindKid_lt_kid kids j.val hjpos j.isLt
          let ui : Fin (kids si).points := ⟨i.val - mtreeOff kids si.val, hui_lt⟩
          let uj : Fin (kids sj).points := ⟨j.val - mtreeOff kids sj.val, huj_lt⟩
          rw [hF_at si ui i (by dsimp [ui]; omega), hF_at sj uj j (by dsimp [uj]; omega)]
          have hni := mtreeBlockMin_at_eq kids ⟨0, hm⟩ i si ui (by dsimp [ui]; omega)
          have hnj := mtreeBlockMin_at_eq kids ⟨0, hm⟩ j sj uj (by dsimp [uj]; omega)
          have hni' : mtreeBlockMin d ⟨0, hm⟩ i = mtreeOff kids si.val + mtreeBlockMin (kids si) ⟨0, hm⟩ ui := by
            split_ifs at hni; exact absurd hni hi0; exact hni
          have hnj' : mtreeBlockMin d ⟨0, hm⟩ j = mtreeOff kids sj.val + mtreeBlockMin (kids sj) ⟨0, hm⟩ uj := by
            split_ifs at hnj; exact absurd hnj hj0; exact hnj
          by_cases hseq : si = sj
          · clear hsi_def hsj_def; subst sj
            rw [hni', hnj']
            by_cases hsm : si.val < m
            · rw [dif_pos hsm, dif_pos hsm]
              let s' : Fin (m + 1) := ⟨si.val, by omega⟩
              have hs' : s' = si := Fin.ext rfl
              rw [hpart_gap si.val hsm _, hpart_gap si.val hsm _, Finset.map_inj]
              have ih_s := (ih s').1 ⟨0, hm⟩ (ui.cast (by rw [hs'])) (uj.cast (by rw [hs']))
              rw [decomposeLevel_zero_part_eq hm] at ih_s
              rw [ih_s, hmt_cast ⟨0, hm⟩ s' si hs' ui, hmt_cast ⟨0, hm⟩ s' si hs' uj]
              omega
            · rw [dif_neg hsm, dif_neg hsm]
              have hs_eq : si = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := si.isLt; omega)
              have hiB0 : τ.1.1.part (embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (ui.cast (by rw [hs_eq])))) ≠ B0 := by
                have := mt (hzero_0 i).1 hi0
                rwa [hF_at si ui i (by dsimp [ui]; omega), dif_neg hsm] at this
              have hjB0 : τ.1.1.part (embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (uj.cast (by rw [hs_eq])))) ≠ B0 := by
                have := mt (hzero_0 j).1 hj0
                rwa [hF_at si uj j (by dsimp [uj]; omega), dif_neg hsm] at this
              have hui_nz : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) ((headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (ui.cast (by rw [hs_eq]))).cast (expand_points _).symm) ≠ 0 := by
                intro h0; apply hiB0
                rw [part_eq_part_iff, hmem_B0, hbm_rest _, if_pos h0]
              have huj_nz : treeBlockMin (expand (kids ⟨m, Nat.lt_succ_self m⟩)) ((headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (uj.cast (by rw [hs_eq]))).cast (expand_points _).symm) ≠ 0 := by
                intro h0; apply hjB0
                rw [part_eq_part_iff, hmem_B0, hbm_rest _, if_pos h0]
              rw [hpart_rest_nz _ hui_nz, hpart_rest_nz _ huj_nz, Finset.map_inj]
              have ih_m := (ih ⟨m, Nat.lt_succ_self m⟩).1 ⟨0, hm⟩ (ui.cast (by rw [hs_eq])) (uj.cast (by rw [hs_eq]))
              rw [decomposeLevel_zero_part_eq hm] at ih_m
              rw [ih_m, hmt_cast ⟨0, hm⟩ ⟨m, Nat.lt_succ_self m⟩ si hs_eq.symm ui,
                  hmt_cast ⟨0, hm⟩ ⟨m, Nat.lt_succ_self m⟩ si hs_eq.symm uj]
              omega
          · -- Different kids si ≠ sj, both non-zero: both sides FALSE!
            have hr_i : mtreeOff kids si.val ≤ mtreeBlockMin d ⟨0, hm⟩ i ∧ mtreeBlockMin d ⟨0, hm⟩ i < mtreeOff kids (si.val + 1) :=
              hsi_def ▸ (mtreeBlockMin_pos_range kids ⟨0, hm⟩ i hipos).resolve_left hi0
            have hr_j : mtreeOff kids sj.val ≤ mtreeBlockMin d ⟨0, hm⟩ j ∧ mtreeBlockMin d ⟨0, hm⟩ j < mtreeOff kids (sj.val + 1) :=
              hsj_def ▸ (mtreeBlockMin_pos_range kids ⟨0, hm⟩ j hjpos).resolve_left hj0
            have hne_rhs : mtreeBlockMin d ⟨0, hm⟩ i ≠ mtreeBlockMin d ⟨0, hm⟩ j := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hseq) with hlt | hgt
              · have := mtreeOff_mono kids (show si.val + 1 ≤ sj.val by omega); omega
              · have := mtreeOff_mono kids (show sj.val + 1 ≤ si.val by omega); omega
            have hne_lhs : τ.1.1.part (if hsm : si.val < m then
                  embGap si.val hsm (headEmb hm (divOfMTree (kids ⟨si.val, by omega⟩)) (ui.cast (by congr 1)))
                else
                  embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (ui.cast (by
                    have : si = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := si.isLt; omega); rw [this])))) ≠
                τ.1.1.part (if hsm : sj.val < m then
                  embGap sj.val hsm (headEmb hm (divOfMTree (kids ⟨sj.val, by omega⟩)) (uj.cast (by congr 1)))
                else
                  embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (uj.cast (by
                    have : sj = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := sj.isLt; omega); rw [this])))) := by
              intro hpeq
              rw [divOfMTree_part_eq] at hpeq
              by_cases hsi_m : si.val < m <;> by_cases hsj_m : sj.val < m <;>
                simp only [hsi_m, hsj_m, ↓reduceDIte] at hpeq
              · rw [hbm_gap si.val hsi_m _, hbm_gap sj.val hsj_m _] at hpeq
                have hli := treeBlockMin_lt (expand (kids ⟨si.val, by omega⟩))
                  ((headEmb hm (divOfMTree (kids ⟨si.val, by omega⟩)) (ui.cast (by congr 1))).cast (expand_points _).symm)
                have hlj := treeBlockMin_lt (expand (kids ⟨sj.val, by omega⟩))
                  ((headEmb hm (divOfMTree (kids ⟨sj.val, by omega⟩)) (uj.cast (by congr 1))).cast (expand_points _).symm)
                have hepi := expand_points (kids ⟨si.val, by omega⟩)
                have hepj := expand_points (kids ⟨sj.val, by omega⟩)
                have h1 := hoff.2.1 si.val hsi_m; have h2 := hoff.2.1 sj.val hsj_m
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hseq) with hlt | hgt
                · have := clOff_mono (expandKids kids) m (show si.val + 1 ≤ sj.val by omega); omega
                · have := clOff_mono (expandKids kids) m (show sj.val + 1 ≤ si.val by omega); omega
              · rw [hbm_gap si.val hsi_m _, hbm_rest _] at hpeq
                have hli := treeBlockMin_lt (expand (kids ⟨si.val, by omega⟩))
                  ((headEmb hm (divOfMTree (kids ⟨si.val, by omega⟩)) (ui.cast (by congr 1))).cast (expand_points _).symm)
                have hepi := expand_points (kids ⟨si.val, by omega⟩)
                have h1 := hoff.2.1 si.val hsi_m
                have := clOff_mono (expandKids kids) m (show si.val + 1 ≤ m by omega)
                split_ifs at hpeq <;> omega
              · rw [hbm_rest _, hbm_gap sj.val hsj_m _] at hpeq
                have hlj := treeBlockMin_lt (expand (kids ⟨sj.val, by omega⟩))
                  ((headEmb hm (divOfMTree (kids ⟨sj.val, by omega⟩)) (uj.cast (by congr 1))).cast (expand_points _).symm)
                have hepj := expand_points (kids ⟨sj.val, by omega⟩)
                have h2 := hoff.2.1 sj.val hsj_m
                have := clOff_mono (expandKids kids) m (show sj.val + 1 ≤ m by omega)
                split_ifs at hpeq <;> omega
              · exact hseq (Fin.ext (by have := si.isLt; have := sj.isLt; omega))
            exact iff_of_false hne_lhs hne_rhs
    · -- r.val > 0, so k = m - r.val satisfies 1 ≤ k < m!
      have hr_pos : 0 < r.val := by omega
      let k := m - r.val
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hkm : k < m := by dsimp [k]; omega
      have hr_eq : (⟨m - k, by omega⟩ : Fin m) = r := Fin.ext (by dsimp [k]; omega)
      rw [decomposeLevel_pos_part_eq hm τ r hr_pos i j]
      by_cases hi0 : mtreeBlockMin d r i = 0
      · have hgi : gapSignature (m := m) τ.1.1 k (headEmb hm τ i) = ∅ :=
          (hgap_empty k hk1 hkm i).2 (hr_eq.symm ▸ hi0)
        rw [hi0, hgi, eq_comm, hgap_empty k hk1 hkm j, hr_eq]; exact eq_comm
      · by_cases hj0 : mtreeBlockMin d r j = 0
        · have hgj : gapSignature (m := m) τ.1.1 k (headEmb hm τ j) = ∅ :=
            (hgap_empty k hk1 hkm j).2 (hr_eq.symm ▸ hj0)
          rw [hj0, hgj, hgap_empty k hk1 hkm i, hr_eq]
        · have hipos : 0 < i.val := by
            by_contra h; have hz : i.val = 0 := by omega
            exact hi0 (by simp [d, mtreeBlockMin, hz])
          have hjpos : 0 < j.val := by
            by_contra h; have hz : j.val = 0 := by omega
            exact hj0 (by simp [d, mtreeBlockMin, hz])
          obtain ⟨si, hsi_def⟩ : ∃ s, mtreeFindKid kids i.val hipos i.isLt = s := ⟨_, rfl⟩
          obtain ⟨sj, hsj_def⟩ : ∃ s, mtreeFindKid kids j.val hjpos j.isLt = s := ⟨_, rfl⟩
          have hsi : mtreeOff kids si.val ≤ i.val ∧ i.val < mtreeOff kids (si.val + 1) :=
            hsi_def ▸ mtreeFindKid_spec kids i.val hipos i.isLt
          have hsj : mtreeOff kids sj.val ≤ j.val ∧ j.val < mtreeOff kids (sj.val + 1) :=
            hsj_def ▸ mtreeFindKid_spec kids j.val hjpos j.isLt
          have hui_lt : i.val - mtreeOff kids si.val < (kids si).points :=
            hsi_def ▸ mtreeFindKid_lt_kid kids i.val hipos i.isLt
          have huj_lt : j.val - mtreeOff kids sj.val < (kids sj).points :=
            hsj_def ▸ mtreeFindKid_lt_kid kids j.val hjpos j.isLt
          let ui : Fin (kids si).points := ⟨i.val - mtreeOff kids si.val, hui_lt⟩
          let uj : Fin (kids sj).points := ⟨j.val - mtreeOff kids sj.val, huj_lt⟩
          have hni := mtreeBlockMin_at_eq kids r i si ui (by dsimp [ui]; omega)
          have hnj := mtreeBlockMin_at_eq kids r j sj uj (by dsimp [uj]; omega)
          have hni' : mtreeBlockMin d r i = mtreeOff kids si.val + mtreeBlockMin (kids si) r ui := by
            split_ifs at hni; exact absurd hni hi0; exact hni
          have hnj' : mtreeBlockMin d r j = mtreeOff kids sj.val + mtreeBlockMin (kids sj) r uj := by
            split_ifs at hnj; exact absurd hnj hj0; exact hnj
          rw [hhead i, hhead j, hF_at si ui i (by dsimp [ui]; omega), hF_at sj uj j (by dsimp [uj]; omega)]
          by_cases hseq : si = sj
          · clear hsi_def hsj_def; subst sj
            rw [hni', hnj']
            by_cases hsm : si.val < m
            · rw [dif_pos hsm, dif_pos hsm]
              let s' : Fin (m + 1) := ⟨si.val, by omega⟩
              have hs' : s' = si := Fin.ext rfl
              let ui' : Fin (kids s').points := ui.cast (by rw [hs'])
              let uj' : Fin (kids s').points := uj.cast (by rw [hs'])
              rw [hgapSig_at_gap k hk1 hkm si.val hsm _, hgapSig_at_gap k hk1 hkm si.val hsm _]
              -- Disjointness of {(B0, si+1)} from image of local gapSignature (since 0 ∈ B0 and 0 ∉ embGap)
              have hnotB0 : ∀ (S : Finset (Finset (Fin (m * (kids s').points)) × ℕ)),
                  (B0, si.val + 1) ∉ S.image (fun p => (p.1.map (embGap si.val hsm), p.2)) := by
                intro S hmem
                obtain ⟨⟨B', c'⟩, _, hpeq⟩ := Finset.mem_image.1 hmem
                have hB0 : B'.map (embGap si.val hsm) = B0 := (Prod.mk.inj hpeq).1
                have hx0_in : x0 ∈ B'.map (embGap si.val hsm) := hB0.symm ▸ mem_part_self _ x0
                obtain ⟨w, _, hw⟩ := Finset.mem_map.1 hx0_in
                have := congrArg Fin.val hw; rw [hembGap_val si.val hsm] at this; simp only [x0] at this; omega
              have himg_inj : Function.Injective (fun p : Finset (Fin (m * (kids s').points)) × ℕ => (p.1.map (embGap si.val hsm), p.2)) := by
                rintro ⟨B₁, c₁⟩ ⟨B₂, c₂⟩ h
                obtain ⟨hB, hc⟩ := Prod.mk.inj h
                exact Prod.ext (Finset.map_injective (embGap si.val hsm) hB) hc
              have hunion_iff : ∀ (S₁ S₂ : Finset (Finset (Fin (m * (kids s').points)) × ℕ)),
                  ((if si.val < k then {(B0, si.val + 1)} else ∅) ∪ S₁.image (fun p => (p.1.map (embGap si.val hsm), p.2))) =
                  ((if si.val < k then {(B0, si.val + 1)} else ∅) ∪ S₂.image (fun p => (p.1.map (embGap si.val hsm), p.2))) ↔
                  S₁ = S₂ := by
                intro S₁ S₂
                constructor
                · intro h
                  have himg : S₁.image (fun p => (p.1.map (embGap si.val hsm), p.2)) =
                      S₂.image (fun p => (p.1.map (embGap si.val hsm), p.2)) := by
                    ext q
                    have hq := Finset.ext_iff.1 h q
                    by_cases hqB : q = (B0, si.val + 1)
                    · subst hqB; exact iff_of_false (hnotB0 S₁) (hnotB0 S₂)
                    · split_ifs at hq <;> simpa [hqB] using hq
                  ext p
                  have hmp : ∀ (S : Finset (Finset (Fin (m * (kids s').points)) × ℕ)),
                      (p.1.map (embGap si.val hsm), p.2) ∈ S.image (fun q' => (q'.1.map (embGap si.val hsm), q'.2)) ↔ p ∈ S := fun S => by
                    simp only [Finset.mem_image]
                    exact ⟨by rintro ⟨q, hq, heq⟩; rwa [← himg_inj heq], fun hp => ⟨p, hp, rfl⟩⟩
                  rw [← hmp S₁, himg, hmp S₂]
                · rintro rfl; rfl
              rw [hunion_iff]
              have ih_s := (ih s').1 r ui' uj'
              rw [decomposeLevel_pos_part_eq hm _ r hr_pos] at ih_s
              change gapSignature (m := m) _ (m - r.val) _ = gapSignature (m := m) _ (m - r.val) _ ↔ _
              rw [ih_s, hmt_cast r s' si hs' ui, hmt_cast r s' si hs' uj]
              omega
            · rw [dif_neg hsm, dif_neg hsm]
              have hs_eq : si = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := si.isLt; omega)
              let ui' : Fin (kids ⟨m, Nat.lt_succ_self m⟩).points := ui.cast (by rw [hs_eq])
              let uj' : Fin (kids ⟨m, Nat.lt_succ_self m⟩).points := uj.cast (by rw [hs_eq])
              rw [hgapSig_at_rest k hk1 hkm _, hgapSig_at_rest k hk1 hkm _]
              have hr_pos' : 0 < m * (kids ⟨m, Nat.lt_succ_self m⟩).points :=
                Nat.mul_pos hm (Nat.lt_of_le_of_lt (Nat.zero_le ui'.val) ui'.isLt)
              let Br0 := (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)).1.1.part ⟨0, hr_pos'⟩
              let ψ : Finset (Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)) × ℕ →
                  Finset (Fin (m * d.points)) × ℕ :=
                fun p => if p.1 = Br0 then (B0, m + p.2) else (p.1.map embRest, p.2)
              have hψ_inj : Function.Injective ψ := by
                rintro ⟨B₁, c₁⟩ ⟨B₂, c₂⟩ h
                dsimp [ψ] at h
                split_ifs at h with h1 h2 h2
                · obtain ⟨_, hc⟩ := Prod.mk.inj h
                  exact Prod.ext (h1.trans h2.symm) (by omega)
                · exfalso
                  have hB0 : B0 = B₂.map embRest := (Prod.mk.inj h).1
                  have hx0_in : x0 ∈ B₂.map embRest := hB0 ▸ mem_part_self _ x0
                  obtain ⟨w, _, hw⟩ := Finset.mem_map.1 hx0_in
                  have := congrArg Fin.val hw; rw [hembRest_val, hx0_val] at this
                  omega
                · exfalso
                  have hB0 : B₁.map embRest = B0 := (Prod.mk.inj h).1
                  have hx0_in : x0 ∈ B₁.map embRest := hB0.symm ▸ mem_part_self _ x0
                  obtain ⟨w, _, hw⟩ := Finset.mem_map.1 hx0_in
                  have := congrArg Fin.val hw; rw [hembRest_val, hx0_val] at this
                  omega
                · obtain ⟨hB, hc⟩ := Prod.mk.inj h
                  exact Prod.ext (Finset.map_injective embRest hB) hc
              have himg_iff : ∀ (S₁ S₂ : Finset (Finset (Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)) × ℕ)),
                  S₁.image ψ = S₂.image ψ ↔ S₁ = S₂ := fun S₁ S₂ => by
                constructor
                · intro h; ext p
                  have hmp : ∀ (S : Finset (Finset (Fin (m * (kids ⟨m, Nat.lt_succ_self m⟩).points)) × ℕ)),
                      ψ p ∈ S.image ψ ↔ p ∈ S := fun S => by
                    simp only [Finset.mem_image]
                    exact ⟨fun ⟨q, hq, heq⟩ => hψ_inj heq ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
                  rw [← hmp S₁, h, hmp S₂]
                · rintro rfl; rfl
              change (gapSignature (m := m) _ k _).image ψ = (gapSignature (m := m) _ k _).image ψ ↔ _
              rw [himg_iff]
              have ih_m := (ih ⟨m, Nat.lt_succ_self m⟩).1 r ui' uj'
              rw [decomposeLevel_pos_part_eq hm _ r hr_pos] at ih_m
              change gapSignature (m := m) _ (m - r.val) _ = gapSignature (m := m) _ (m - r.val) _ ↔ _
              rw [ih_m, hmt_cast r ⟨m, Nat.lt_succ_self m⟩ si hs_eq.symm ui,
                  hmt_cast r ⟨m, Nat.lt_succ_self m⟩ si hs_eq.symm uj]
              omega
          · -- Different kids si ≠ sj, both non-zero: both sides FALSE!
            have hr_i : mtreeOff kids si.val ≤ mtreeBlockMin d r i ∧ mtreeBlockMin d r i < mtreeOff kids (si.val + 1) :=
              hsi_def ▸ (mtreeBlockMin_pos_range kids r i hipos).resolve_left hi0
            have hr_j : mtreeOff kids sj.val ≤ mtreeBlockMin d r j ∧ mtreeBlockMin d r j < mtreeOff kids (sj.val + 1) :=
              hsj_def ▸ (mtreeBlockMin_pos_range kids r j hjpos).resolve_left hj0
            have hne_rhs : mtreeBlockMin d r i ≠ mtreeBlockMin d r j := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hseq) with hlt | hgt
              · have := mtreeOff_mono kids (show si.val + 1 ≤ sj.val by omega); omega
              · have := mtreeOff_mono kids (show sj.val + 1 ≤ si.val by omega); omega
            have hgi_ne : (gapSignature (m := m) τ.1.1 k (F i)).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              have := (hgap_empty k hk1 hkm i).1 (by rw [hhead i]; exact he)
              rw [hr_eq] at this; exact hi0 this
            have hne_lhs : gapSignature (m := m) τ.1.1 k (if hsm : si.val < m then
                  embGap si.val hsm (headEmb hm (divOfMTree (kids ⟨si.val, by omega⟩)) (ui.cast (by congr 1)))
                else
                  embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (ui.cast (by
                    have : si = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := si.isLt; omega); rw [this])))) ≠
                gapSignature (m := m) τ.1.1 k (if hsm : sj.val < m then
                  embGap sj.val hsm (headEmb hm (divOfMTree (kids ⟨sj.val, by omega⟩)) (uj.cast (by congr 1)))
                else
                  embRest (headEmb hm (divOfMTree (kids ⟨m, Nat.lt_succ_self m⟩)) (uj.cast (by
                    have : sj = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := sj.isLt; omega); rw [this])))) := by
              intro hgeq
              rw [hF_at si ui i (by dsimp [ui]; omega)] at hgi_ne
              obtain ⟨⟨B, c⟩, hBc_i⟩ := hgi_ne
              have hBc_j : (B, c) ∈ gapSignature (m := m) τ.1.1 k _ := hgeq ▸ hBc_i
              by_cases hsi_m : si.val < m <;> by_cases hsj_m : sj.val < m <;>
                simp only [hsi_m, hsj_m, ↓reduceDIte] at hBc_i hBc_j
              · rw [hgapSig_at_gap k hk1 hkm si.val hsi_m _] at hBc_i
                rw [hgapSig_at_gap k hk1 hkm sj.val hsj_m _] at hBc_j
                rcases Finset.mem_union.1 hBc_i with hi1 | hi2
                · split_ifs at hi1 with hsik
                  · simp only [Finset.mem_singleton, Prod.mk.injEq] at hi1
                    rcases hi1 with ⟨rfl, rfl⟩
                    rcases Finset.mem_union.1 hBc_j with hj1 | hj2
                    · split_ifs at hj1 with hsjk
                      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hj1
                        have := hj1.2; exact hseq (Fin.ext (by omega))
                      · simp at hj1
                    · obtain ⟨⟨B', c'⟩, _, hpeq⟩ := Finset.mem_image.1 hj2
                      have hB0 : B'.map (embGap sj.val hsj_m) = B0 := (Prod.mk.inj hpeq).1
                      have hx0_in : x0 ∈ B'.map (embGap sj.val hsj_m) := hB0.symm ▸ mem_part_self _ x0
                      obtain ⟨w, _, hw⟩ := Finset.mem_map.1 hx0_in
                      have := congrArg Fin.val hw; rw [hembGap_val sj.val hsj_m] at this; simp only [x0] at this; omega
                  · simp at hi1
                · obtain ⟨⟨B', c'⟩, hp, hpeq⟩ := Finset.mem_image.1 hi2
                  rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
                  simp only [gapSignature, Finset.mem_filter, Finset.mem_image] at hp
                  obtain ⟨⟨B'', hB'', hBp⟩, _, _⟩ := hp
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBp
                  obtain ⟨w, hw⟩ := (divOfMTree (kids ⟨si.val, by omega⟩)).1.1.nonempty_of_mem_parts hB''
                  rcases Finset.mem_union.1 hBc_j with hj1 | hj2
                  · split_ifs at hj1 with hsjk
                    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hj1
                      have hx0_in : x0 ∈ B''.map (embGap si.val hsi_m) := hj1.1.symm ▸ mem_part_self _ x0
                      obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hx0_in
                      have := congrArg Fin.val hz; rw [hembGap_val si.val hsi_m] at this; simp only [x0] at this; omega
                    · simp at hj1
                  · obtain ⟨⟨B2, _⟩, _, hpeq2⟩ := Finset.mem_image.1 hj2
                    have hmap_eq : B2.map (embGap sj.val hsj_m) = B''.map (embGap si.val hsi_m) := (Prod.mk.inj hpeq2).1
                    have hw_in : embGap si.val hsi_m w ∈ B2.map (embGap sj.val hsj_m) :=
                      hmap_eq.symm ▸ Finset.mem_map.2 ⟨w, hw, rfl⟩
                    obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hw_in
                    have hval := congrArg Fin.val hz; rw [hembGap_val sj.val hsj_m, hembGap_val si.val hsi_m] at hval
                    have h1 := hoff.2.1 si.val hsi_m; have h2 := hoff.2.1 sj.val hsj_m
                    have hwlt := w.isLt; have hzlt := z.isLt
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hseq) with hlt | hgt
                    · have := clOff_mono (expandKids kids) m (show si.val + 1 ≤ sj.val by omega); omega
                    · have := clOff_mono (expandKids kids) m (show sj.val + 1 ≤ si.val by omega); omega
              · -- si < m, sj = m
                rw [hgapSig_at_gap k hk1 hkm si.val hsi_m _] at hBc_i
                rw [hgapSig_at_rest k hk1 hkm _] at hBc_j
                obtain ⟨⟨B2, c2⟩, _, hpeq2⟩ := Finset.mem_image.1 hBc_j
                rcases Finset.mem_union.1 hBc_i with hi1 | hi2
                · split_ifs at hi1 with hsik
                  · simp only [Finset.mem_singleton, Prod.mk.injEq] at hi1
                    rcases hi1 with ⟨rfl, rfl⟩
                    split_ifs at hpeq2 with hB2
                    · have := (Prod.mk.inj hpeq2).2; omega
                    · have hB0 : B2.map embRest = B0 := (Prod.mk.inj hpeq2).1
                      have hx0_in : x0 ∈ B2.map embRest := hB0.symm ▸ mem_part_self _ x0
                      obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hx0_in
                      have := congrArg Fin.val hz; rw [hembRest_val, hx0_val] at this; omega
                  · simp at hi1
                · obtain ⟨⟨B', c'⟩, hp, hpeq⟩ := Finset.mem_image.1 hi2
                  rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
                  simp only [gapSignature, Finset.mem_filter, Finset.mem_image] at hp
                  obtain ⟨⟨B'', hB'', hBp⟩, _, _⟩ := hp
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBp
                  obtain ⟨w, hw⟩ := (divOfMTree (kids ⟨si.val, by omega⟩)).1.1.nonempty_of_mem_parts hB''
                  split_ifs at hpeq2 with hB2
                  · have hB0 : B0 = B''.map (embGap si.val hsi_m) := (Prod.mk.inj hpeq2).1
                    have hx0_in : x0 ∈ B''.map (embGap si.val hsi_m) := hB0 ▸ mem_part_self _ x0
                    obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hx0_in
                    have := congrArg Fin.val hz; rw [hembGap_val si.val hsi_m] at this; simp only [x0] at this; omega
                  · have hmap_eq : B2.map embRest = B''.map (embGap si.val hsi_m) := (Prod.mk.inj hpeq2).1
                    have hw_in : embGap si.val hsi_m w ∈ B2.map embRest :=
                      hmap_eq.symm ▸ Finset.mem_map.2 ⟨w, hw, rfl⟩
                    obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hw_in
                    have hval := congrArg Fin.val hz; rw [hembRest_val, hembGap_val si.val hsi_m] at hval
                    have hwlt := w.isLt
                    have := hoff.2.1 si.val hsi_m; have := clOff_mono (expandKids kids) m (show si.val + 1 ≤ m by omega); omega
              · -- si = m, sj < m
                rw [hgapSig_at_rest k hk1 hkm _] at hBc_i
                rw [hgapSig_at_gap k hk1 hkm sj.val hsj_m _] at hBc_j
                obtain ⟨⟨B1, c1⟩, _, hpeq1⟩ := Finset.mem_image.1 hBc_i
                rcases Finset.mem_union.1 hBc_j with hj1 | hj2
                · split_ifs at hj1 with hsjk
                  · simp only [Finset.mem_singleton, Prod.mk.injEq] at hj1
                    rcases hj1 with ⟨rfl, rfl⟩
                    split_ifs at hpeq1 with hB1
                    · have := (Prod.mk.inj hpeq1).2; omega
                    · have hB0 : B1.map embRest = B0 := (Prod.mk.inj hpeq1).1
                      have hx0_in : x0 ∈ B1.map embRest := hB0.symm ▸ mem_part_self _ x0
                      obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hx0_in
                      have := congrArg Fin.val hz; rw [hembRest_val, hx0_val] at this; omega
                  · simp at hj1
                · obtain ⟨⟨B2, c2⟩, hp2, hpeq2⟩ := Finset.mem_image.1 hj2
                  rcases Prod.mk.inj hpeq2 with ⟨rfl, rfl⟩
                  simp only [gapSignature, Finset.mem_filter, Finset.mem_image] at hp2
                  obtain ⟨⟨B'', hB'', hBp⟩, _, _⟩ := hp2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBp
                  obtain ⟨w, hw⟩ := (divOfMTree (kids ⟨sj.val, by omega⟩)).1.1.nonempty_of_mem_parts hB''
                  split_ifs at hpeq1 with hB1
                  · have hB0 : B0 = B''.map (embGap sj.val hsj_m) := (Prod.mk.inj hpeq1).1
                    have hx0_in : x0 ∈ B''.map (embGap sj.val hsj_m) := hB0 ▸ mem_part_self _ x0
                    obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hx0_in
                    have := congrArg Fin.val hz; rw [hembGap_val sj.val hsj_m] at this; simp only [x0] at this; omega
                  · have hmap_eq : B1.map embRest = B''.map (embGap sj.val hsj_m) := (Prod.mk.inj hpeq1).1
                    have hw_in : embGap sj.val hsj_m w ∈ B1.map embRest :=
                      hmap_eq.symm ▸ Finset.mem_map.2 ⟨w, hw, rfl⟩
                    obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hw_in
                    have hval := congrArg Fin.val hz; rw [hembRest_val, hembGap_val sj.val hsj_m] at hval
                    have hwlt := w.isLt
                    have := hoff.2.1 sj.val hsj_m; have := clOff_mono (expandKids kids) m (show sj.val + 1 ≤ m by omega); omega
              · exact hseq (Fin.ext (by have := si.isLt; have := sj.isLt; omega))
            exact iff_of_false hne_lhs hne_rhs

lemma decompose_divOfMTree {m : ℕ} (hm : 0 < m) (d : MTree m) (r : Fin m) :
    decomposeLevel (divOfMTree d) r = ((mtreeToChain d).1 r).1 := by
  rw [ext_iff_part]
  intro i j
  rw [mtreeToChain_part_eq]
  exact (decompose_divOfMTree_aux hm d).1 r i j

/- Section 7: Bijectivity of decomposeLevel and the polynomial identity -/

lemma castPart_mono {a b : ℕ} (h : a = b)
    {σ π : Finpartition (Finset.univ : Finset (Fin a))} (hle : σ ≤ π) :
    castPart h σ ≤ castPart h π := by
  subst h; exact hle

lemma decomposeLevel_eq_of_eq {m n₁ n₂ : ℕ} (h : n₁ = n₂)
    (τ₁ : DivisibleNC m n₁) (τ₂ : DivisibleNC m n₂)
    (heq : castPart (by rw [h]) τ₁.1.1 = τ₂.1.1) (r : Fin m) :
    castPart h (decomposeLevel τ₁ r) = decomposeLevel τ₂ r := by
  subst h
  have hτ : τ₁ = τ₂ := Subtype.ext (Subtype.ext heq)
  subst hτ
  rfl

lemma decomposeLevel_valid {m n : ℕ} (hm : 0 < m) (τ : DivisibleNC m n) :
    (∀ r : Fin m, IsNoncrossing (decomposeLevel τ r)) ∧ Monotone (decomposeLevel τ) := by
  obtain ⟨d, hd, heq⟩ := divOfMTree_surj hm τ
  have hrep : ∀ r : Fin m, decomposeLevel τ r = castPart hd ((mtreeToChain d).1 r).1 := fun r => by
    rw [← decompose_divOfMTree hm d r]
    exact (decomposeLevel_eq_of_eq hd (divOfMTree d) τ heq r).symm
  refine ⟨fun r => ?_, fun r₁ r₂ hr => ?_⟩
  · rw [hrep r]
    exact castPart_isNoncrossing hd ((mtreeToChain d).1 r).2
  · rw [hrep r₁, hrep r₂]
    exact castPart_mono hd ((mtreeToChain d).2 hr)

lemma decomposeLevel_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (decomposeLevel (m := m) (n := n)) := by
  intro τ₁ τ₂ hdec
  obtain ⟨d₁, hd₁, heq₁⟩ := divOfMTree_surj hm τ₁
  obtain ⟨d₂, hd₂, heq₂⟩ := divOfMTree_surj hm τ₂
  have hd_eq : d₁.points = d₂.points := hd₁.trans hd₂.symm
  have hd : d₁ = d₂ := by
    refine mtreeBlockMin_inj d₁ d₂ hd_eq (fun r i j => ?_)
    have h1 := decomposeLevel_eq_of_eq hd₁ (divOfMTree d₁) τ₁ heq₁ r
    have h2 := decomposeLevel_eq_of_eq hd₂ (divOfMTree d₂) τ₂ heq₂ r
    rw [decompose_divOfMTree hm d₁ r] at h1
    rw [decompose_divOfMTree hm d₂ r] at h2
    have h12 : castPart hd₁ ((mtreeToChain d₁).1 r).1 = castPart hd₂ ((mtreeToChain d₂).1 r).1 :=
      h1.trans ((congrFun hdec r).trans h2.symm)
    have hpart := (ext_iff_part _ _).1 h12 (i.cast hd₁) (j.cast hd₁)
    rw [castPart_part_eq, castPart_part_eq, mtreeToChain_part_eq, mtreeToChain_part_eq] at hpart
    simpa using hpart
  subst hd
  exact Subtype.ext (Subtype.ext (heq₁.symm.trans heq₂))

lemma decomposeLevel_surjective {m n : ℕ} (hm : 0 < m) (c : NCChain m n) :
    ∃ τ : DivisibleNC m n, ∀ r : Fin m, decomposeLevel τ r = (c.1 r).1 := by
  let d := chainToMTree m n c
  have hd : d.points = n := chainToMTree_points m n c
  let τ : DivisibleNC m n :=
    ⟨⟨castPart (by rw [hd]) (divOfMTree d).1.1,
      castPart_isNoncrossing (by rw [hd]) (divOfMTree d).1.2⟩,
     castPart_divisible (by rw [hd]) (divOfMTree d).2⟩
  refine ⟨τ, fun r => ?_⟩
  have h1 := decomposeLevel_eq_of_eq hd (divOfMTree d) τ rfl r
  rw [decompose_divOfMTree hm d r] at h1
  rw [← h1, ext_iff_part]
  intro i j
  rw [castPart_part_eq, mtreeToChain_part_eq]
  exact mtreeToChain_chainToMTree m n c r i j

noncomputable def decomposeEquiv {m n : ℕ} (hm : 0 < m) : DivisibleNC m n ≃ NCChain m n :=
  Equiv.ofBijective
    (fun τ => ⟨fun r => ⟨decomposeLevel τ r, (decomposeLevel_valid hm τ).1 r⟩,
      (decomposeLevel_valid hm τ).2⟩)
    ⟨fun τ₁ τ₂ h => decomposeLevel_injective hm (funext fun r =>
        congrArg (fun x : NCChain m n => (x.1 r).1) h),
     fun c => by
       obtain ⟨τ, hτ⟩ := decomposeLevel_surjective hm c
       exact ⟨τ, Subtype.ext (funext fun r => Subtype.ext (hτ r))⟩⟩

/-- Pull back a partition `σ ≤ π` onto a single block `B ∈ π.parts` along `B.orderEmbOfFin rfl`. -/
noncomputable def blockPullback {n : ℕ} (σ : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) : Finpartition (Finset.univ : Finset (Fin B.card)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (fun i : Fin B.card => σ.part (B.orderEmbOfFin rfl i)))

lemma blockPullback_part_eq {n : ℕ} (σ : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) (i j : Fin B.card) :
    (blockPullback σ B).part i = (blockPullback σ B).part j ↔
      σ.part (B.orderEmbOfFin rfl i) = σ.part (B.orderEmbOfFin rfl j) := by
  classical
  exact ofSetoid_ker_part_eq (fun k : Fin B.card => σ.part (B.orderEmbOfFin rfl k)) i j

lemma blockPullback_isNoncrossing {n : ℕ} {σ : Finpartition (Finset.univ : Finset (Fin n))}
    (hnc : IsNoncrossing σ) (B : Finset (Fin n)) :
    IsNoncrossing (blockPullback σ B) := by
  rw [isNoncrossing_iff_part] at hnc ⊢
  intro a b c d hab hbc hcd hac hbd
  rw [blockPullback_part_eq] at hac hbd ⊢
  exact hnc _ _ _ _
    ((B.orderEmbOfFin rfl).strictMono hab)
    ((B.orderEmbOfFin rfl).strictMono hbc)
    ((B.orderEmbOfFin rfl).strictMono hcd) hac hbd

lemma blockPullback_mono {n : ℕ} {σ₁ σ₂ : Finpartition (Finset.univ : Finset (Fin n))}
    (hle : σ₁ ≤ σ₂) (B : Finset (Fin n)) :
    blockPullback σ₁ B ≤ blockPullback σ₂ B := by
  rw [le_iff_part] at hle ⊢
  intro i j hij
  rw [blockPullback_part_eq] at hij ⊢
  exact hle _ _ hij

/-- Assemble a refinement of `π` from partitions `f B` on each block `B ∈ π.parts`. -/
noncomputable def blockAssemble {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (f : (B : π.parts) → Finpartition (Finset.univ : Finset (Fin B.1.card))) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  let key : Fin n → Sigma (fun B : π.parts => Finset (Fin B.1.card)) := fun x =>
    let B : π.parts := ⟨π.part x, part_mem_univ π x⟩
    let idx : Fin B.1.card := ⟨(B.1.filter (· < x)).card,
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, mem_part_self π x, lt_irrefl x⟩)⟩
    ⟨B, (f B).part idx⟩
  exact Finpartition.ofSetoid (Setoid.ker key)

lemma orderEmbOfFin_rank {N : ℕ} (B : Finset (Fin N)) (x : Fin N) (hx : x ∈ B) :
    B.orderEmbOfFin rfl ⟨(B.filter (· < x)).card,
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)⟩ = x := by
  have hxR : x ∈ Set.range (B.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨j, rfl⟩ := hxR
  congr 1
  exact Fin.ext (card_filter_lt_orderEmb B j)

lemma blockAssemble_part_eq {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (f : (B : π.parts) → Finpartition (Finset.univ : Finset (Fin B.1.card))) (x y : Fin n) :
    (blockAssemble π f).part x = (blockAssemble π f).part y ↔
      ∃ (hB : π.part x = π.part y),
        let B : π.parts := ⟨π.part x, part_mem_univ π x⟩
        let ix : Fin B.1.card := ⟨(B.1.filter (· < x)).card,
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, mem_part_self π x, lt_irrefl x⟩)⟩
        let iy : Fin B.1.card := ⟨(B.1.filter (· < y)).card,
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨y, by change y ∈ π.part x; rw [hB]; exact mem_part_self π y, lt_irrefl y⟩)⟩
        (f B).part ix = (f B).part iy := by
  classical
  change (Finpartition.ofSetoid (Setoid.ker _)).part x = (Finpartition.ofSetoid (Setoid.ker _)).part y ↔ _
  rw [ofSetoid_ker_part_eq]
  constructor
  · intro h
    have hB : π.part x = π.part y := congrArg (fun p => p.1.1) h
    refine ⟨hB, ?_⟩
    have hsub : ∀ (B₁ B₂ : π.parts) (hBeq : B₁ = B₂)
        (S₁ : Finset (Fin B₁.1.card)) (S₂ : Finset (Fin B₂.1.card)),
        (⟨B₁, S₁⟩ : Sigma (fun B : π.parts => Finset (Fin B.1.card))) = ⟨B₂, S₂⟩ →
        ∀ (i₁ : Fin B₁.1.card) (i₂ : Fin B₂.1.card),
        (f B₁).part i₁ = S₁ → (f B₂).part i₂ = S₂ →
        (f B₁).part i₁ = (f B₁).part (i₂.cast (by rw [hBeq])) := by
      rintro B₁ _ rfl S₁ S₂ hS i₁ i₂ rfl rfl
      exact eq_of_heq (Sigma.mk.inj hS).2
    have hBsub : (⟨π.part x, part_mem_univ π x⟩ : π.parts) = ⟨π.part y, part_mem_univ π y⟩ := Subtype.ext hB
    have hres := hsub _ _ hBsub _ _ h _ _ rfl rfl
    convert hres using 2
    exact Fin.ext (by simp [hB])
  · rintro ⟨hB, hpart⟩
    have hBsub : (⟨π.part x, part_mem_univ π x⟩ : π.parts) = ⟨π.part y, part_mem_univ π y⟩ := Subtype.ext hB
    have hgen : ∀ (B₁ B₂ : π.parts) (hBeq : B₁ = B₂)
        (i₁ : Fin B₁.1.card) (i₂ : Fin B₂.1.card),
        (f B₁).part i₁ = (f B₁).part (i₂.cast (by rw [hBeq])) →
        (⟨B₁, (f B₁).part i₁⟩ : Sigma (fun B : π.parts => Finset (Fin B.1.card))) =
          ⟨B₂, (f B₂).part i₂⟩ := by
      rintro B₁ _ rfl i₁ i₂ h
      exact Sigma.ext rfl (heq_of_eq h)
    refine hgen _ _ hBsub _ _ ?_
    convert hpart using 2
    exact Fin.ext (by simp [hB])

lemma blockAssemble_le {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (f : (B : π.parts) → Finpartition (Finset.univ : Finset (Fin B.1.card))) :
    blockAssemble π f ≤ π := by
  rw [le_iff_part]
  intro x y hxy
  exact ((blockAssemble_part_eq π f x y).1 hxy).1

lemma blockAssemble_isNoncrossing {n : ℕ} (π : NC n)
    (f : (B : π.1.parts) → NC B.1.card) :
    IsNoncrossing (blockAssemble π.1 (fun B => (f B).1)) := by
  rw [isNoncrossing_iff_part]
  intro a b c d hab hbc hcd hac hbd
  obtain ⟨hacπ, hacf⟩ := (blockAssemble_part_eq π.1 (fun B => (f B).1) a c).1 hac
  obtain ⟨hbdπ, hbdf⟩ := (blockAssemble_part_eq π.1 (fun B => (f B).1) b d).1 hbd
  have habπ : π.1.part a = π.1.part b := (isNoncrossing_iff_part π.1).1 π.2 a b c d hab hbc hcd hacπ hbdπ
  rw [blockAssemble_part_eq]
  refine ⟨habπ, ?_⟩
  let B : π.1.parts := ⟨π.1.part a, part_mem_univ π.1 a⟩
  have hlt_card : ∀ {x y : Fin n} (hx : x ∈ B.1) (hy : y ∈ B.1),
      x < y → (B.1.filter (· < x)).card < (B.1.filter (· < y)).card := by
    intro x y hx hy hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hxy⟩
    · intro heq
      have hx_in : x ∈ B.1.filter (· < y) := Finset.mem_filter.2 ⟨hx, hxy⟩
      rw [← heq, Finset.mem_filter] at hx_in
      exact lt_irrefl x hx_in.2
  have haB : a ∈ B.1 := mem_part_self π.1 a
  have hbB : b ∈ B.1 := by change b ∈ π.1.part a; rw [habπ]; exact mem_part_self π.1 b
  have hcB : c ∈ B.1 := by change c ∈ π.1.part a; rw [hacπ]; exact mem_part_self π.1 c
  have hdB : d ∈ B.1 := by change d ∈ π.1.part a; rw [habπ, hbdπ]; exact mem_part_self π.1 d
  let ia : Fin B.1.card := ⟨(B.1.filter (· < a)).card, Finset.card_lt_card (Finset.filter_ssubset.2 ⟨a, haB, lt_irrefl a⟩)⟩
  let ib : Fin B.1.card := ⟨(B.1.filter (· < b)).card, Finset.card_lt_card (Finset.filter_ssubset.2 ⟨b, hbB, lt_irrefl b⟩)⟩
  let ic : Fin B.1.card := ⟨(B.1.filter (· < c)).card, Finset.card_lt_card (Finset.filter_ssubset.2 ⟨c, hcB, lt_irrefl c⟩)⟩
  let id' : Fin B.1.card := ⟨(B.1.filter (· < d)).card, Finset.card_lt_card (Finset.filter_ssubset.2 ⟨d, hdB, lt_irrefl d⟩)⟩
  have hbdf' : (f B).1.part ib = (f B).1.part id' := by
    have hBeq : (⟨π.1.part b, part_mem_univ π.1 b⟩ : π.1.parts) = B := Subtype.ext habπ.symm
    have htrans : ∀ (B₁ B₂ : π.1.parts), B₁ = B₂ →
        ∀ (x₁ y₁ : Fin B₁.1.card) (x₂ y₂ : Fin B₂.1.card),
        x₁.val = x₂.val → y₁.val = y₂.val →
        (f B₁).1.part x₁ = (f B₁).1.part y₁ → (f B₂).1.part x₂ = (f B₂).1.part y₂ := by
      rintro _ _ rfl x₁ y₁ x₂ y₂ hx hy h
      have : x₁ = x₂ := Fin.ext hx; have : y₁ = y₂ := Fin.ext hy; subst_vars; exact h
    exact htrans _ B hBeq _ _ ib id' (by simp [B, ib, habπ]) (by simp [B, id', habπ]) hbdf
  exact (isNoncrossing_iff_part (f B).1).1 (f B).2 ia ib ic id'
    (Fin.mk_lt_mk.2 (hlt_card haB hbB hab))
    (Fin.mk_lt_mk.2 (hlt_card hbB hcB hbc))
    (Fin.mk_lt_mk.2 (hlt_card hcB hdB hcd))
    hacf hbdf'

lemma blockAssemble_mono {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {f g : (B : π.parts) → Finpartition (Finset.univ : Finset (Fin B.1.card))}
    (hle : ∀ B, f B ≤ g B) :
    blockAssemble π f ≤ blockAssemble π g := by
  rw [le_iff_part]
  intro x y hxy
  obtain ⟨hB, hf⟩ := (blockAssemble_part_eq π f x y).1 hxy
  rw [blockAssemble_part_eq]
  exact ⟨hB, (le_iff_part _ _).1 (hle _) _ _ hf⟩

lemma blockPullback_blockAssemble {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (f : (B : π.parts) → Finpartition (Finset.univ : Finset (Fin B.1.card)))
    (B : π.parts) :
    blockPullback (blockAssemble π f) B.1 = f B := by
  rw [ext_iff_part]
  intro i j
  rw [blockPullback_part_eq, blockAssemble_part_eq]
  have hiB : B.1.orderEmbOfFin rfl i ∈ B.1 := Finset.orderEmbOfFin_mem B.1 rfl i
  have hjB : B.1.orderEmbOfFin rfl j ∈ B.1 := Finset.orderEmbOfFin_mem B.1 rfl j
  have hpi : π.part (B.1.orderEmbOfFin rfl i) = B.1 := (π.part_eq_iff_mem B.2).2 hiB
  have hpj : π.part (B.1.orderEmbOfFin rfl j) = B.1 := (π.part_eq_iff_mem B.2).2 hjB
  have hBeq : (⟨π.part (B.1.orderEmbOfFin rfl i), part_mem_univ π _⟩ : π.parts) = B := Subtype.ext hpi
  constructor
  · rintro ⟨_, h⟩
    have htrans : ∀ (B₁ B₂ : π.parts), B₁ = B₂ →
        ∀ (x₁ y₁ : Fin B₁.1.card) (x₂ y₂ : Fin B₂.1.card),
        x₁.val = x₂.val → y₁.val = y₂.val →
        (f B₁).part x₁ = (f B₁).part y₁ → (f B₂).part x₂ = (f B₂).part y₂ := by
      rintro _ _ rfl x₁ y₁ x₂ y₂ hx hy h'
      have : x₁ = x₂ := Fin.ext hx; have : y₁ = y₂ := Fin.ext hy; subst_vars; exact h'
    exact htrans _ B hBeq _ _ i j (by simp [hpi, card_filter_lt_orderEmb]) (by simp [hpi, card_filter_lt_orderEmb]) h
  · intro h
    refine ⟨hpi.trans hpj.symm, ?_⟩
    have htrans : ∀ (B₁ B₂ : π.parts), B₁ = B₂ →
        ∀ (x₁ y₁ : Fin B₁.1.card) (x₂ y₂ : Fin B₂.1.card),
        x₁.val = x₂.val → y₁.val = y₂.val →
        (f B₁).part x₁ = (f B₁).part y₁ → (f B₂).part x₂ = (f B₂).part y₂ := by
      rintro _ _ rfl x₁ y₁ x₂ y₂ hx hy h'
      have : x₁ = x₂ := Fin.ext hx; have : y₁ = y₂ := Fin.ext hy; subst_vars; exact h'
    exact htrans B _ hBeq.symm i j _ _ (by simp [hpi, card_filter_lt_orderEmb]) (by simp [hpi, card_filter_lt_orderEmb]) h

lemma blockAssemble_blockPullback {n : ℕ}
    {σ π : Finpartition (Finset.univ : Finset (Fin n))} (hle : σ ≤ π) :
    blockAssemble π (fun B => blockPullback σ B.1) = σ := by
  rw [ext_iff_part]
  intro x y
  rw [blockAssemble_part_eq]
  constructor
  · rintro ⟨hB, h⟩
    rw [blockPullback_part_eq] at h
    rw [orderEmbOfFin_rank (π.part x) x (mem_part_self π x),
        orderEmbOfFin_rank (π.part x) y (hB ▸ mem_part_self π y)] at h
    exact h
  · intro hxy
    have hB : π.part x = π.part y := (le_iff_part σ π).1 hle x y hxy
    refine ⟨hB, ?_⟩
    rw [blockPullback_part_eq,
        orderEmbOfFin_rank (π.part x) x (mem_part_self π x),
        orderEmbOfFin_rank (π.part x) y (hB ▸ mem_part_self π y)]
    exact hxy

lemma blockAssemble_parts_prod {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (f : (B : π.parts) → Finpartition (Finset.univ : Finset (Fin B.1.card)))
    (w : ℕ → MvPolynomial ℕ ℤ) :
    ∏ C ∈ (blockAssemble π f).parts, w C.card =
      ∏ B : π.parts, ∏ C ∈ (f B).parts, w C.card := by
  classical
  -- Map each (B : π.parts) and (C ∈ (f B).parts) to C.map (B.1.orderEmbOfFin rfl).toEmbedding
  let mapB : (B : π.parts) → Finset (Fin B.1.card) → Finset (Fin n) :=
    fun B C => C.map (B.1.orderEmbOfFin rfl).toEmbedding
  have hpart_map : ∀ (B : π.parts) (i : Fin B.1.card),
      (blockAssemble π f).part (B.1.orderEmbOfFin rfl i) = mapB B ((f B).part i) := by
    intro B i
    ext y
    rw [← part_eq_part_iff, blockAssemble_part_eq]
    simp only [mapB, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    have hiB : B.1.orderEmbOfFin rfl i ∈ B.1 := Finset.orderEmbOfFin_mem B.1 rfl i
    have hpi : π.part (B.1.orderEmbOfFin rfl i) = B.1 := (π.part_eq_iff_mem B.2).2 hiB
    constructor
    · rintro ⟨hB, hf⟩
      have hyB : y ∈ B.1 := hpi ▸ (hB ▸ mem_part_self π y)
      have hyR : y ∈ Set.range (B.1.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hyB
      obtain ⟨j, rfl⟩ := hyR
      refine ⟨j, ?_, rfl⟩
      rw [← part_eq_part_iff]
      have hpb := blockPullback_blockAssemble π f B
      rw [← hpb, blockPullback_part_eq]
      exact (blockAssemble_part_eq π f _ _).2 ⟨hB, hf⟩
    · rintro ⟨j, hj, rfl⟩
      have hpb := blockPullback_blockAssemble π f B
      rw [← part_eq_part_iff, ← hpb, blockPullback_part_eq] at hj
      exact (blockAssemble_part_eq π f _ _).1 hj
  have hparts_eq : (blockAssemble π f).parts =
      (Finset.univ : Finset π.parts).biUnion (fun B => (f B).parts.image (mapB B)) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hS
      obtain ⟨x, hxS⟩ := (blockAssemble π f).nonempty_of_mem_parts hS
      let B : π.parts := ⟨π.part x, part_mem_univ π x⟩
      have hxR : x ∈ Set.range (B.1.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact mem_part_self π x
      obtain ⟨i, hi⟩ := hxR
      refine ⟨B, (f B).part i, part_mem_univ (f B) i, ?_⟩
      rw [← hpart_map B i, hi, ((blockAssemble π f).part_eq_iff_mem hS).2 hxS]
    · rintro ⟨B, C, hC, rfl⟩
      obtain ⟨i, hiC⟩ := (f B).nonempty_of_mem_parts hC
      have hCi : (f B).part i = C := ((f B).part_eq_iff_mem hC).2 hiC
      rw [← hCi, ← hpart_map B i]
      exact part_mem_univ _ _
  have hdisj : ((Finset.univ : Finset π.parts) : Set π.parts).PairwiseDisjoint
      (fun B => (f B).parts.image (mapB B)) := by
    intro B₁ _ B₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨C₂, hC₂, hCeq⟩ := Finset.mem_image.1 h2
    obtain ⟨i, hi⟩ := (f B₁).nonempty_of_mem_parts hC₁
    have hx1 : B₁.1.orderEmbOfFin rfl i ∈ mapB B₁ C₁ := Finset.mem_map.2 ⟨i, hi, rfl⟩
    rw [← hCeq] at hx1
    obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hx1
    have hmem1 : B₁.1.orderEmbOfFin rfl i ∈ B₁.1 := Finset.orderEmbOfFin_mem B₁.1 rfl i
    have hmem2 : B₁.1.orderEmbOfFin rfl i ∈ B₂.1 := hj ▸ Finset.orderEmbOfFin_mem B₂.1 rfl j
    have heq : B₁.1 = B₂.1 := ((π.part_eq_iff_mem B₁.2).2 hmem1).symm.trans ((π.part_eq_iff_mem B₂.2).2 hmem2)
    exact hne (Subtype.ext heq)
  rw [hparts_eq, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl (fun B _ => ?_)
  rw [Finset.prod_image (fun C₁ _ C₂ _ h => Finset.map_injective _ h)]
  refine Finset.prod_congr rfl (fun C _ => ?_)
  simp [mapB]

noncomputable def ncChainOfSigma {k n : ℕ}
    (p : Σ π : NC n, (B : π.1.parts) → NCChain k B.1.card) : NCChain (k + 1) n :=
  ⟨Fin.lastCases p.1 (fun r =>
      ⟨blockAssemble p.1.1 (fun B => ((p.2 B).1 r).1),
       blockAssemble_isNoncrossing p.1 (fun B => (p.2 B).1 r)⟩),
   fun r₁ r₂ => by
     refine Fin.lastCases ?_ ?_ r₂
     · refine Fin.lastCases ?_ ?_ r₁
       · intro _; exact le_rfl
       · intro r₁' _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact blockAssemble_le _ _
     · intro r₂'
       refine Fin.lastCases ?_ ?_ r₁
       · intro hr; exfalso; have : k ≤ r₂'.val := hr; omega
       · intro r₁' hr
         simp only [Fin.lastCases_castSucc]
         exact blockAssemble_mono p.1.1 (fun B => (p.2 B).2 (Fin.castSucc_le_castSucc_iff.1 hr))⟩

lemma ncChainOfSigma_last {k n : ℕ}
    (p : Σ π : NC n, (B : π.1.parts) → NCChain k B.1.card) :
    (ncChainOfSigma p).1 (Fin.last k) = p.1 := by
  simp only [ncChainOfSigma, Fin.lastCases_last]

lemma ncChainOfSigma_castSucc {k n : ℕ}
    (p : Σ π : NC n, (B : π.1.parts) → NCChain k B.1.card) (r : Fin k) :
    ((ncChainOfSigma p).1 r.castSucc).1 = blockAssemble p.1.1 (fun B => ((p.2 B).1 r).1) := by
  simp only [ncChainOfSigma, Fin.lastCases_castSucc]

noncomputable def ncChainEquivSigma {k n : ℕ} (hk : 0 < k) :
    NCChain (k + 1) n ≃ Σ π : NC n, (B : π.1.parts) → NCChain k B.1.card where
  toFun ch :=
    ⟨ch.1 (Fin.last k), fun B =>
      ⟨fun r => ⟨blockPullback (ch.1 r.castSucc).1 B.1, blockPullback_isNoncrossing (ch.1 r.castSucc).2 B.1⟩,
       fun r₁ r₂ hr => blockPullback_mono (ch.2 (Fin.castSucc_le_castSucc_iff.2 hr)) B.1⟩⟩
  invFun := ncChainOfSigma
  left_inv ch := by
    apply Subtype.ext; funext r
    refine Fin.lastCases ?_ ?_ r
    · exact ncChainOfSigma_last _
    · intro r'
      apply Subtype.ext
      rw [ncChainOfSigma_castSucc]
      exact blockAssemble_blockPullback (ch.2 (Fin.le_last r'.castSucc))
  right_inv p := by
    rcases p with ⟨π, f⟩
    have hlast : (ncChainOfSigma ⟨π, f⟩).1 (Fin.last k) = π := ncChainOfSigma_last ⟨π, f⟩
    refine Sigma.ext hlast ?_
    refine Function.hfunext (congrArg (fun x : NC n => ↥x.1.parts) hlast) (fun B₁ B₂ hB => ?_)
    have hBval : B₁.1 = B₂.1 := by
      have : ∀ (x y : NC n) (hxy : x = y) (a : x.1.parts) (b : y.1.parts), HEq a b → a.1 = b.1 := by
        rintro _ _ rfl a b hab; rw [eq_of_heq hab]
      exact this _ _ hlast B₁ B₂ hB
    have hcast_chain : ∀ (a b : ℕ) (hab : a = b) (c₁ : NCChain k a) (c₂ : NCChain k b),
        (∀ r : Fin k, ∀ (x₁ y₁ : Fin a) (x₂ y₂ : Fin b), x₁.val = x₂.val → y₁.val = y₂.val →
          ((c₁.1 r).1.part x₁ = (c₁.1 r).1.part y₁ ↔ (c₂.1 r).1.part x₂ = (c₂.1 r).1.part y₂)) →
        HEq c₁ c₂ := by
      rintro _ _ rfl c₁ c₂ hc
      refine heq_of_eq (Subtype.ext (funext fun r => Subtype.ext ((ext_iff_part _ _).2 fun x y => hc r x y x y rfl rfl)))
    refine hcast_chain B₁.1.card B₂.1.card (congrArg Finset.card hBval) _ _ (fun r x₁ y₁ x₂ y₂ hx hy => ?_)
    have hpull : blockPullback ((ncChainOfSigma ⟨π, f⟩).1 r.castSucc).1 B₁.1 =
        castPart (congrArg Finset.card hBval).symm ((f B₂).1 r).1 := by
      rw [ncChainOfSigma_castSucc]
      have hstep : ∀ (S₁ S₂ : Finset (Fin n)) (hS : S₁ = S₂) (hmem : S₂ ∈ π.1.parts),
          blockPullback (blockAssemble π.1 (fun B' => ((f B').1 r).1)) S₁ =
            castPart (congrArg Finset.card hS).symm ((f ⟨S₂, hmem⟩).1 r).1 := by
        intro S₁ S₂ hS hmem; subst S₁
        simp only [castPart]
        exact blockPullback_blockAssemble π.1 (fun B' => ((f B').1 r).1) ⟨S₂, hmem⟩
      exact hstep B₁.1 B₂.1 hBval B₂.2
    dsimp only
    rw [hpull]
    have hcp : ∀ (a b : ℕ) (hab : a = b) (σ : Finpartition (Finset.univ : Finset (Fin b)))
        (u₁ v₁ : Fin a) (u₂ v₂ : Fin b), u₁.val = u₂.val → v₁.val = v₂.val →
        ((castPart hab.symm σ).part u₁ = (castPart hab.symm σ).part v₁ ↔ σ.part u₂ = σ.part v₂) := by
      rintro _ _ rfl σ u₁ v₁ u₂ v₂ hu hv
      have hu' : u₁ = u₂ := Fin.ext hu
      have hv' : v₁ = v₂ := Fin.ext hv
      subst hu'; subst hv'; rfl
    exact hcp B₁.1.card B₂.1.card (congrArg Finset.card hBval) ((f B₂).1 r).1 x₁ y₁ x₂ y₂ hx hy

open Classical in
lemma iterNCPoly_eq_sum_chains : ∀ (m : ℕ) (hm : 0 < m) (n : ℕ) (c : ℕ → MvPolynomial ℕ ℤ),
    iterNCPoly m n c =
      ∑ ch : NCChain m n, ∏ B ∈ (ch.1 ⟨0, hm⟩).1.parts, c B.card
  | 0, hm, _, _ => by omega
  | 1, _, n, c => by
    classical
    simp only [iterNCPoly, ncPoly]
    let e : NC n ≃ NCChain 1 n :=
      { toFun := fun π => ⟨fun _ => π, fun _ _ _ => le_rfl⟩
        invFun := fun ch => ch.1 0
        left_inv := fun _ => rfl
        right_inv := fun ch => Subtype.ext (funext fun r => by rw [Subsingleton.elim r 0]) }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  | m + 2, _, n, c => by
    classical
    have hm1 : 0 < m + 1 := Nat.succ_pos m
    simp only [iterNCPoly, ncPoly]
    have hih : ∀ k : ℕ, iterNCPoly (m + 1) k c =
        ∑ ch : NCChain (m + 1) k, ∏ B ∈ (ch.1 ⟨0, hm1⟩).1.parts, c B.card :=
      fun k => iterNCPoly_eq_sum_chains (m + 1) hm1 k c
    calc ∑ π : NC n, ∏ B ∈ π.1.parts, iterNCPoly (m + 1) B.card c
        = ∑ π : NC n, ∏ B : π.1.parts, ∑ ch : NCChain (m + 1) B.1.card,
            ∏ C ∈ (ch.1 ⟨0, hm1⟩).1.parts, c C.card := by
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [← Finset.prod_attach π.1.parts]
          exact Finset.prod_congr rfl (fun B _ => hih B.1.card)
      _ = ∑ π : NC n, ∑ f : (B : π.1.parts) → NCChain (m + 1) B.1.card,
            ∏ B : π.1.parts, ∏ C ∈ ((f B).1 ⟨0, hm1⟩).1.parts, c C.card := by
          refine Finset.sum_congr rfl (fun π _ => ?_)
          exact Fintype.prod_sum _
      _ = ∑ p : (Σ π : NC n, (B : π.1.parts) → NCChain (m + 1) B.1.card),
            ∏ B : p.1.1.parts, ∏ C ∈ ((p.2 B).1 ⟨0, hm1⟩).1.parts, c C.card := by
          rw [Fintype.sum_sigma]
      _ = ∑ ch : NCChain (m + 2) n, ∏ B ∈ (ch.1 ⟨0, Nat.succ_pos _⟩).1.parts, c B.card := by
          refine (Fintype.sum_equiv (ncChainEquivSigma (n := n) hm1) _ _ (fun ch => ?_)).symm
          have h0 : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) = (⟨0, hm1⟩ : Fin (m + 1)).castSucc := rfl
          have hba : blockAssemble (ch.1 (Fin.last (m + 1))).1
              (fun B => blockPullback (ch.1 ⟨0, Nat.succ_pos (m + 1)⟩).1 B.1) =
              (ch.1 ⟨0, Nat.succ_pos (m + 1)⟩).1 :=
            blockAssemble_blockPullback (ch.2 (Fin.le_last _))
          conv_lhs => rw [← hba]
          exact blockAssemble_parts_prod _ _ c

lemma poly_identity {m : ℕ} (hm : 0 < m) (n : ℕ) (c : ℕ → MvPolynomial ℕ ℤ) :
    iterNCPoly m n c =
      ncPoly (m * n) (fun k => if m ∣ k then c (k / m) else 0) := by
  classical
  rw [iterNCPoly_eq_sum_chains m hm n c]
  rw [← Fintype.sum_equiv (decomposeEquiv hm)
      (fun τ : DivisibleNC m n => ∏ B ∈ (decomposeLevel τ ⟨0, hm⟩).parts, c B.card)
      (fun ch : NCChain m n => ∏ B ∈ (ch.1 ⟨0, hm⟩).1.parts, c B.card)
      (fun _ => rfl)]
  have hterm : ∀ τ : DivisibleNC m n,
      ∏ B ∈ (decomposeLevel τ ⟨0, hm⟩).parts, c B.card =
        ∏ B ∈ τ.1.1.parts, c (B.card / m) := by
    intro τ
    have hprof := blockProfile_decomposeLevel_zero hm τ
    simp only [blockProfile] at hprof
    have hprod1 : ∏ B ∈ τ.1.1.parts, c (B.card / m) =
        ((τ.1.1.parts.val.map Finset.card).map (fun k => c (k / m))).prod := by
      rw [Multiset.map_map]; rfl
    have hprod2 : ∏ B ∈ (decomposeLevel τ ⟨0, hm⟩).parts, c B.card =
        (((decomposeLevel τ ⟨0, hm⟩).parts.val.map Finset.card).map c).prod := by
      rw [Multiset.map_map]; rfl
    rw [hprod1, hprod2, hprof]
    conv_rhs => rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl (fun k _ => ?_)
    simp [Nat.mul_div_right k hm]
  simp_rw [hterm]
  simp only [ncPoly]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : NC (m * n) => ∀ B ∈ τ.1.parts, m ∣ B.card)]
  have hzero : ∑ τ ∈ Finset.univ.filter (fun τ : NC (m * n) => ¬ ∀ B ∈ τ.1.parts, m ∣ B.card),
      ∏ B ∈ τ.1.parts, (if m ∣ B.card then c (B.card / m) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun τ hτ => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hτ
    obtain ⟨B, hB, hnd⟩ := hτ
    exact Finset.prod_eq_zero hB (if_neg hnd)
  rw [hzero, add_zero]
  have hsub : ∑ τ ∈ Finset.univ.filter (fun τ : NC (m * n) => ∀ B ∈ τ.1.parts, m ∣ B.card),
      ∏ B ∈ τ.1.parts, (if m ∣ B.card then c (B.card / m) else 0) =
      ∑ τ : DivisibleNC m n, ∏ B ∈ τ.1.1.parts, (if m ∣ B.card then c (B.card / m) else 0) :=
    Finset.sum_subtype (Finset.univ.filter (fun τ : NC (m * n) => ∀ B ∈ τ.1.parts, m ∣ B.card))
      (fun τ => by simp)
      (fun τ => ∏ B ∈ τ.1.parts, if m ∣ B.card then c (B.card / m) else 0)
  rw [hsub]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  refine Finset.prod_congr rfl (fun B hB => ?_)
  rw [if_pos (τ.2 B hB)]

end OMA.P_mo_425283_c3

theorem OMA.solution : type_of% @OMA.S_mo_425283_c3.main := by
  intro m hm n
  exact ⟨OMA.P_mo_425283_c3.decomposeLevel_valid hm,
    OMA.P_mo_425283_c3.decomposeLevel_injective hm,
    OMA.P_mo_425283_c3.decomposeLevel_surjective hm,
    OMA.P_mo_425283_c3.blockProfile_decomposeLevel_zero hm,
    OMA.P_mo_425283_c3.poly_identity hm n MvPolynomial.X⟩
