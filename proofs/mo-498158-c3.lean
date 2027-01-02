import OMAStatements.S_mo_498158_c3

/-!
Proof of `OMA.S_mo_498158_c3.main`.

We take a 7-vertex triangulated 2-sphere `S` (10 triangles) and form its cone
from apex vertex 7, giving a triangulated 3-ball with 10 tetrahedra. Deleting
either `{1, 3, 4, 7}` or `{0, 2, 6, 7}` produces two non-isomorphic
combinatorial 3-balls `triX` and `triY` (each with 8 vertices, 22 edges, 24
triangles, and 9 tetrahedra).

Both complexes are contractible (star-shaped from vertex 7), hence simply
connected, and satisfy all combinatorial 3-manifold-with-boundary conditions
(`SimpleTriangulation`). They are non-isomorphic because vertex 4 lies in 6
tetrahedra of `triY` while no vertex lies in 6 tetrahedra of `triX`.

To prove equality of `fullCharpoly`, we exhibit an explicit scaled orthogonal
chain complex isomorphism `(P0, P1, P2, P3)` (with scale factor 34) commuting
with all boundary matrices `B0, B1, B2`. This algebraically implies similarity
of every k-Laplacian (`k = 0, 1, 2, 3`) and hence equality of all four
characteristic polynomials and of their product `fullCharpoly`.

The straight-line contractibility argument, face-table reindexing, and scaled
intertwiner certificate lemma follow the pattern of `mo-498158`.
-/

namespace OMA.P_mo_498158_c3

open OMA.S_mo_498158_c3
open scoped unitInterval

noncomputable local instance (X : Tri 8) (k : ℕ) : Fintype (Face X k) :=
  OMA.S_mo_498158_c3.instFintypeFace X k

private def tetsList : Bool → List (Finset (Fin 8))
  | false =>
    [{0, 2, 4, 7}, {0, 2, 6, 7}, {0, 4, 6, 7}, {1, 2, 3, 7}, {1, 2, 6, 7},
     {1, 4, 5, 7}, {1, 5, 6, 7}, {2, 3, 4, 7}, {4, 5, 6, 7}]
  | true =>
    [{0, 2, 4, 7}, {0, 4, 6, 7}, {1, 2, 3, 7}, {1, 2, 6, 7}, {1, 3, 4, 7},
     {1, 4, 5, 7}, {1, 5, 6, 7}, {2, 3, 4, 7}, {4, 5, 6, 7}]

private def tetAt (b : Bool) (i : Fin 9) : Finset (Fin 8) :=
  (tetsList b).getD i.val ∅

private def tri (b : Bool) : Tri 8 :=
  Finset.univ.image (tetAt b)

private theorem tetAt_mem (b : Bool) (i : Fin 9) : tetAt b i ∈ tri b :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private theorem exists_tetAt {b : Bool} {t : Finset (Fin 8)} (ht : t ∈ tri b) :
    ∃ i : Fin 9, tetAt b i = t := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
  exact ⟨i, hi⟩

private theorem tri_nonempty (b : Bool) : (tri b).Nonempty :=
  ⟨tetAt b 0, tetAt_mem b 0⟩

private theorem tri_size (b : Bool) : ∀ t ∈ tri b, t.card = 4 := by
  have h : ∀ b : Bool, ∀ i : Fin 9, (tetAt b i).card = 4 := by decide
  intro t ht
  obtain ⟨i, rfl⟩ := exists_tetAt ht
  exact h b i

private theorem tri_used (b : Bool) : ∀ v : Fin 8, ∃ t ∈ tri b, v ∈ t := by
  have h : ∀ b : Bool, ∀ v : Fin 8, ∃ i : Fin 9, v ∈ tetAt b i := by decide
  intro v
  obtain ⟨i, hi⟩ := h b v
  exact ⟨tetAt b i, tetAt_mem b i, hi⟩

private theorem tri_unbranched (b : Bool) :
    ∀ f : Finset (Fin 8), f.card = 3 →
      ∀ a ∈ tri b, ∀ b' ∈ tri b, ∀ c ∈ tri b, f ⊆ a → f ⊆ b' → f ⊆ c →
        a = b' ∨ a = c ∨ b' = c := by
  have h : ∀ b : Bool, ∀ i j k : Fin 9,
      3 ≤ (tetAt b i ∩ tetAt b j ∩ tetAt b k).card →
        tetAt b i = tetAt b j ∨ tetAt b i = tetAt b k ∨ tetAt b j = tetAt b k := by
    decide
  intro f hf a ha b' hb' c hc hfa hfb hfc
  obtain ⟨i, rfl⟩ := exists_tetAt ha
  obtain ⟨j, rfl⟩ := exists_tetAt hb'
  obtain ⟨k, rfl⟩ := exists_tetAt hc
  apply h b i j k
  rw [← hf]
  exact Finset.card_le_card (Finset.subset_inter (Finset.subset_inter hfa hfb) hfc)

private def reachStep (b : Bool) (u : Finset (Fin 8)) (vis : List (Fin 9)) : List (Fin 9) :=
  (List.finRange 9).filter fun j =>
    decide (j ∈ vis) || vis.any fun i =>
      decide ((tetAt b i ∩ tetAt b j).card = 3 ∧ u ⊆ tetAt b i ∧ u ⊆ tetAt b j)

private def reachK (b : Bool) (u : Finset (Fin 8)) : ℕ → Fin 9 → List (Fin 9)
  | 0, i0 => [i0]
  | k + 1, i0 => reachStep b u (reachK b u k i0)

private theorem reachK_sound (b : Bool) (u : Finset (Fin 8)) (k : ℕ) (i0 j : Fin 9)
    (hj : j ∈ reachK b u k i0) :
    Relation.ReflTransGen (adjacentIn (tri b) u) (tetAt b i0) (tetAt b j) := by
  induction k generalizing j with
  | zero =>
    simp only [reachK, List.mem_singleton] at hj
    subst hj
    exact .refl
  | succ k ih =>
    simp only [reachK, reachStep, List.mem_filter, List.mem_finRange, true_and,
      Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hj
    rcases hj with hj | ⟨i, hi, hcard, hui, huj⟩
    · exact ih j hj
    · exact (ih i hi).tail ⟨⟨tetAt_mem b i, tetAt_mem b j, hcard⟩, hui, huj⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tri_connected (b : Bool) :
    ∀ s ∈ tri b, ∀ t ∈ tri b, Relation.ReflTransGen (adjacent (tri b)) s t := by
  have h : ∀ b : Bool, ∀ i j : Fin 9, j ∈ reachK b ∅ 8 i := by decide
  intro s hs t ht
  obtain ⟨i, rfl⟩ := exists_tetAt hs
  obtain ⟨j, rfl⟩ := exists_tetAt ht
  have hmono : ∀ a c, Relation.ReflTransGen (adjacentIn (tri b) ∅) a c →
      Relation.ReflTransGen (adjacent (tri b)) a c := by
    intro a c hp
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep.1
  exact hmono _ _ (reachK_sound b ∅ 8 i j (h b i j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tri_vertexLinkConnected (b : Bool) :
    ∀ v : Fin 8, ∀ s ∈ tri b, ∀ t ∈ tri b, v ∈ s → v ∈ t →
      Relation.ReflTransGen (adjacentIn (tri b) {v}) s t := by
  have h : ∀ b : Bool, ∀ v : Fin 8, ∀ i j : Fin 9,
      v ∈ tetAt b i → v ∈ tetAt b j → j ∈ reachK b {v} 8 i := by decide
  intro v s hs t ht hvs hvt
  obtain ⟨i, rfl⟩ := exists_tetAt hs
  obtain ⟨j, rfl⟩ := exists_tetAt ht
  exact reachK_sound b {v} 8 i j (h b v i j hvs hvt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tri_edgeLinkConnected (b : Bool) :
    ∀ e : Finset (Fin 8), e.card = 2 →
      ∀ s ∈ tri b, ∀ t ∈ tri b, e ⊆ s → e ⊆ t →
        Relation.ReflTransGen (adjacentIn (tri b) e) s t := by
  have h : ∀ b : Bool, ∀ u v : Fin 8, u < v → ∀ i j : Fin 9,
      ({u, v} : Finset (Fin 8)) ⊆ tetAt b i → ({u, v} : Finset (Fin 8)) ⊆ tetAt b j →
        j ∈ reachK b {u, v} 8 i := by decide
  intro e he s hs t ht hes het
  obtain ⟨i, rfl⟩ := exists_tetAt hs
  obtain ⟨j, rfl⟩ := exists_tetAt ht
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact reachK_sound b {u, v} 8 i j (h b u v hlt i j hes het)
  · have hswap : ({u, v} : Finset (Fin 8)) = {v, u} := Finset.pair_comm u v
    rw [hswap] at hes het ⊢
    exact reachK_sound b {v, u} 8 i j (h b v u hgt i j hes het)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tri_vertexLinkManifold (b : Bool) :
    ∀ v : Fin 8,
      (linkHasBoundary (tri b) v → linkEuler (tri b) v = 1) ∧
      (¬ linkHasBoundary (tri b) v → linkEuler (tri b) v = 2) := by
  have hbdy : ∀ b : Bool, ∀ v : Fin 8,
      ∃ e ∈ linkEdges (tri b) v, ((linkFacets (tri b) v).filter (fun t => e ⊆ t)).card = 1 := by
    decide
  have heul : ∀ b : Bool, ∀ v : Fin 8, linkEuler (tri b) v = 1 := by decide
  intro v
  exact ⟨fun _ => heul b v, fun hno => False.elim (hno (hbdy b v))⟩

-- Every tetrahedron contains apex vertex 7, so the geometric realization is star-shaped.
private def apex : Fin 8 → ℝ := fun v => if v = 7 then 1 else 0

private theorem apex_sum : ∑ v : Fin 8, apex v = 1 := by
  simp [apex]

private theorem apex_mem_tet (b : Bool) (t : Finset (Fin 8)) (ht : t ∈ tri b) :
    (7 : Fin 8) ∈ t := by
  have h : ∀ b : Bool, ∀ i : Fin 9, (7 : Fin 8) ∈ tetAt b i := by decide
  obtain ⟨i, rfl⟩ := exists_tetAt ht
  exact h b i

private theorem stretch_mem (b : Bool) (x : ↥(realization (tri b))) (t : I) :
    (fun v => (1 - (t : ℝ)) * x.val v + (t : ℝ) * apex v) ∈ realization (tri b) := by
  classical
  obtain ⟨hx0, hx1, f, hf, hx⟩ := x.property
  refine ⟨?_, ?_, f, hf, ?_⟩
  · intro v
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hx0 v))
      (mul_nonneg t.property.1 (by unfold apex; split <;> norm_num))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx1, apex_sum]
    ring
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    by_cases h7 : v = 7
    · subst h7
      exact apex_mem_tet b f hf
    · apply hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hz
      exact hv' (by simp [hz, apex, h7])

private theorem tri_simplyConnected (b : Bool) : SimplyConnectedSpace ↥(realization (tri b)) := by
  let X := ↥(realization (tri b))
  have ha : apex ∈ realization (tri b) := by
    classical
    refine ⟨fun v => ?_, apex_sum, tetAt b 0, tetAt_mem b 0, ?_⟩
    · unfold apex
      split <;> norm_num
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      have h7 : v = 7 := by
        by_contra hn
        exact hv' (by simp [apex, hn])
      subst h7
      exact apex_mem_tet b (tetAt b 0) (tetAt_mem b 0)
  let a : X := ⟨apex, ha⟩
  have : ContractibleSpace X := by
    apply (contractible_iff_id_nullhomotopic X).mpr
    refine ⟨a, ⟨{
      toFun := fun p => ⟨_, stretch_mem b p.2 p.1⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro v
      change Continuous (fun p : I × X => (1 - (p.1 : ℝ)) * p.2.val v + (p.1 : ℝ) * apex v)
      have ht : Continuous (fun p : I × X => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun p : I × X => p.2.val v) :=
        (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
    · intro x
      apply Subtype.ext
      funext v
      change (1 - (0 : I).val) * x.val v + (0 : I).val * apex v = x.val v
      simp
    · intro x
      apply Subtype.ext
      funext v
      change (1 - (1 : I).val) * x.val v + (1 : I).val * apex v = apex v
      simp
  exact SimplyConnectedSpace.ofContractible X

private theorem tri_simple (b : Bool) : SimpleTriangulation (tri b) :=
  { nonempty := tri_nonempty b
    size := tri_size b
    used := tri_used b
    connected := tri_connected b
    unbranched := tri_unbranched b
    edgeLinkConnected := tri_edgeLinkConnected b
    vertexLinkConnected := tri_vertexLinkConnected b
    vertexLinkManifold := tri_vertexLinkManifold b
    simplyConnected := tri_simplyConnected b }

-- Vertex 4 lies in 6 tetrahedra of tri true, whereas no vertex lies in 6 tetrahedra of tri false.
private theorem tri_nonisomorphic : ¬ Isomorphic (tri false) (tri true) := by
  rintro ⟨e, he⟩
  have hY : ((tri true).filter (fun t => (4 : Fin 8) ∈ t)).card = 6 := by decide
  have hX : ∀ v : Fin 8, ((tri false).filter (fun t => v ∈ t)).card ≠ 6 := by decide
  have hcard :
      ((tri false).filter (fun t => e.symm 4 ∈ t)).card =
      ((tri true).filter (fun t => (4 : Fin 8) ∈ t)).card := by
    have himg : ((tri false).filter (fun t => e.symm 4 ∈ t)).image (Finset.map e.toEmbedding) =
        (tri true).filter (fun t => (4 : Fin 8) ∈ t) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨t, ⟨ht, h4⟩, rfl⟩
        exact ⟨(he t).mp ht, Finset.mem_map.mpr ⟨e.symm 4, h4, by simp⟩⟩
      · rintro ⟨hs, h4⟩
        refine ⟨s.map e.symm.toEmbedding, ?_, ?_⟩
        · have hmap : (s.map e.symm.toEmbedding).map e.toEmbedding = s := by
            ext x
            simp [Finset.mem_map_equiv]
          refine ⟨(he _).mpr (by rwa [hmap]), ?_⟩
          exact Finset.mem_map.mpr ⟨4, h4, rfl⟩
        · ext x
          simp [Finset.mem_map_equiv]
    rw [← himg, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
  exact hX (e.symm 4) (hcard.trans hY)

-- Explicit face listings for reindexing the Hodge Laplacians to concrete Fin matrices.
private def faceCount : ℕ → ℕ
  | 0 => 8
  | 1 => 22
  | 2 => 24
  | 3 => 9
  | _ => 0

private def faceTable : Bool → ℕ → List (Finset (Fin 8))
  | _, 0 =>
    [{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}]
  | _, 1 =>
    [{0, 2}, {0, 4}, {0, 6}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6},
     {2, 3}, {2, 4}, {2, 6}, {3, 4}, {4, 5}, {4, 6}, {5, 6},
     {0, 7}, {1, 7}, {2, 7}, {3, 7}, {4, 7}, {5, 7}, {6, 7}]
  | false, 2 =>
    [{0, 2, 4}, {0, 2, 6}, {0, 4, 6}, {1, 2, 3}, {1, 2, 6}, {1, 4, 5}, {1, 5, 6}, {2, 3, 4}, {4, 5, 6},
     {0, 2, 7}, {0, 4, 7}, {0, 6, 7}, {1, 2, 7}, {1, 3, 7}, {1, 4, 7}, {1, 5, 7}, {1, 6, 7},
     {2, 3, 7}, {2, 4, 7}, {2, 6, 7}, {3, 4, 7}, {4, 5, 7}, {4, 6, 7}, {5, 6, 7}]
  | true, 2 =>
    [{0, 2, 4}, {0, 4, 6}, {1, 2, 3}, {1, 2, 6}, {1, 3, 4}, {1, 4, 5}, {1, 5, 6}, {2, 3, 4}, {4, 5, 6},
     {0, 2, 7}, {0, 4, 7}, {0, 6, 7}, {1, 2, 7}, {1, 3, 7}, {1, 4, 7}, {1, 5, 7}, {1, 6, 7},
     {2, 3, 7}, {2, 4, 7}, {2, 6, 7}, {3, 4, 7}, {4, 5, 7}, {4, 6, 7}, {5, 6, 7}]
  | false, 3 =>
    [{0, 2, 4, 7}, {0, 2, 6, 7}, {0, 4, 6, 7}, {1, 2, 3, 7}, {1, 2, 6, 7},
     {1, 4, 5, 7}, {1, 5, 6, 7}, {2, 3, 4, 7}, {4, 5, 6, 7}]
  | true, 3 =>
    [{0, 2, 4, 7}, {0, 4, 6, 7}, {1, 2, 3, 7}, {1, 2, 6, 7}, {1, 3, 4, 7},
     {1, 4, 5, 7}, {1, 5, 6, 7}, {2, 3, 4, 7}, {4, 5, 6, 7}]
  | _, _ => []

private def faceAt (b : Bool) (k : ℕ) (i : Fin (faceCount k)) : Finset (Fin 8) :=
  (faceTable b k).getD i.val ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem face_image (b : Bool) (k : ℕ) :
    Finset.univ.image (faceAt b k) =
      Finset.univ.biUnion (fun i : Fin 9 => (tetAt b i).powersetCard (k + 1)) := by
  have small : ∀ b : Bool, ∀ k : Fin 4,
      Finset.univ.image (faceAt b k) =
        Finset.univ.biUnion (fun i : Fin 9 => (tetAt b i).powersetCard ((k : ℕ) + 1)) := by
    decide
  by_cases hk : k < 4
  · exact small b ⟨k, hk⟩
  · have hzero : faceCount k = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      rfl
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨i, _⟩
      exact Fin.elim0 (Fin.cast hzero i)
    · rintro ⟨i, hi, hcard⟩
      have hle := Finset.card_le_card hi
      rw [tri_size b (tetAt b i) (tetAt_mem b i), hcard] at hle
      omega

private theorem mem_face_image (b : Bool) (k : ℕ) (s : Finset (Fin 8)) :
    s ∈ Finset.univ.image (faceAt b k) ↔ simplex (tri b) s ∧ s.card = k + 1 := by
  rw [face_image]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard]
  constructor
  · rintro ⟨i, hi, hc⟩
    exact ⟨⟨tetAt b i, tetAt_mem b i, hi⟩, hc⟩
  · rintro ⟨⟨t, ht, hst⟩, hc⟩
    obtain ⟨i, rfl⟩ := exists_tetAt ht
    exact ⟨i, hst, hc⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem faceAt_injective (b : Bool) (k : ℕ) : Function.Injective (faceAt b k) := by
  have small : ∀ b : Bool, ∀ k : Fin 4, ∀ i j : Fin (faceCount k),
      faceAt b k i = faceAt b k j → i = j := by decide
  intro i j h
  have hk : k < 4 := by
    by_contra hn
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 4 := ⟨k - 4, by omega⟩
    exact Fin.elim0 i
  exact small b ⟨k, hk⟩ i j h

private noncomputable def faceEquiv (b : Bool) (k : ℕ) :
    Fin (faceCount k) ≃ Face (tri b) k :=
  Equiv.ofBijective
    (fun i => ⟨faceAt b k i, (mem_face_image b k _).mp
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
    ⟨fun _ _ h => faceAt_injective b k (congrArg Subtype.val h), by
      intro ⟨s, hs⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((mem_face_image b k s).mpr hs)
      exact ⟨i, Subtype.ext hi⟩⟩

private def indexedBoundary (b : Bool) (k : ℕ) :
    Matrix (Fin (faceCount k)) (Fin (faceCount (k + 1))) ℤ :=
  fun i j =>
    let t := faceAt b (k + 1) j
    ∑ v ∈ t, if t.erase v = faceAt b k i then
      (-1 : ℤ) ^ (t.filter (fun w => w < v)).card else 0

private def indexedLaplacian (b : Bool) : (k : ℕ) →
    Matrix (Fin (faceCount k)) (Fin (faceCount k)) ℤ
  | 0 => indexedBoundary b 0 * (indexedBoundary b 0).transpose
  | k + 1 => (indexedBoundary b k).transpose * indexedBoundary b k +
      indexedBoundary b (k + 1) * (indexedBoundary b (k + 1)).transpose

private theorem indexed_charpoly (b : Bool) (k : ℕ) [DecidableEq (Face (tri b) k)] :
    (indexedLaplacian b k).charpoly = (laplacian (tri b) k).charpoly := by
  have h : Matrix.reindex (faceEquiv b k).symm (faceEquiv b k).symm
      (laplacian (tri b) k) = indexedLaplacian b k := by
    cases k <;>
      ext i j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, laplacian,
        indexedLaplacian, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    all_goals
      first | apply congrArg₂ (· + ·) | skip
    all_goals
      symm
      exact Fintype.sum_equiv (faceEquiv b _) _ _ (fun _ => rfl)
  rw [← h, Matrix.charpoly_reindex]

-- Concrete matrix constructor from nested integer lists.
private def matOf {r c : ℕ} (rows : List (List ℤ)) : Matrix (Fin r) (Fin c) ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

private def matsEq {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℤ) : Bool :=
  (List.finRange r).all fun i => (List.finRange c).all fun j => decide (A i j = B i j)

private theorem eq_of_matsEq {r c : ℕ} {A B : Matrix (Fin r) (Fin c) ℤ}
    (h : matsEq A B = true) : A = B := by
  ext i j
  unfold matsEq at h
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

-- Explicit boundary matrices for fast kernel verification.
private def b0Table : List (List ℤ) := [
  [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]]

private def b1XTable : List (List ℤ) := [
  [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, -1, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1]]

private def b1YTable : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, -1, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1]]

private def b2XTable : List (List ℤ) := [
  [-1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1],
  [1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, -1, 0, -1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 1, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 1, 0, 1]]

private def b2YTable : List (List ℤ) := [
  [-1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 1],
  [0, 1, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 1, 0, 1]]

private def B0 : Matrix (Fin 8) (Fin 22) ℤ := matOf b0Table
private def B1X : Matrix (Fin 22) (Fin 24) ℤ := matOf b1XTable
private def B1Y : Matrix (Fin 22) (Fin 24) ℤ := matOf b1YTable
private def B2X : Matrix (Fin 24) (Fin 9) ℤ := matOf b2XTable
private def B2Y : Matrix (Fin 24) (Fin 9) ℤ := matOf b2YTable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eq_B0 (b : Bool) : indexedBoundary b 0 = B0 :=
  by cases b <;> exact eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eq_B1X : indexedBoundary false 1 = B1X := eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eq_B1Y : indexedBoundary true 1 = B1Y := eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eq_B2X : indexedBoundary false 2 = B2X := eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eq_B2Y : indexedBoundary true 2 = B2Y := eq_of_matsEq (by decide)

-- Scaled orthogonal intertwiner blocks: M3 (9x9, scale 2) and PEdge (15x15, scale 34).
private def m3Table : List (List ℤ) := [
  [0, 0, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -2, 0, 0, 0, 0],
  [0, 1, 0, -1, 0, 1, 0, -1, 0],
  [2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 1, 0, 1, 0, -1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2],
  [0, -1, 0, -1, 0, -1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 2, 0, 0]]

private def pEdgeTable : List (List ℤ) := [
  [16, 10, 8, 10, -18, 4, 2, 2, 6, -6, -8, -12, -2, -2, 0],
  [10, 19, 5, -15, 10, 11, -3, -3, -9, 9, -5, 1, 3, 3, 0],
  [8, 5, 21, 5, 8, -15, 1, 1, 3, -3, 13, 11, -1, -1, 0],
  [10, -15, 5, 19, 10, 11, -3, -3, -9, 9, -5, 1, 3, 3, 0],
  [-18, 10, 8, 10, 16, 4, 2, 2, 6, -6, -8, -12, -2, -2, 0],
  [4, 11, -15, 11, 4, 1, 9, 9, -7, 7, 15, -3, -9, -9, 0],
  [2, -3, 1, -3, 2, 9, 13, 13, 5, -5, -1, 7, 21, -13, 0],
  [2, -3, 1, -3, 2, 9, 13, 13, 5, -5, -1, 7, -13, 21, 0],
  [6, -9, 3, -9, 6, -7, 5, 5, 15, 19, -3, -13, -5, -5, 0],
  [-6, 9, -3, 9, -6, 7, -5, -5, 19, 15, 3, 13, 5, 5, 0],
  [-8, -5, 13, -5, -8, 15, -1, -1, -3, 3, 21, -11, 1, 1, 0],
  [-12, 1, 11, 1, -12, -3, 7, 7, -13, 13, -11, 9, -7, -7, 0],
  [-2, 3, -1, 3, -2, -9, 21, -13, -5, 5, 1, -7, 13, 13, 0],
  [-2, 3, -1, 3, -2, -9, -13, 21, -5, 5, 1, -7, 13, 13, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34]]

private def P0 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal (fun _ => 34)

private def P1 : Matrix (Fin 22) (Fin 22) ℤ := fun i j =>
  if i.val < 15 then
    if j.val < 15 then (pEdgeTable.getD i.val []).getD j.val 0 else 0
  else
    if i = j then 34 else 0

private def P2 : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  if i.val < 9 then
    if j.val < 9 then 17 * (m3Table.getD i.val []).getD j.val 0 else 0
  else
    if j.val < 9 then 0 else (pEdgeTable.getD (i.val - 9) []).getD (j.val - 9) 0

private def P3 : Matrix (Fin 9) (Fin 9) ℤ := fun i j =>
  17 * (m3Table.getD i.val []).getD j.val 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P0_mul_trans : P0 * P0.transpose = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P0_trans_mul : P0.transpose * P0 = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P1_mul_trans : P1 * P1.transpose = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P1_trans_mul : P1.transpose * P1 = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P2_mul_trans : P2 * P2.transpose = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P2_trans_mul : P2.transpose * P2 = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P3_mul_trans : P3 * P3.transpose = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem P3_trans_mul : P3.transpose * P3 = Matrix.diagonal (fun _ => (1156 : ℤ)) :=
  eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem hB0 : B0 * P1 = P0 * B0 := eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem hB1 : B1X * P2 = P1 * B1Y := eq_of_matsEq (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem hB2 : B2X * P3 = P2 * B2Y := eq_of_matsEq (by decide)

-- Algebraic deduction of Laplacian intertwining from a scaled orthogonal chain isomorphism.
private theorem intertwine_transpose {r s : ℕ}
    (BX BY : Matrix (Fin r) (Fin s) ℤ)
    (Pr : Matrix (Fin r) (Fin r) ℤ) (Ps : Matrix (Fin s) (Fin s) ℤ) {c : ℤ}
    (hc : c ≠ 0)
    (hPr : Pr.transpose * Pr = Matrix.diagonal (fun _ => c))
    (hPs : Ps * Ps.transpose = Matrix.diagonal (fun _ => c))
    (hB : BX * Ps = Pr * BY) :
    BX.transpose * Pr = Ps * BY.transpose := by
  have ht : Ps.transpose * BX.transpose = BY.transpose * Pr.transpose := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hB
  have h1 : Ps * (Ps.transpose * BX.transpose) * Pr =
      Ps * (BY.transpose * Pr.transpose) * Pr := by
    rw [ht]
  have hL : Ps * (Ps.transpose * BX.transpose) * Pr = c • (BX.transpose * Pr) := by
    rw [← Matrix.mul_assoc Ps Ps.transpose BX.transpose, hPs, Matrix.mul_assoc]
    ext i j
    simp [Matrix.diagonal_mul]
  have hR : Ps * (BY.transpose * Pr.transpose) * Pr = c • (Ps * BY.transpose) := by
    rw [Matrix.mul_assoc Ps (BY.transpose * Pr.transpose) Pr,
      Matrix.mul_assoc BY.transpose Pr.transpose Pr, hPr, ← Matrix.mul_assoc]
    ext i j
    simp [Matrix.mul_diagonal, mul_comm]
  rw [hL, hR] at h1
  ext i j
  exact mul_left_cancel₀ hc (congrFun (congrFun h1 i) j)

private theorem intertwine_up {r s : ℕ}
    (BX BY : Matrix (Fin r) (Fin s) ℤ)
    (Pr : Matrix (Fin r) (Fin r) ℤ) (Ps : Matrix (Fin s) (Fin s) ℤ) {c : ℤ}
    (hc : c ≠ 0)
    (hPr : Pr.transpose * Pr = Matrix.diagonal (fun _ => c))
    (hPs : Ps * Ps.transpose = Matrix.diagonal (fun _ => c))
    (hB : BX * Ps = Pr * BY) :
    (BX * BX.transpose) * Pr = Pr * (BY * BY.transpose) := by
  have hBt := intertwine_transpose BX BY Pr Ps hc hPr hPs hB
  calc
    (BX * BX.transpose) * Pr = BX * (BX.transpose * Pr) := Matrix.mul_assoc _ _ _
    _ = BX * (Ps * BY.transpose) := by rw [hBt]
    _ = (BX * Ps) * BY.transpose := (Matrix.mul_assoc _ _ _).symm
    _ = (Pr * BY) * BY.transpose := by rw [hB]
    _ = Pr * (BY * BY.transpose) := Matrix.mul_assoc _ _ _

private theorem intertwine_down {r s : ℕ}
    (BX BY : Matrix (Fin r) (Fin s) ℤ)
    (Pr : Matrix (Fin r) (Fin r) ℤ) (Ps : Matrix (Fin s) (Fin s) ℤ) {c : ℤ}
    (hc : c ≠ 0)
    (hPr : Pr.transpose * Pr = Matrix.diagonal (fun _ => c))
    (hPs : Ps * Ps.transpose = Matrix.diagonal (fun _ => c))
    (hB : BX * Ps = Pr * BY) :
    (BX.transpose * BX) * Ps = Ps * (BY.transpose * BY) := by
  have hBt := intertwine_transpose BX BY Pr Ps hc hPr hPs hB
  calc
    (BX.transpose * BX) * Ps = BX.transpose * (BX * Ps) := Matrix.mul_assoc _ _ _
    _ = BX.transpose * (Pr * BY) := by rw [hB]
    _ = (BX.transpose * Pr) * BY := (Matrix.mul_assoc _ _ _).symm
    _ = (Ps * BY.transpose) * BY := by rw [hBt]
    _ = Ps * (BY.transpose * BY) := Matrix.mul_assoc _ _ _

private theorem certificate {n : ℕ} (A B P Q : Matrix (Fin n) (Fin n) ℤ) {c : ℤ}
    (hc : c ≠ 0) (h : A * P = P * B) (hinv : P * Q = Matrix.diagonal (fun _ => c)) :
    A.charpoly = B.charpoly := by
  have hp : P.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hinv
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_diagonal] at hh
    exact (pow_ne_zero n hc) (by simpa using hh.symm)
  let C := (Polynomial.C : ℤ →+* Polynomial ℤ)
  have he : A.charmatrix * C.mapMatrix P = C.mapMatrix P * B.charmatrix := by
    rw [Matrix.charmatrix, Matrix.charmatrix, sub_mul, mul_sub, ← map_mul, ← map_mul, h]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, mul_comm (C P.det)] at hd
  exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hp) hd

private theorem spectrum0 :
    (indexedLaplacian false 0).charpoly = (indexedLaplacian true 0).charpoly := by
  change (indexedBoundary false 0 * (indexedBoundary false 0).transpose).charpoly =
    (indexedBoundary true 0 * (indexedBoundary true 0).transpose).charpoly
  rw [eq_B0 false, eq_B0 true]

private theorem spectrum1 :
    (indexedLaplacian false 1).charpoly = (indexedLaplacian true 1).charpoly := by
  change ((indexedBoundary false 0).transpose * indexedBoundary false 0 +
      indexedBoundary false 1 * (indexedBoundary false 1).transpose).charpoly =
    ((indexedBoundary true 0).transpose * indexedBoundary true 0 +
      indexedBoundary true 1 * (indexedBoundary true 1).transpose).charpoly
  rw [eq_B0 false, eq_B0 true, eq_B1X, eq_B1Y]
  have hdn := intertwine_down B0 B0 P0 P1 (by norm_num) P0_trans_mul P1_mul_trans hB0
  have hup := intertwine_up B1X B1Y P1 P2 (by norm_num) P1_trans_mul P2_mul_trans hB1
  refine certificate (B0.transpose * B0 + B1X * B1X.transpose)
    (B0.transpose * B0 + B1Y * B1Y.transpose) P1 P1.transpose (c := 1156) (by norm_num) ?_ P1_mul_trans
  rw [add_mul, mul_add, hdn, hup]

private theorem spectrum2 :
    (indexedLaplacian false 2).charpoly = (indexedLaplacian true 2).charpoly := by
  change ((indexedBoundary false 1).transpose * indexedBoundary false 1 +
      indexedBoundary false 2 * (indexedBoundary false 2).transpose).charpoly =
    ((indexedBoundary true 1).transpose * indexedBoundary true 1 +
      indexedBoundary true 2 * (indexedBoundary true 2).transpose).charpoly
  rw [eq_B1X, eq_B1Y, eq_B2X, eq_B2Y]
  have hdn := intertwine_down B1X B1Y P1 P2 (by norm_num) P1_trans_mul P2_mul_trans hB1
  have hup := intertwine_up B2X B2Y P2 P3 (by norm_num) P2_trans_mul P3_mul_trans hB2
  refine certificate (B1X.transpose * B1X + B2X * B2X.transpose)
    (B1Y.transpose * B1Y + B2Y * B2Y.transpose) P2 P2.transpose (c := 1156) (by norm_num) ?_ P2_mul_trans
  rw [add_mul, mul_add, hdn, hup]

private theorem spectrum3 :
    (indexedLaplacian false 3).charpoly = (indexedLaplacian true 3).charpoly := by
  change ((indexedBoundary false 2).transpose * indexedBoundary false 2 +
      indexedBoundary false 3 * (indexedBoundary false 3).transpose).charpoly =
    ((indexedBoundary true 2).transpose * indexedBoundary true 2 +
      indexedBoundary true 3 * (indexedBoundary true 3).transpose).charpoly
  have hb3 (b : Bool) : indexedBoundary b 3 * (indexedBoundary b 3).transpose = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ => Fin.elim0 (show Fin 0 from x)
  rw [hb3 false, hb3 true, add_zero, add_zero, eq_B2X, eq_B2Y]
  have hdn := intertwine_down B2X B2Y P2 P3 (by norm_num) P2_trans_mul P3_mul_trans hB2
  exact certificate _ _ P3 P3.transpose (c := 1156) (by norm_num) hdn P3_mul_trans

private theorem same_fullCharpoly :
    fullCharpoly (tri false) = fullCharpoly (tri true) := by
  classical
  unfold fullCharpoly
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [← indexed_charpoly false k, ← indexed_charpoly true k]
  rw [Finset.mem_range] at hk
  interval_cases k
  · exact spectrum0
  · exact spectrum1
  · exact spectrum2
  · exact spectrum3

end OMA.P_mo_498158_c3

theorem OMA.solution : type_of% @OMA.S_mo_498158_c3.main :=
  ⟨8, 8, OMA.P_mo_498158_c3.tri false, OMA.P_mo_498158_c3.tri true,
    OMA.P_mo_498158_c3.tri_simple false, OMA.P_mo_498158_c3.tri_simple true,
    OMA.P_mo_498158_c3.tri_nonisomorphic, OMA.P_mo_498158_c3.same_fullCharpoly⟩
