import OMAStatements.S_mo_226341_c3
-- ID: mo-226341-c3
-- UTC: 2027-01-02T07:55:22Z
-- SHA: bca0b459baac0278d25cf63657e86fd666029c75
-- Model: GPT-6
-- Adapted from proofs/mo-226341.lean
-- Author: simondev-yt-bot

open SimpleGraph Relation OMA.S_mo_226341_c3
noncomputable section
private def treePath {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (a b : ι) : T.Walk a b :=
  (hT.existsUnique_path a b).exists.choose

private def treePath_isPath {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (a b : ι) : (treePath hT a b).IsPath :=
  (hT.existsUnique_path a b).exists.choose_spec

private def eq_treePath {ι : Type} {T : SimpleGraph ι} (hT : T.IsTree)
    {a b : ι} {w : T.Walk a b} (hw : w.IsPath) : w = treePath hT a b :=
  (hT.existsUnique_path a b).unique hw (treePath_isPath hT a b)

private def depth {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root a : ι) : ℕ :=
  (treePath hT a root).length

private def depth_lt_of_mem {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a b : ι} (h : a ∈ (treePath hT b root).support)
    (hab : a ≠ b) : depth hT root a < depth hT root b := by
  classical
  have he := eq_treePath hT ((treePath_isPath hT b root).dropUntil h)
  unfold depth
  rw [← he]
  exact Walk.length_dropUntil_lt_length h hab

private def path_cons_of_le {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a b : ι} (hab : T.Adj a b)
    (hle : depth hT root a ≤ depth hT root b) :
    treePath hT b root = (treePath hT a root).cons hab.symm := by
  symm
  apply eq_treePath hT
  refine (Walk.cons_isPath_iff _ _).2 ⟨treePath_isPath hT a root, ?_⟩
  intro hb
  exact (not_lt_of_ge hle) (depth_lt_of_mem hT hb hab.ne.symm)

private def ancestor_step {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a x y : ι} (hxy : T.Adj x y)
    (hay : depth hT root a ≤ depth hT root y)
    (hax : a ∈ (treePath hT x root).support) :
    a ∈ (treePath hT y root).support := by
  by_cases h : depth hT root x ≤ depth hT root y
  · rw [path_cons_of_le hT hxy h, Walk.support_cons]
    exact List.mem_cons_of_mem _ hax
  · rw [path_cons_of_le hT hxy.symm (le_of_not_ge h), Walk.support_cons] at hax
    rcases List.mem_cons.mp hax with rfl | hax
    · exact (h hay).elim
    · exact hax

private def ancestor_walk {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a x y : ι} (w : T.Walk x y) :
    (∀ u ∈ w.support, depth hT root a ≤ depth hT root u) →
    a ∈ (treePath hT x root).support → a ∈ (treePath hT y root).support := by
  induction w with
  | nil => exact fun _ ha => ha
  | @cons x y z h w ih =>
    intro hdepth ha
    apply ih
    · exact fun u hu => hdepth u (List.mem_cons_of_mem _ hu)
    · exact ancestor_step hT h (hdepth y (List.mem_cons_of_mem _ w.start_mem_support)) ha

private def TreeConvex {ι : Type} (T : SimpleGraph ι) (S : Set ι) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ w : T.Walk s t, w.IsPath → ∀ x ∈ w.support, x ∈ S

private def exists_apex {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root : ι) {S : Set ι} (hne : S.Nonempty)
    (hc : TreeConvex T S) :
    ∃ a ∈ S, ∀ t ∈ S, a ∈ (treePath hT t root).support := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ S, depth hT root a = n := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨depth hT root a, a, ha, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec hex
  refine ⟨a, ha, ?_⟩
  intro t ht
  apply ancestor_walk hT (treePath hT a t) _ (Walk.start_mem_support _)
  intro x hx
  rw [he]
  exact Nat.find_min' hex ⟨x, hc a ha t ht _ (treePath_isPath hT a t) x hx, rfl⟩

private def ancestor_between {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root t a b : ι}
    (ha : a ∈ (treePath hT t root).support)
    (hb : b ∈ (treePath hT t root).support)
    (hab : depth hT root a ≤ depth hT root b) :
    b ∈ (treePath hT t a).support := by
  classical
  by_cases he : b = a
  · subst b
    exact Walk.end_mem_support _
  let w := treePath hT t root
  change a ∈ w.support at ha
  change b ∈ w.support at hb
  have hp : w.takeUntil a ha = treePath hT t a :=
    eq_treePath hT ((treePath_isPath hT t root).takeUntil ha)
  have hs := eq_treePath hT ((treePath_isPath hT t root).dropUntil ha)
  rw [← w.take_spec ha, Walk.support_append] at hb
  rcases List.mem_append.mp hb with hb | hb
  · rw [← hp]
    exact hb
  · have hb' : b ∈ (treePath hT a root).support :=
      hs ▸ List.mem_of_mem_tail hb
    exact ((not_lt_of_ge hab) (depth_lt_of_mem hT hb' he)).elim

private def bagUnion {ι V : Type} (B : ι → Finset V) (C : Finset V) : Set ι :=
  {t | ∃ v ∈ C, v ∈ B t}

private def pack_and_hit {ι V : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root : ι) (B : ι → Finset V)
    (hcover : ∀ v, ∃ t, v ∈ B t) (F : Finset (Finset V)) :
    (∀ C ∈ F, C.Nonempty ∧ TreeConvex T (bagUnion B C)) →
    ∃ S : Finset ι, ∃ P : Finset (Finset V),
      S.card ≤ P.card ∧ P ⊆ F ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ C ∈ F, ∃ s ∈ S, s ∈ bagUnion B C := by
  classical
  refine F.strongInductionOn ?_
  intro F ih hF
  by_cases hne : F.Nonempty
  · have hapex : ∀ C : F, ∃ a ∈ bagUnion B C.val,
        ∀ t ∈ bagUnion B C.val, a ∈ (treePath hT t root).support := by
      intro C
      obtain ⟨v, hv⟩ := (hF C C.property).1
      obtain ⟨t, ht⟩ := hcover v
      exact exists_apex hT root ⟨t, v, hv, ht⟩ (hF C C.property).2
    choose apex hm ha using hapex
    let score (C : Finset V) := if h : C ∈ F then depth hT root (apex ⟨C, h⟩) else 0
    obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image F score hne
    let s := apex ⟨C, hC⟩
    have hs : s ∈ bagUnion B C := hm ⟨C, hC⟩
    let F' := F.filter fun D => s ∉ bagUnion B D
    have hsub : F' ⊆ F := Finset.filter_subset _ _
    have hnot : C ∉ F' := fun h => (Finset.mem_filter.mp h).2 hs
    have hsmall : F' ⊂ F := by
      apply lt_of_le_of_ne hsub
      intro he
      exact hnot (he.symm ▸ hC)
    obtain ⟨S, P, hcard, hP, hpairs, hhit⟩ :=
      ih F' hsmall (fun D hD => hF D (hsub hD))
    have hdis (D : Finset V) (hD : D ∈ P) : Disjoint C D := by
      apply Finset.disjoint_left.mpr
      intro v hvC hvD
      obtain ⟨t, ht⟩ := hcover v
      have hD' := hP hD
      have hDF := hsub hD'
      let d := apex ⟨D, hDF⟩
      have htC : t ∈ bagUnion B C := ⟨v, hvC, ht⟩
      have htD : t ∈ bagUnion B D := ⟨v, hvD, ht⟩
      have hle : depth hT root d ≤ depth hT root s := by
        simpa only [score, dif_pos hC, dif_pos hDF, s, d] using hmax D hDF
      apply (Finset.mem_filter.mp hD').2
      exact (hF D hDF).2 t htD d (hm ⟨D, hDF⟩) _ (treePath_isPath hT t d) s
        (ancestor_between hT (ha ⟨D, hDF⟩ t htD) (ha ⟨C, hC⟩ t htC) hle)
    refine ⟨insert s S, insert C P, ?_, ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by
        rw [Finset.card_insert_of_notMem (fun h => hnot (hP h))]
        omega)
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hC
      · exact hsub (hP hD)
    · rw [Finset.coe_insert]
      exact hpairs.insert fun D hD _ => hdis D hD
    · intro D hD
      by_cases hsD : s ∈ bagUnion B D
      · exact ⟨s, Finset.mem_insert_self _ _, hsD⟩
      · obtain ⟨t, ht, htD⟩ := hhit D (Finset.mem_filter.mpr ⟨hD, hsD⟩)
        exact ⟨t, Finset.mem_insert_of_mem ht, htD⟩
  · have hE : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩

private def bag_walk {ι V W : Type} {T : SimpleGraph ι} {G : SimpleGraph V}
    (hT : T.IsTree) (B : ι → Finset V)
    (hEdge : ∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t)
    (hConv : ∀ v, TreeConvex T {t | v ∈ B t})
    {H : SimpleGraph W} (f : W → V) (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (C : Finset V) {u v : W} (w : H.Walk u v) :
    (∀ z ∈ w.support, f z ∈ C) →
    ∀ s, f u ∈ B s → ∀ t, f v ∈ B t →
    ∃ q : T.Walk s t, ∀ x ∈ q.support, x ∈ bagUnion B C := by
  induction w with
  | @nil u =>
    intro hw s hs t ht
    refine ⟨treePath hT s t, fun x hx => ⟨f u, ?_, ?_⟩⟩
    · exact hw u (Walk.start_mem_support (Walk.nil : H.Walk u u))
    · exact hConv (f u) s hs t ht _ (treePath_isPath hT s t) x hx
  | @cons u v z e rest ih =>
    intro hw s hs t ht
    obtain ⟨b, hub, hvb⟩ := hEdge (f u) (f v) (hf u v e)
    obtain ⟨q, hq⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) b hvb t ht
    refine ⟨(treePath hT s b).append q, ?_⟩
    intro x hx
    rw [Walk.support_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨f u, hw u (Walk.start_mem_support (rest.cons e)),
        hConv (f u) s hs b hub _ (treePath_isPath hT s b) x hx⟩
    · exact hq x (List.mem_of_mem_tail hx)

private def treePath_support_subset {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {a b : ι} (w p : T.Walk a b) (hp : p.IsPath) :
    p.support ⊆ w.support := by
  classical
  have he : p = (w.toPath : T.Walk a b) :=
    (hT.existsUnique_path a b).unique hp w.toPath.isPath
  exact he ▸ w.support_toPath_subset_support

private def separator {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hG : OMA.S_mo_226341_c3.HasTreeWidthLE G k)
    (r m : ℕ) (hm : 1 ≤ m) (p : V → ℕ) (hTotal : (∑ v, p v) ≤ r * m) :
    ∃ X : Finset V, X.card ≤ (k + 1) * (m - 1) ∧
      ∀ (v : V) (hv : v ∉ X),
        (∑ᶠ w ∈ {w : {w : V // w ∉ X} |
            (G.induce {x : V | x ∉ X}).Reachable ⟨v, hv⟩ ⟨w.1, w.2⟩}, p w.1) ≤ r := by
  classical
  obtain ⟨ι, T, B, hT, hcover, hEdge, hConv, hSize⟩ := hG
  let root : ι := hT.connected.nonempty.some
  let F := (Finset.univ : Finset (Finset V)).filter fun C =>
    r < (∑ v ∈ C, p v) ∧ TreeConvex T (bagUnion B C)
  have hF : ∀ C ∈ F, C.Nonempty ∧ TreeConvex T (bagUnion B C) := by
    intro C hC
    have hc := (Finset.mem_filter.mp hC).2
    refine ⟨?_, hc.2⟩
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [he] using hc.1
  obtain ⟨S, P, hSP, hPF, hDisjoint, hHit⟩ := pack_and_hit hT root B hcover F hF
  have hSum : (∑ C ∈ P, ∑ w ∈ C, p w) ≤ r * m := by
    calc
      (∑ C ∈ P, ∑ w ∈ C, p w) = ∑ w ∈ P.biUnion id, p w :=
        (Finset.sum_biUnion (f := p) hDisjoint).symm
      _ ≤ ∑ v, p v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ r * m := hTotal
  have hLower : P.card * (r + 1) ≤ ∑ C ∈ P, ∑ w ∈ C, p w := by
    calc
      P.card * (r + 1) = ∑ _C ∈ P, (r + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun C hC =>
        Nat.succ_le_of_lt (Finset.mem_filter.mp (hPF hC)).2.1
  have hCount : S.card ≤ m - 1 := by
    apply hSP.trans
    by_contra h
    have hl : m ≤ P.card := by omega
    have hu := (Nat.mul_le_mul_right (r + 1) hl).trans (hLower.trans hSum)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m r] at hu
    omega
  let bagFin := B
  let X := S.biUnion bagFin
  refine ⟨X, ?_, ?_⟩
  · calc
      X.card ≤ S.card * (k + 1) := Finset.card_biUnion_le_card_mul S bagFin _ (by
        intro s _
        exact hSize s)
      _ ≤ (k + 1) * (m - 1) := by
        rw [Nat.mul_comm S.card]
        exact Nat.mul_le_mul_left _ hCount
  · intro v hv
    let R := {w : V // w ∉ X}
    let H := G.induce {w : V | w ∉ X}
    let V₀ : R := ⟨v, hv⟩
    let K : Set R := {w | H.Reachable V₀ w}
    let Kf := (Set.toFinite K).toFinset
    let emb : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let C := Kf.map emb
    change (∑ᶠ w ∈ K, p w.val) ≤ r
    rw [finsum_mem_eq_finite_toFinset_sum (fun w : R => p w.val) (Set.toFinite K)]
    have hsumC : (∑ x ∈ C, p x) = ∑ w ∈ Kf, p w.val := Finset.sum_map _ _ _
    by_contra h
    have hOver : r < ∑ u ∈ C, p u := hsumC.symm ▸ lt_of_not_ge h
    have hMem (u : R) (hu : H.Reachable V₀ u) : u.val ∈ C :=
      Finset.mem_map.mpr ⟨u, (Set.toFinite K).mem_toFinset.mpr hu, rfl⟩
    have hC : TreeConvex T (bagUnion B C) := by
      intro s hs t ht z hz x hx
      obtain ⟨u, hu, hus⟩ := hs
      obtain ⟨w, hw, hwt⟩ := ht
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
      have huR : H.Reachable V₀ u' := (Set.toFinite K).mem_toFinset.mp hu'
      have hwR : H.Reachable V₀ w' := (Set.toFinite K).mem_toFinset.mp hw'
      obtain ⟨q⟩ := huR.symm.trans hwR
      have hq : ∀ y ∈ q.support, (y : R).val ∈ C := by
        intro y hy
        exact hMem y (huR.trans ((q.takeUntil y hy).reachable))
      obtain ⟨path, hp⟩ := bag_walk hT B hEdge (fun v s hs t ht => hConv v s t hs ht) Subtype.val
        (fun _ _ he => he) C q hq s hus t hwt
      exact hp x (treePath_support_subset hT path z hz hx)
    have hCF : C ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOver, hC⟩
    obtain ⟨s, hs, u, hu, hub⟩ := hHit C hCF
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hu
    exact w.property (Finset.mem_biUnion.mpr ⟨s, hs, hub⟩)

private def upper (k m : ℕ) (hm : 1 ≤ m) : IsSepBound k m ((k + 1) * (m - 1)) := by
  intro V inst G hG r hr p hp
  exact separator G k hG r m hm p hp
private def weak (k m b : ℕ) (hm : 1 ≤ m) (hb : IsSepBound k m b) : m - 1 ≤ b := by
  classical
  let V := Fin (m-1)
  have hw : HasTreeWidthLE (⊥ : SimpleGraph V) k := by
    let B : Option V → Finset V := fun i => i.toFinset
    refine ⟨Option V, starGraph none, B, isTree_starGraph _, fun v => ⟨some v, by simp [B]⟩,
      fun _ _ h => False.elim h, ?_, ?_⟩
    · intro v s t hs ht w hp x hx
      simp [B] at hs ht
      subst s t
      have hw : w = .nil := (isTree_starGraph none).existsUnique_path _ _ |>.unique hp Walk.IsPath.nil
      subst w
      simp at hx
      simp [hx, B]
    · intro t
      cases t <;> simp [B]
  obtain ⟨X,hX,h⟩ := hb V ⊥ hw m hm (fun _ => m+1) (by
    simp [V]
    have := Nat.sub_add_cancel hm
    nlinarith)
  have hall : ∀ v : V, v ∈ X := by
    intro v
    by_contra hv
    specialize h v hv
    unfold compPebbles at h
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at h
    have hu : (⟨v,hv⟩ : {x : V // x ∉ X}) ∈ (Set.toFinite {w : {x : V // x ∉ X} |
        ((⊥ : SimpleGraph V).induce {x | x ∉ X}).Reachable ⟨v,hv⟩ w}).toFinset :=
      by simp
    exact (Nat.not_succ_le_self m) ((Finset.single_le_sum (f := fun _ => m+1)
      (fun _ _ => Nat.zero_le _) hu).trans h)
  rw [Finset.eq_univ_of_forall hall] at hX
  simpa [V] using hX
private def forest (k m : ℕ) (hk : k ≤ 1) (hm : 1 ≤ m) : IsSepBound k m (m-1) := by
  classical
  intro V inst G hG r hr p hTotal
  obtain ⟨ι, T, B, hT, hcover, hEdge, hConv, hSize⟩ := hG
  let root : ι := hT.connected.nonempty.some
  have hex (v : V) := exists_apex hT root (S := {t | v ∈ B t}) (hcover v)
    (fun s hs t ht => hConv v s t hs ht)
  choose top ht ha using hex
  let e := Fintype.equivFin V
  let d (v : V) := depth hT root (top v)
  let f (v : V) := d v * Fintype.card V + (e v).val
  have mono {u v : V} (h : f u ≤ f v) : d u ≤ d v := by
    by_contra! h'
    have hmul := Nat.mul_le_mul_right (Fintype.card V) h'
    rw [Nat.succ_mul] at hmul
    unfold f at h
    have := (e v).isLt
    omega
  have inj : Function.Injective f := by
    intro x y he
    have hd := le_antisymm (mono he.le) (mono he.ge)
    unfold f at he
    rw [hd] at he
    exact e.injective (Fin.ext (Nat.add_left_cancel he))
  have earlier {u v : V} (h : G.Adj u v) (hle : f u ≤ f v) : u ∈ B (top v) := by
    obtain ⟨t,hu,hv⟩ := hEdge _ _ h
    exact hConv u t (top u) hu (ht u) _ (treePath_isPath hT t (top u)) _
      (ancestor_between hT (ha u t hu) (ha v t hv) (mono hle))
  let E (u v : V) := G.Adj u v ∧ f u < f v
  have unique {u v w : V} (h : E u w) (g : E v w) : u = v := by
    by_contra ne
    have sub : ({u,v,w} : Finset V) ⊆ B (top w) := by
      intro z hz
      simp at hz
      rcases hz with rfl | rfl | rfl
      · exact earlier h.1 h.2.le
      · exact earlier g.1 g.2.le
      · exact ht _
    have hc := (Finset.card_le_card sub).trans (hSize _)
    simp [ne,h.1.ne,g.1.ne] at hc
    omega
  have step {a x y : V} (h : ReflTransGen E a x) (g : G.Adj x y) (hne : a ≠ x) :
      ReflTransGen E a y := by
    rcases lt_or_gt_of_ne (mt (@inj x y) g.ne) with hl | hl
    · exact h.tail ⟨g,hl⟩
    · cases h with
      | refl => exact (hne rfl).elim
      | tail h' he => exact unique he ⟨g.symm,hl⟩ ▸ h'
  let Conn (C : Finset V) := ∀ Q : V → Prop,
    (∀ x ∈ C, ∀ y ∈ C, G.Adj x y → Q x → Q y) →
    ∀ x ∈ C, Q x → ∀ y ∈ C, Q y
  let F := (Finset.univ : Finset (Finset V)).filter fun C =>
    r < (∑ v ∈ C, p v) ∧ Conn C
  have pack (A : Finset (Finset V)) (sub : A ⊆ F) :
      ∃ S : Finset V, ∃ P : Finset (Finset V),
      S.card ≤ P.card ∧ P ⊆ A ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ C ∈ A, ∃ s ∈ S, s ∈ C := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hn : A.Nonempty
      · have amin (C : A) : ∃ a ∈ C.val, ∀ x ∈ C.val, f a ≤ f x := by
          apply Finset.exists_min_image
          by_contra he
          have hh := (Finset.mem_filter.mp (sub C.property)).2.1
          simp [Finset.not_nonempty_iff_eq_empty.mp he] at hh
        choose a am al using amin
        let score (C : Finset V) := if h : C ∈ A then f (a ⟨C,h⟩) else 0
        obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image A score hn
        let s := a ⟨C,hC⟩
        have hs : s ∈ C := am _
        let A' := A.filter fun D => s ∉ D
        have hsub : A' ⊆ A := Finset.filter_subset _ _
        have hnot : C ∉ A' := fun h => (Finset.mem_filter.mp h).2 hs
        obtain ⟨S,P,hSP,hP,hpair,hit⟩ := ih A' (by grind) (hsub.trans sub)
        have dis (D) (hD : D ∈ P) : Disjoint C D := by
          apply Finset.disjoint_left.mpr
          intro v hv hw
          have hd := hsub (hP hD)
          have ns := (Finset.mem_filter.mp (hP hD)).2
          have hv' : ReflTransGen E s v := by
            refine (Finset.mem_filter.mp (sub hC)).2.2 (ReflTransGen E s) ?_ s hs .refl v hv
            intro x _ y hy g hx
            by_cases eq : s = x
            · subst x
              exact hx.tail ⟨g,lt_of_le_of_ne (al ⟨C,hC⟩ y hy) (mt (@inj s y) g.ne)⟩
            exact step hx g eq
          have hpath : ReflTransGen E s (a ⟨D,hd⟩) :=
            (Finset.mem_filter.mp (sub hd)).2.2 (ReflTransGen E s)
              (fun x hx _ _ g h => step h g (fun eq => ns (eq.symm ▸ hx)))
              v hw hv' _ (am _)
          have inc {x : V} (h : ReflTransGen E s x) : f s ≤ f x := by
            induction h with
            | refl => exact le_rfl
            | tail _ g ih' => exact ih'.trans g.2.le
          have le : f (a ⟨D,hd⟩) ≤ f s := by simpa [score,hd,hC,s] using hmax D hd
          exact ns ((inj (le_antisymm le (inc hpath))) ▸ am ⟨D,hd⟩)
        refine ⟨insert s S, insert C P, ?_, ?_, ?_, ?_⟩
        · apply (Finset.card_insert_le _ _).trans
          rw [Finset.card_insert_of_notMem (fun h => hnot (hP h))]
          omega
        · grind
        · rw [Finset.coe_insert]
          exact hpair.insert fun D hD _ => dis D hD
        · grind
      · simp_all
  obtain ⟨S,P,hSP,hPF,hDisjoint,hHit⟩ := pack F (Finset.Subset.refl _)
  have hSum : (∑ C ∈ P, ∑ w ∈ C, p w) ≤ r * m := by
    calc
      (∑ C ∈ P, ∑ w ∈ C, p w) = ∑ w ∈ P.biUnion id, p w :=
        (Finset.sum_biUnion (f := p) hDisjoint).symm
      _ ≤ ∑ v, p v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ r * m := hTotal
  have hLower : P.card * (r + 1) ≤ ∑ C ∈ P, ∑ w ∈ C, p w := by
    calc
      P.card * (r + 1) = ∑ _C ∈ P, (r + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun C hC =>
        Nat.succ_le_of_lt (Finset.mem_filter.mp (hPF hC)).2.1
  have hCount : S.card ≤ m - 1 := by
    apply hSP.trans
    by_contra h
    have hl : m ≤ P.card := by omega
    have hu := (Nat.mul_le_mul_right (r + 1) hl).trans (hLower.trans hSum)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m r] at hu
    omega
  let X := S
  refine ⟨X,hCount,?_⟩
  · intro v hv
    let R := {w : V // w ∉ X}
    let H := G.induce {w : V | w ∉ X}
    let V₀ : R := ⟨v, hv⟩
    let K : Set R := {w | H.Reachable V₀ w}
    let Kf := (Set.toFinite K).toFinset
    let emb : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let C := Kf.map emb
    change (∑ᶠ w ∈ K, p w.val) ≤ r
    rw [finsum_mem_eq_finite_toFinset_sum (fun w : R => p w.val) (Set.toFinite K)]
    have hsumC : (∑ x ∈ C, p x) = ∑ w ∈ Kf, p w.val := Finset.sum_map _ _ _
    by_contra h
    have hOver : r < ∑ u ∈ C, p u := hsumC.symm ▸ lt_of_not_ge h
    have hMem (u : R) (hu : H.Reachable V₀ u) : u.val ∈ C :=
      Finset.mem_map.mpr ⟨u, (Set.toFinite K).mem_toFinset.mpr hu, rfl⟩
    have hc : Conn C := by
      intro Q hQ x hx hqx y hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
      have huR : H.Reachable V₀ u := (Set.toFinite K).mem_toFinset.mp hu
      have hwR : H.Reachable V₀ w := (Set.toFinite K).mem_toFinset.mp hw
      obtain ⟨q⟩ := huR.symm.trans hwR
      suffices ∀ {i j : R}, H.Walk i j → H.Reachable V₀ i → Q i.val → Q j.val from this q huR hqx
      intro i j path
      induction path with
      | nil => exact fun _ h => h
      | cons adj _ ih =>
        intro hi qi
        have hj := hi.trans adj.reachable
        exact ih hj (hQ _ (hMem _ hi) _ (hMem _ hj) adj qi)
    obtain ⟨s,hs,hsC⟩ := hHit C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOver,hc⟩)
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hsC
    exact w.property hs
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_226341_c3.main := by
  have lower (k n b : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (hb : IsSepBound k (n+1) b) :
      (k+1)*n ≤ b := by
    classical
    let I := Fin (k+1)
    let A : I := ⟨0,by omega⟩
    let Z : I := ⟨1,by omega⟩
    have az : A ≠ Z := by intro he; have := congrArg Fin.val he; simp [A,Z] at this
    let M := (2*n+1)*(k+1)
    let N := M + (k+1)
    let L := Bool × Fin N
    let W := Option (I ⊕ L)
    let V := Fin (n+1) ⊕ (Fin n × W)
    let U := Fin (n+1) ⊕ (Fin n × Option (Option L))
    let d (i : Fin (n+1)) : V := .inl i
    let v (i : Fin n) (w : W) : V := .inr (i,w)
    let x (i : Fin n) := v i none
    let c (i : Fin n) (a : I) := v i (some (.inl a))
    let l (i : Fin n) (z : L) := v i (some (.inr z))
    let D (i : Fin (n+1)) : U := .inl i
    let P (i : Fin n) : U := .inr (i,none)
    let C (i : Fin n) : U := .inr (i,some none)
    let Y (i : Fin n) (z : L) : U := .inr (i,some (some z))
    let root := D 0
    let par : U → U := Sum.elim (Fin.cases root (fun i => D i.castSucc))
      (fun p => match p.2 with
      | none => D p.1.succ
      | some none => P p.1
      | some (some _) => C p.1)
    let T := SimpleGraph.fromRel (fun a b : U => par a = b)
    have link (a : U) : T.Reachable a (par a) := by
      by_cases h : a = par a
      · rw [← h]
      exact Adj.reachable (show T.Adj a (par a) from ⟨h,Or.inl rfl⟩)
    have dr (i) : T.Reachable (D i) root := by
      induction i using Fin.induction with
      | zero => exact Reachable.rfl
      | succ i ih =>
        apply (link _).trans
        simpa [par,D] using ih
    have allr (a) : T.Reachable a root := by
      rcases a with i|⟨i,_|(_|z)⟩
      · exact dr i
      · exact (link _).trans (dr _)
      · exact (link _).trans ((link _).trans (dr _))
      · exact (link _).trans ((link _).trans ((link _).trans (dr _)))
    have ht : T.IsTree := by
      have hc : T.Connected := ⟨fun a b => (allr a).trans (allr b).symm⟩
      refine isTree_iff_connected_and_card.mpr ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
      let E := (Finset.univ : Finset U).erase root
      have sub : T.edgeFinset ⊆ E.image (fun a => s(a,par a)) := by
        intro e
        induction e using Sym2.inductionOn with
        | _ a b =>
          rw [mem_edgeFinset,mem_edgeSet]
          intro h
          have aux (u : U) (hu : u ≠ par u) : u ∈ E := by
            simp [E]
            rintro rfl
            exact hu (by simp [root,par,D])
          rcases h.2 with he|he
          · subst b
            exact Finset.mem_image.mpr ⟨a,aux a h.ne,rfl⟩
          · subst a
            exact Finset.mem_image.mpr ⟨b,aux b h.ne.symm,Sym2.eq_swap⟩
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card]
      have := (Finset.card_le_card sub).trans Finset.card_image_le
      simp [E] at this
      have : 0 < Fintype.card U := Fintype.card_pos
      omega
    let R (i : Fin n) : Finset V := Finset.univ.image (c i)
    let skip (z : Bool) := if z then A else Z
    let B : U → Finset V := Sum.elim (Fin.cases {d 0}
      (fun i => {d i.castSucc,d i.succ,x i}))
      (fun p => match p.2 with
      | none => {x p.1,c p.1 A,c p.1 Z}
      | some none => R p.1
      | some (some z) => insert (l p.1 z) ((R p.1).erase (c p.1 (skip z.1))))
    have rc (i a) : c i a ∈ R i := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have cc (i) : (R i).card = k+1 := by
      have inj : Function.Injective (c i) := by intro a b h; injection h with h; injection h with _ h; injection h with h; exact Sum.inl.inj h
      simp [R,Finset.card_image_of_injective _ inj,I]
    let G := SimpleGraph.fromRel (fun u w : V => ∃ t, u ∈ B t ∧ w ∈ B t)
    let top : V → U := Sum.elim D (fun p => match p.2 with
      | none => D p.1.succ
      | some (.inl _) => C p.1
      | some (.inr z) => Y p.1 z)
    have cover (w) : w ∈ B (top w) := by
      rcases w with i|⟨i,_|(a|z)⟩
      · cases i using Fin.cases <;> simp [top,D,B,d]
      · simp [top,D,B,x,v]
      · exact rc i a
      · exact Finset.mem_insert_self _ _
    have near (w t) (h : w ∈ B t) : t = top w ∨ T.Adj t (top w) := by
      rcases t with i|⟨i,_|(_|z)⟩
      · cases i using Fin.cases with
        | zero => simp [B,d] at h; subst w; exact Or.inl rfl
        | succ i =>
          simp [B] at h
          rcases h with rfl|rfl|rfl
          · exact Or.inr ⟨by intro h; have he : i.succ = i.castSucc := Sum.inl.inj h; have hh := congrArg Fin.val he; simp at hh,Or.inl (by simp [par,D,top,d])⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
      · change w ∈ ({x i,c i A,c i Z} : Finset V) at h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact Or.inr ⟨by simp [top,x,v,D],Or.inl rfl⟩
        all_goals exact Or.inr ⟨by intro h; have := congrArg Prod.snd (Sum.inr.inj h); simp at this,Or.inr rfl⟩
      · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (show w ∈ R i from h)
        exact Or.inl rfl
      · change w ∈ insert (l i z) ((R i).erase _) at h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact Or.inl rfl
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h)
        exact Or.inr ⟨by intro h; have := congrArg Prod.snd (Sum.inr.inj h); simp at this,Or.inl rfl⟩
    have tree : HasTreeWidthLE G k := by
      refine ⟨U,T,B,ht,fun w => ⟨_,cover w⟩,?_,?_,?_⟩
      · intro u w h
        rcases h.2 with h|⟨t,hw,hu⟩
        · exact h
        · exact ⟨t,hu,hw⟩
      · intro w s t hs ht' q hp a ha
        have aux (u) (hu : w ∈ B u) : ∃ p : T.Walk u (top w), ∀ y ∈ p.support, w ∈ B y := by
          rcases near w u hu with rfl|e
          · exact ⟨.nil,by simpa using cover w⟩
          · exact ⟨e.toWalk,by simp [Adj.toWalk,hu,cover]⟩
        obtain ⟨p,hp'⟩ := aux s hs
        obtain ⟨r,hr⟩ := aux t ht'
        have hh := treePath_support_subset ht (p.append r.reverse) q hp ha
        rw [Walk.support_append] at hh
        rcases List.mem_append.mp hh with h|h
        · exact hp' a h
        · exact hr a (by simpa using List.mem_of_mem_tail h)
      · have three (u w y : V) : ({u,w,y} : Finset V).card ≤ k+1 := by
          have := Finset.card_insert_le u {w,y}
          have := Finset.card_insert_le w {y}
          simp only [Finset.card_singleton] at *
          omega
        rintro (i|⟨i,_|(_|z)⟩)
        · cases i using Fin.cases <;> simp [B,three]
        · exact three _ _ _
        · exact (cc i).le
        · apply (Finset.card_insert_le (l i z) ((R i).erase (c i (skip z.1)))).trans
          rw [Finset.card_erase_of_mem (rc _ _),cc]
          omega
    let p : V → ℕ := Sum.elim (fun i => if i = 0 then M+1 else 0)
      (fun z => Option.elim z.2 0 (Sum.elim (fun _ => 0) (fun _ => 1)))
    have tot : (∑ w, p w) ≤ 2*M*(n+1) := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,p,W,L]
      unfold N M
      nlinarith
    obtain ⟨X,hX,good⟩ := hb V G tree (2*M) (by unfold M; nlinarith) p tot
    let cost (w : V) := if w ∈ X then 1 else 0
    let pay (i : Fin n) := ∑ w : W, cost (v i w)
    have total : cost (d 0) + ∑ i : Fin n, (pay i + cost (d i.succ)) = X.card := by
      have hh : (∑ w, cost w) = X.card := by simp [cost]
      rw [← hh,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib]
      unfold pay v d
      ac_rfl
    let H := G.induce {w | w ∉ X}
    let J (u w : V) := ∃ (hu : u ∉ X) (hw : w ∉ X), H.Reachable ⟨u,hu⟩ ⟨w,hw⟩
    have tr {u w y} (h : J u w) (g : J w y) : J u y := by
      obtain ⟨hu,hw,h⟩ := h
      obtain ⟨_,hy,g⟩ := g
      exact ⟨hu,hy,h.trans g⟩
    have jo {u w t} (hu : u ∉ X) (hw : w ∉ X) (a : u ∈ B t) (b : w ∈ B t) : J u w := by
      refine ⟨hu,hw,?_⟩
      by_cases e : u = w
      · subst w; exact Reachable.rfl
      apply Adj.reachable; exact (show G.Adj u w from ⟨e,Or.inl ⟨t,a,b⟩⟩)
    have limit (u : V) (S : Finset V) (hs : ∀ w ∈ S, J u w) : (∑ w ∈ S,p w) ≤ 2*M := by
      by_cases hu : u ∈ X
      · have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => (hs w hw).choose hu
        simp [he]
      specialize good u hu
      let K := {w : {w : V // w ∉ X} | H.Reachable ⟨u,hu⟩ w}
      change (∑ᶠ w ∈ K, p w.val) ≤ _ at good
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite K)] at good
      let emb : {w : V // w ∉ X} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
      apply le_trans _ (show (∑ w ∈ (Set.toFinite K).toFinset.map emb,p w) ≤ 2*M by
        rw [Finset.sum_map]; exact good)
      apply Finset.sum_le_sum_of_subset
      intro w hw
      obtain ⟨_,hw',h⟩ := hs w hw
      exact Finset.mem_map.mpr ⟨⟨w,hw'⟩,(Set.toFinite K).mem_toFinset.mpr h,rfl⟩
    let past (j : Fin (n+1)) (w : V) := match w with
      | .inl _ => True
      | .inr z => z.1.val < j.val
    let heavy (j : Fin (n+1)) := ∃ S : Finset V,
      M < (∑ w ∈ S, p w) ∧ ∀ w ∈ S, past j w ∧ J (d j) w
    let bonus (j : Fin (n+1)) := if heavy j then 0 else 1
    have start : bonus 0 ≤ cost (d 0) := by
      by_cases h : d 0 ∈ X
      · simp [bonus,cost,h]; split <;> omega
      have hh : heavy 0 := ⟨{d 0},by simp [p,d],by
        intro w hw; obtain rfl := Finset.mem_singleton.mp hw
        exact ⟨trivial,h,h,Reachable.rfl⟩⟩
      simp [bonus,hh]
    have step (i : Fin n) : k+1 + bonus i.succ ≤ pay i + cost (d i.succ) + bonus i.castSucc := by
      let u := d i.castSucc
      let w := d i.succ
      have bd : B (D i.succ) = {u,w,x i} := by simp [B,D,u,w]
      have prop (h : heavy i.castSucc) (hw : w ∉ X) : heavy i.succ := by
        obtain ⟨S,hs,hh⟩ := h
        refine ⟨S,hs,?_⟩
        intro y hy
        obtain ⟨hp,hj⟩ := hh y hy
        refine ⟨?_,tr (jo (t := D i.succ) hw hj.choose (by simp [bd,w]) (by simp [bd,u])) hj⟩
        cases y <;> simp [past] at hp ⊢
        omega
      by_cases big : k+1 ≤ pay i
      · by_cases hw : w ∈ X
        · have : cost (d i.succ) = 1 := if_pos hw
          unfold bonus; split_ifs <;> omega
        by_cases h : heavy i.castSucc
        · simp [bonus,prop h hw]; omega
        simp [bonus,h]; split <;> omega
      have small : pay i ≤ k := by omega
      let F (z : Bool) := ((Finset.univ : Finset (Fin N)).image (fun j => l i (z,j))) \ X
      have fm {z y} (hy : y ∈ F z) : ∃ j, y = l i (z,j) ∧ y ∉ X := by
        obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
        exact ⟨j,e.symm,h'⟩
      have li {z z' j j'} (he : l i (z,j) = l i (z',j')) : z = z' ∧ j = j' := by
        have hh := congrArg Prod.snd (Sum.inr.inj he)
        exact Prod.mk.inj (Sum.inr.inj (Option.some.inj hh))
      have mass (z) : M < ∑ y ∈ F z,p y := by
        have inj : Function.Injective (fun j => l i (z,j)) := fun _ _ he => (li he).2
        let S := (Finset.univ : Finset (Fin N)).image (fun j => l i (z,j))
        have sc : S.card = N := by simp [S,Finset.card_image_of_injective _ inj]
        have hsum : (∑ y ∈ S,cost y) ≤ pay i := by
          rw [show S = _ from rfl,Finset.sum_image inj.injOn]
          unfold pay
          let e : Fin N ↪ W := ⟨fun j => some (.inr (z,j)),by
            intro a b h; exact (Prod.mk.inj (Sum.inr.inj (Option.some.inj h))).2⟩
          have h := Finset.sum_le_sum_of_subset (f := fun a => cost (v i a)) (Finset.subset_univ (Finset.univ.map e))
          rw [Finset.sum_map] at h
          exact h
        have hcard : (S ∩ X).card ≤ k := by simpa [cost] using hsum.trans small
        have hle : S.card ≤ (F z).card + (S ∩ X).card := by
          rw [show F z = S \ X from rfl, Finset.card_sdiff_add_card_inter]
        rw [Finset.sum_congr (s₂ := F z) (g := fun _ => 1) rfl (by
          intro y hy; obtain ⟨j,rfl,_⟩ := fm hy; rfl)]
        simp only [Finset.sum_const,smul_eq_mul,mul_one]
        unfold N at sc
        omega
      have reach {a z} (ha : c i a ∉ X) (hne : a ≠ skip z) :
          ∀ y ∈ F z, J (c i a) y := by
        intro y hy
        obtain ⟨j,rfl,hj⟩ := fm hy
        apply jo (t := Y i (z,j)) ha hj
        · apply Finset.mem_insert_of_mem
          exact Finset.mem_erase.mpr ⟨fun he => hne (Sum.inl.inj (Option.some.inj
            (congrArg Prod.snd (Sum.inr.inj he)))),rc _ _⟩
        · exact Finset.mem_insert_self _ _
      have one : ∃ z, ∀ a, c i a ∉ X → a = skip z := by
        by_contra! h
        obtain ⟨a,ha,ea⟩ := h false
        obtain ⟨b,hb,eb⟩ := h true
        have dis : Disjoint (F false) (F true) := by
          apply Finset.disjoint_left.mpr
          intro y hy hy'
          obtain ⟨j,rfl,_⟩ := fm hy
          obtain ⟨j',he,_⟩ := fm hy'
          exact Bool.false_ne_true (li he).1
        have g := limit (c i a) (F false ∪ F true) (by
          intro y hy
          rcases Finset.mem_union.mp hy with h|h
          · exact reach ha ea y h
          exact tr (jo (t := C i) ha hb (rc _ _) (rc _ _)) (reach hb eb y h))
        rw [Finset.sum_union dis] at g
        have := mass false
        have := mass true
        omega
      obtain ⟨z,hz⟩ := one
      have paybound : cost (x i) + (∑ a,cost (c i a)) ≤ pay i := by
        unfold pay W
        rw [Fintype.sum_option,Fintype.sum_sum_type]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _
      have sum : (∑ a,cost (c i a)) = cost (c i (skip z)) + k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (skip z))]
        congr 1
        rw [Finset.sum_congr (g := fun _ => 1) rfl (by
          intro a ha
          exact if_pos (by by_contra hn; exact (Finset.mem_erase.mp ha).1 (hz a hn)))]
        simp [I]
      have hx : x i ∉ X := by
        intro h; have : cost (x i) = 1 := if_pos h; omega
      have hc : c i (skip z) ∉ X := by
        intro h; have : cost (c i (skip z)) = 1 := if_pos h; omega
      have hlink : J (x i) (c i (skip z)) := by
        apply jo (t := P i) hx hc
        · exact Finset.mem_insert_self _ _
        · change c i (skip z) ∈ ({x i,c i A,c i Z} : Finset V)
          cases z <;> simp [skip]
      have hj (y) (hy : y ∈ F (!z)) : J (x i) y :=
        tr hlink (reach hc (by cases z <;> simp [skip,az,Ne.symm az]) y hy)
      have notpast : ¬ heavy i.castSucc := by
        rintro ⟨S,hs,hh⟩
        have dis : Disjoint S (F (!z)) := by
          apply Finset.disjoint_left.mpr
          intro y hy hy'
          obtain ⟨j,rfl,_⟩ := fm hy'
          have := (hh _ hy).1
          simp [past,l,v] at this
        have g := limit (x i) (S ∪ F (!z)) (by
          intro y hy
          rcases Finset.mem_union.mp hy with h|h
          · have r := (hh _ h).2
            exact tr (jo (t := D i.succ) hx r.choose (by simp [bd,w]) (by simp [bd,u])) r
          exact hj y h)
        rw [Finset.sum_union dis] at g
        have := mass (!z)
        omega
      have hp : bonus i.castSucc = 1 := if_neg notpast
      by_cases hw : w ∈ X
      · have : cost (d i.succ) = 1 := if_pos hw
        have : bonus i.succ ≤ 1 := by unfold bonus; split <;> omega
        omega
      have hw' : heavy i.succ := by
        refine ⟨F (!z),mass _,?_⟩
        intro y hy
        refine ⟨?_,tr (jo (t := D i.succ) hw hx (by simp [bd,w]) (by simp [bd,w])) (hj y hy)⟩
        obtain ⟨j,rfl,_⟩ := fm hy
        simp [past,l,v]
      have : bonus i.succ = 0 := if_pos hw'
      omega
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f := fun i => pay i + cost (d i.succ))] at hh
    have he := (Fin.sum_univ_succ bonus).symm.trans (Fin.sum_univ_castSucc bonus)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    rw [Nat.mul_comm]
    omega

  intro k m hm
  by_cases hk : k ≤ 1
  · rw [exactF, if_pos hk]
    exact ⟨forest k m hk hm, fun b hb => weak k m b hm hb⟩
  rw [exactF, if_neg hk]
  refine ⟨upper k m hm, ?_⟩
  intro b hb
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    by_cases hn : 1 ≤ n
    · exact lower k n b (by omega) hn hb
    simp [show n = 0 by omega]
end
