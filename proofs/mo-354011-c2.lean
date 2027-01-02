import OMAStatements.S_mo_354011_c2

open OMA.S_mo_354011_c2

namespace OMA.S_mo_354011_c2
variable {α : Type} [DecidableEq α]
variable {F : Finset (Finset α)} {X Y : Finset α} {x y : α}

private theorem mem_ground : x ∈ ground F ↔ ∃ S ∈ F, x ∈ S := by
  simp [ground]

private theorem proj_ground : ground (project F X) = ground F \ X := by
  ext z
  simp only [mem_ground, project, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hz⟩
    obtain ⟨hz,hX⟩ := Finset.mem_sdiff.mp hz
    exact ⟨⟨S,hS,hz⟩,hX⟩
  · rintro ⟨⟨S,hS,hz⟩,hX⟩
    exact ⟨S \ X, ⟨S,hS,rfl⟩,Finset.mem_sdiff.mpr ⟨hz,hX⟩⟩

private theorem proj_closed (h : unionClosed F) : unionClosed (project F X) := by
  intro A hA B hB
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
  apply Finset.mem_image.mpr
  refine ⟨S ∪ T,h S hS T hT,?_⟩
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

private theorem proj_twice : project (project F X) Y = project F (X ∪ Y) := by
  unfold project
  rw [Finset.image_image]
  congr 1
  funext S
  ext z
  simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_union]
  tauto

private theorem discard_one : discarded F {x} = twins F x := by
  ext S
  simp only [discarded, twins, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨T,hT,hST,hEq⟩
    have hsub : T ⊆ insert x S := by
      intro z hz
      by_cases he : z = x
      · simp [he]
      · have : z ∈ T \ {x} := by simp [hz,he]
        rw [hEq] at this
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp this).1
    have hx : x ∉ S := by
      intro hx
      have hEq' : insert x S = S := Finset.insert_eq_of_mem hx
      rw [hEq'] at hsub
      exact (not_le_of_gt hST) hsub
    have hxT : x ∈ T := by
      by_contra hn
      apply (not_le_of_gt hST)
      intro z hz
      rcases Finset.mem_insert.mp (hsub hz) with rfl | hs
      · exact (hn hz).elim
      · exact hs
    exact ⟨hx, (Finset.Subset.antisymm hsub (Finset.insert_subset_iff.mpr ⟨hxT,hST.le⟩)) ▸ hT⟩
  · rintro ⟨hx,hT⟩
    refine ⟨insert x S,hT,Finset.ssubset_insert hx,?_⟩
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem count_split (h : unionClosed F) :
    (project F X).card + (discarded F X).card = F.card ∧
    ∀ y ∉ X, freq (project F X) y + freq (discarded F X) y = freq F y := by
  classical
  let K := F.filter fun S => S ∉ discarded F X
  have fiber (S : Finset α) (hS : S ∈ F) : ∃ T ∈ K, T \ X = S \ X := by
    let P := F.filter fun T => T \ X = S \ X
    have hn : P.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨hS,rfl⟩⟩
    obtain ⟨T,hT,hm⟩ := P.exists_maximal hn
    have hp := Finset.mem_filter.mp hT
    refine ⟨T,Finset.mem_filter.mpr ⟨hp.1,?_⟩,hp.2⟩
    intro hd
    obtain ⟨U,hU,hu,he⟩ := (Finset.mem_filter.mp hd).2
    exact (not_le_of_gt hu) (hm (Finset.mem_filter.mpr ⟨hU,he.trans hp.2⟩) hu.le)
  have inj : Set.InjOn (fun S : Finset α => S \ X) ↑K := by
    intro S hs T ht he
    have hs' := Finset.mem_filter.mp hs
    have ht' := Finset.mem_filter.mp ht
    have hu : S ∪ T ∈ F := h S hs'.1 T ht'.1
    have he' : (S ∪ T) \ X = S \ X := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have hz := Finset.ext_iff.mp he z
      simp only [Finset.mem_sdiff] at hz
      tauto
    have aux (A : Finset α) (ha : A ∈ K) (hle : A ⊆ S ∪ T)
        (heA : (S ∪ T) \ X = A \ X) : A = S ∪ T := by
      by_contra hn
      have ha' := Finset.mem_filter.mp ha
      exact ha'.2 (Finset.mem_filter.mpr ⟨ha'.1,S ∪ T,hu,lt_of_le_of_ne hle hn,heA⟩)
    exact (aux S hs Finset.subset_union_left he').trans
      (aux T ht Finset.subset_union_right (he'.trans he)).symm
  have split (p : Finset α → Prop) [DecidablePred p] :
      (K.filter p).card + ((discarded F X).filter p).card = (F.filter p).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext S
      simp only [K, discarded, Finset.mem_union, Finset.mem_filter]
      tauto
    · exact Finset.disjoint_left.mpr fun S ha hb =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 (Finset.mem_filter.mp hb).1
  have image_count (p q : Finset α → Prop) [DecidablePred p] [DecidablePred q]
      (hp : ∀ S, p S ↔ q (S \ X)) :
      ((project F X).filter q).card = (K.filter p).card := by
    have he : (K.filter p).image (fun S => S \ X) = (project F X).filter q := by
      ext T
      simp only [project, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨S,⟨hs,hpS⟩,rfl⟩
        exact ⟨⟨S,(Finset.mem_filter.mp hs).1,rfl⟩,(hp S).mp hpS⟩
      · rintro ⟨⟨S,hs,rfl⟩,hq⟩
        obtain ⟨U,hu,he⟩ := fiber S hs
        exact ⟨U,⟨hu,(hp U).mpr (he.symm ▸ hq)⟩,he⟩
    rw [← he,Finset.card_image_of_injOn]
    exact fun _ ha _ hb => inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
  constructor
  · have hi := image_count (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    simp only [Finset.filter_true] at hi
    rw [hi]
    simpa only [Finset.filter_true] using split (fun _ => True)
  · intro y hy
    unfold freq
    rw [image_count (fun S => y ∈ S) (fun S => y ∈ S) (fun _ => by simp [hy])]
    exact split (fun S => y ∈ S)

private theorem lift_proj (h : unionClosed F) (hf : frankl (project F X))
    (hl : ∀ y ∈ ground F \ X, (discarded F X).card ≤ 2 * freq (discarded F X) y) :
    frankl F := by
  obtain ⟨y,hy,hf⟩ := hf
  rw [proj_ground] at hy
  have hc := count_split (X := X) h
  have hh := hc.2 y (Finset.mem_sdiff.mp hy).2
  exact ⟨y,(Finset.mem_sdiff.mp hy).1,by have := hl y hy; omega⟩

private theorem no_zero (h : unionClosed F) (hx : x ∈ ground F)
    (hf : frankl (project F {x})) (hn : ¬ frankl F) :
    ∃ y ∈ (ground F).erase x, 0 < freq (twins F x) y ∧
      2 * freq (twins F x) y < (twins F x).card := by
  obtain ⟨y,hy,hfy⟩ := hf
  rw [proj_ground] at hy
  have hyg := (Finset.mem_sdiff.mp hy).1
  have hyx := (Finset.mem_sdiff.mp hy).2
  have hc := count_split (X := {x}) h
  have hs := hc.2 y hyx
  rw [discard_one] at hc hs
  have hny : ¬ F.card ≤ 2 * freq F y := fun hh => hn ⟨y,hyg,hh⟩
  refine ⟨y,by simpa [Finset.mem_erase, and_comm] using hy,?_,by omega⟩
  by_contra hz
  have hz' : (twins F x).filter (fun S => y ∈ S) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hz)
  have hxof (S : Finset α) (hS : S ∈ F) (hyS : y ∈ S) : x ∈ S := by
    by_contra hxS
    have ht : (twins F x).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨T,hT⟩ := ht
    obtain ⟨hTF,hTx,hTi⟩ := Finset.mem_filter.mp hT
    have hu : S ∪ insert x T = insert x (S ∪ T) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hv : S ∪ T ∈ (twins F x).filter (fun A => y ∈ A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨h S hS T hTF,by simp [hxS,hTx],hu ▸ h S hS (insert x T) hTi⟩,
        Finset.mem_union_left _ hyS⟩
    simpa [hz'] using hv
  let D := (twins F x).image (insert x)
  have hd : D.card = (twins F x).card := by
    apply Finset.card_image_of_injOn
    intro S hS T hT he
    have hnS := (Finset.mem_filter.mp hS).2.1
    have hnT := (Finset.mem_filter.mp hT).2.1
    have he' := congrArg (fun A : Finset α => A.erase x) he
    simpa [Finset.erase_insert,hnS,hnT] using he'
  have hdis : Disjoint (F.filter (fun S => y ∈ S)) D := by
    apply Finset.disjoint_left.mpr
    intro S hS hD
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hD
    have hh : y ∈ insert x T := (Finset.mem_filter.mp hS).2
    have ht : y ∈ T := (Finset.mem_insert.mp hh).resolve_left (by simpa using hyx)
    have : T ∈ (twins F x).filter (fun S => y ∈ S) := Finset.mem_filter.mpr ⟨hT,ht⟩
    simpa [hz'] using this
  have hle : (F.filter (fun S => y ∈ S) ∪ D).card ≤ freq F x := by
    apply Finset.card_le_card
    intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · obtain ⟨hm,hyS⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hm,hxof S hm hyS⟩
    · obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).2.2,Finset.mem_insert_self _ _⟩
  rw [Finset.card_union_of_disjoint hdis,hd] at hle
  change freq F y + _ ≤ _ at hle
  exact hn ⟨x,hx,by omega⟩

private theorem lift_small (h : unionClosed F) (hx : x ∈ ground F)
    (hf : frankl (project F {x})) (hs : (twins F x).card ≤ 2) : frankl F := by
  by_contra hn
  obtain ⟨_,_,hp,hl⟩ := no_zero h hx hf hn
  omega

private theorem singleton_ground (hc : (ground F).card = 1) : frankl F := by
  obtain ⟨x,he⟩ := Finset.card_eq_one.mp hc
  have hx : x ∈ ground F := by simp [he]
  obtain ⟨S,hS,hxS⟩ := mem_ground.mp hx
  have sub (T : Finset α) (hT : T ∈ F) : T ⊆ {x} := by
    intro y hy
    rw [← he]
    exact mem_ground.mpr ⟨T,hT,hy⟩
  have hf : 0 < freq F x := Finset.card_pos.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,hxS⟩⟩
  have hb : F.card ≤ 2 := by
    have hle : F ⊆ ({∅,{x}} : Finset (Finset α)) := by
      intro T hT
      by_cases h : x ∈ T
      · have : T = {x} := Finset.Subset.antisymm (sub T hT) (Finset.singleton_subset_iff.mpr h)
        simp [this]
      · have : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
          h ((Finset.mem_singleton.mp (sub T hT hy)) ▸ hy)
        simp [this]
    simpa using Finset.card_le_card hle
  exact ⟨x,hx,by omega⟩

private theorem forward
    (hc : ∀ F : Finset (Finset α), unionClosed F → (ground F).Nonempty → frankl F)
    (h : unionClosed F) (hg : 2 ≤ (ground F).card) : localStep F := by
  have hn : (ground F).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y,hy,hfy⟩ := hc F h hn
  let X := (ground F).erase y
  have hyX : y ∉ X := Finset.notMem_erase _ _
  have he : ground F \ X = {y} := by
    ext z
    simp only [X,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton]
    grind
  have hp : ground (project F X) = {y} := (proj_ground (X := X)).trans he
  have hz : {y} ∈ project F X := by
    have : y ∈ ground (project F X) := by simp [hp]
    obtain ⟨T,hT,hyT⟩ := mem_ground.mp this
    have hsub : T ⊆ {y} := fun z hz => hp ▸ mem_ground.mpr ⟨T,hT,hz⟩
    exact (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hyT)) ▸ hT
  refine ⟨X,Finset.card_pos.mp (by dsimp [X]; rw [Finset.card_erase_of_mem hy]; omega),
    Finset.erase_ssubset hy,?_⟩
  intro z hz'
  have hzy : z = y := by simpa [he] using hz'
  subst z
  have hfreq : freq (project F X) y = 1 := by
    have hh : (project F X).filter (fun T => y ∈ T) = {{y}} := by
      ext T
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hT,hyT⟩
        exact Finset.Subset.antisymm (fun z hz' => hp ▸ mem_ground.mpr ⟨T,hT,hz'⟩)
          (Finset.singleton_subset_iff.mpr hyT)
      · rintro rfl
        exact ⟨hz,by simp⟩
    simp [freq,hh]
  by_cases h0 : ∅ ∈ project F X
  · have hcard : 2 ≤ (project F X).card := by
      have hsub : ({∅,{y}} : Finset (Finset α)) ⊆ project F X := Finset.insert_subset_iff.mpr ⟨h0,Finset.singleton_subset_iff.mpr hz⟩
      simpa using Finset.card_le_card hsub
    have hc := count_split (X := X) h
    have hh := hc.2 y hyX
    omega
  · have hall : ∀ S ∈ F, y ∈ S := by
      intro S hS
      by_contra hnS
      apply h0
      refine Finset.mem_image.mpr ⟨S,hS,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro z hz'
      obtain ⟨hzS,hnz⟩ := Finset.mem_sdiff.mp hz'
      have hzgy : z ∈ ground F \ X := Finset.mem_sdiff.mpr ⟨mem_ground.mpr ⟨S,hS,hzS⟩,hnz⟩
      rw [he] at hzgy
      exact hnS ((Finset.mem_singleton.mp hzgy) ▸ hzS)
    have hh : (discarded F X).filter (fun S => y ∈ S) = discarded F X :=
      Finset.filter_eq_self.mpr fun S hS => hall S (Finset.mem_filter.mp hS).1
    simp only [freq,hh]
    omega

private theorem core (h : unionClosed F) (hg : (ground F).Nonempty) (hn : ¬ frankl F) :
    ∃ Z : Finset α, Z ⊂ ground F ∧
      let G := project F Z
      unionClosed G ∧ 2 ≤ (ground G).card ∧ minimal G ∧ ¬ frankl G ∧
        ¬ localStep G ∧ threePairs G ∧
        ∀ x ∈ ground G, ∃ y ∈ (ground G).erase x,
          0 < freq (twins G x) y ∧ 2 * freq (twins G x) y < (twins G x).card := by
  classical
  let P := (ground F).powerset.filter fun Z => Z ⊂ ground F ∧ ¬ frankl (project F Z)
  have hp : P.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨by simp,Finset.empty_ssubset.mpr hg,?_⟩⟩
    simpa [project] using hn
  obtain ⟨Z,hZ,hm⟩ := P.exists_maximal hp
  obtain ⟨hZg,hnZ⟩ := (Finset.mem_filter.mp hZ).2
  let G := project F Z
  have hG : unionClosed G := proj_closed h
  have hgG : (ground G).Nonempty := by
    rw [show ground G = ground F \ Z from proj_ground]
    exact Finset.sdiff_nonempty.mpr (not_le_of_gt hZg)
  have htwo : 2 ≤ (ground G).card := by
    have hpos : 0 < (ground G).card := Finset.card_pos.mpr hgG
    by_contra hh
    exact hnZ (singleton_ground (F := G) (by omega))
  have hnext (X : Finset α) (hx : X.Nonempty) (hs : X ⊂ ground G) :
      frankl (project G X) := by
    by_contra hnX
    have hsg : X ⊂ ground F \ Z := by simpa [G,proj_ground] using hs
    have hsub : Z ∪ X ⊆ ground F := fun z hz => (Finset.mem_union.mp hz).elim
      (fun hz => hZg.le hz) (fun hz => (Finset.mem_sdiff.mp (hsg.le hz)).1)
    have hlt : Z ∪ X ⊂ ground F := by
      refine lt_of_le_of_ne hsub ?_
      intro he
      apply (not_le_of_gt hsg)
      intro z hz
      exact (Finset.mem_union.mp (he.symm ▸ (Finset.mem_sdiff.mp hz).1 : z ∈ Z ∪ X)).resolve_left (Finset.mem_sdiff.mp hz).2
    have hmem : Z ∪ X ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hsub,hlt,by simpa [G,proj_twice] using hnX⟩
    obtain ⟨x,hx⟩ := hx
    exact (Finset.mem_sdiff.mp (hsg.le hx)).2 (hm hmem Finset.subset_union_left (Finset.mem_union_right _ hx))
  have hlocal : ¬ localStep G := by
    rintro ⟨X,hX,hs,hl⟩
    exact hnZ (lift_proj hG (hnext X hX hs) hl)
  have hbad (x : α) (hx : x ∈ ground G) :
      ∃ y ∈ (ground G).erase x, 0 < freq (twins G x) y ∧
        2 * freq (twins G x) y < (twins G x).card := by
    apply no_zero hG hx (hnext {x} (by simp) ?_) hnZ
    refine lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hx) ?_
    intro he
    rw [← he,Finset.card_singleton] at htwo
    omega
  have hthree : threePairs G := by
    intro x hx
    obtain ⟨_,_,hp,hl⟩ := hbad x hx
    omega
  have hmin : minimal G := fun x hx => Finset.card_pos.mp (by have := hthree x hx; omega)
  exact ⟨Z,hZg,hG,htwo,hmin,hnZ,hlocal,hthree,hbad⟩

end OMA.S_mo_354011_c2

open OMA.S_mo_354011_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_354011_c2.main := by
  intro α _
  dsimp only
  refine ⟨⟨fun hc _ h hg _ => forward hc h hg,?_⟩,
    ⟨fun hc _ h hg _ _ => forward hc h hg,?_⟩,?_,fun _ => core⟩
  · intro hl F hc hg
    by_contra hn
    obtain ⟨Z,_,hG,hTwo,hMin,_,hLocal,_,_⟩ := core hc hg hn
    exact hLocal (hl (project F Z) hG hTwo hMin)
  · intro hl F hc hg
    by_contra hn
    obtain ⟨Z,_,hG,hTwo,hMin,_,hLocal,hThree,_⟩ := core hc hg hn
    exact hLocal (hl (project F Z) hG hTwo hMin hThree)
  · intro F hc Z n hzero hn hstep
    have aux (m : ℕ) (hm : m ≤ n) : frankl (project F (Z (n - m))) := by
      induction m with
      | zero => simpa using singleton_ground hn
      | succ m ih =>
        have hi : n - (m + 1) < n := by omega
        obtain ⟨x,hx,he,hs⟩ := hstep _ hi
        apply lift_small (proj_closed hc) hx _ hs
        rw [proj_twice,show Z (n - (m + 1)) ∪ {x} = Z (n - m) by
          rw [show n - m = n - (m + 1) + 1 by omega,he,Finset.union_singleton]]
        exact ih (by omega)
    simpa [hzero,project] using aux n le_rfl
