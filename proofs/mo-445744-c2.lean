import OMAStatements.S_mo_445744_c2

open OMA.S_mo_445744_c2

private theorem pe {n} {x y : Path n} (hl : x.l = y.l) (hr : x.r = y.r)
    (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  simp_all

private theorem pathStrict (n : ℕ) : Strict (oriental n) := by
  constructor
  case st => intro i x; cases i <;> rfl
  case ts => intro i x; cases i <;> rfl
  case src => intro i x y h; cases i <;> rfl
  case tgt =>
    intro i x y h
    cases i
    · rfl
    · have hl := congrArg Path.l h
      have hr := congrArg Path.r h
      exact pe hl hr rfl rfl
  case left =>
    intro i x h
    cases i
    · exact pe rfl rfl (Finset.union_eq_right.mpr (by simpa [Path.s, Path.point] using x.start))
        (Finset.union_eq_right.mpr (by simpa [Path.s, Path.point] using x.inc x.start))
    · rfl
  case right =>
    intro i x h
    cases i
    · exact pe rfl rfl (Finset.union_eq_left.mpr (by simpa [Path.t, Path.point] using x.stop))
        (Finset.union_eq_left.mpr (by simpa [Path.t, Path.point] using x.inc x.stop))
    · rfl
  case assoc =>
    intro i x y z h k p q
    cases i
    · exact pe rfl rfl (Finset.union_assoc ..) (Finset.union_assoc ..)
    · rfl
  case interchange => intros; rfl
  all_goals intros; rfl

private def inserts {n} (x : Path n) (j : ℕ) : Prop := j ∈ x.b ∧ j ∉ x.a

private theorem insideInsert {n} {x : Path n} {j : ℕ} (h : inserts x j) :
    x.l < j ∧ j < x.r := by
  have a := x.inside j h.1
  have b : j ≠ x.l := fun e => h.2 (e.symm ▸ x.start)
  have c : j ≠ x.r := fun e => h.2 (e.symm ▸ x.stop)
  omega

private theorem appendInsert {n} {i : Bool} {x y : Path n} (h : Path.t i x = Path.s i y)
    (j : ℕ) : inserts (OMA.S_mo_445744_c2.Path.mul i x y h) j ↔ inserts x j ∨ inserts y j := by
  cases i
  · have e : x.r = y.l := congrArg Path.l h
    change (j ∈ x.b ∪ y.b ∧ j ∉ x.a ∪ y.a) ↔ _
    simp only [Finset.mem_union, inserts]
    constructor
    · tauto
    · rintro (hx | hy)
      · have hh := insideInsert (x := x) hx
        exact ⟨Or.inl hx.1, fun hj => hj.elim hx.2
          (fun hj => by have := (y.inside j (y.inc hj)).1; omega)⟩
      · have hh := insideInsert (x := y) hy
        exact ⟨Or.inr hy.1, fun hj => hj.elim
          (fun hj => by have := (x.inside j (x.inc hj)).2; omega) hy.2⟩
  · have e : x.b = y.a := congrArg Path.a h
    change (j ∈ y.b ∧ j ∉ x.a) ↔ _
    have hx : j ∈ x.a → j ∈ x.b := fun hj => x.inc hj
    have hy : j ∈ x.b → j ∈ y.b := fun z => y.inc (e ▸ z)
    simp only [inserts, ← e]
    tauto

private structure Lift where
  x : Path 3
  w : List ℕ
  ok : ∀ j, j ∈ w ↔ inserts x j

private theorem lext {a b : Lift} (hx : a.x = b.x) (hw : a.w = b.w) : a = b := by
  cases a
  cases b
  simp_all

private abbrev emptyLift (x : Path 3) (h : x.a = x.b) : Lift :=
  ⟨x, [], by simp [inserts, h]⟩

private abbrev canon (x : Path 3) : Lift :=
  ⟨x, (x.b \ x.a).sort, by simp [inserts]⟩

private abbrev ls (i : Bool) (a : Lift) : Lift :=
  emptyLift (Path.s i a.x) (by cases i <;> rfl)

private abbrev lt (i : Bool) (a : Lift) : Lift :=
  emptyLift (Path.t i a.x) (by cases i <;> rfl)

private abbrev lm (i : Bool) (a b : Lift) (h : lt i a = ls i b) : Lift :=
  ⟨OMA.S_mo_445744_c2.Path.mul i a.x b.x (congrArg Lift.x h), a.w ++ b.w,
    fun j => by rw [List.mem_append, a.ok, b.ok, appendInsert]⟩

private abbrev lifted : Two := ⟨Lift, ls, lt, lm⟩

private theorem shortWord (a : Lift) (h : a.x.r ≤ a.x.l + 1) : a.w = [] := by
  cases hw : a.w with
  | nil => rfl
  | cons j js =>
    have hi := insideInsert ((a.ok j).mp (by rw [hw]; simp))
    omega

private theorem liftStrict : Strict lifted := by
  constructor
  case interchange =>
    intro a b c d h k p q u v
    change lm true (lm false a b h) (lm false c d k) u =
      lm false (lm true a c p) (lm true b d q) v
    refine lext (by rfl) ?_
    change (a.w ++ b.w) ++ (c.w ++ d.w) = (a.w ++ c.w) ++ (b.w ++ d.w)
    have e : a.x.r = b.x.l := congrArg (fun z : Lift => z.x.l) h
    have f := congrArg (fun z : Lift => z.x.l) p
    have g := congrArg (fun z : Lift => z.x.r) p
    change a.x.r = c.x.r at g
    have hb := b.x.bound
    by_cases hh : b.x.r ≤ b.x.l + 1
    · simp [shortWord b hh]
    · simp [shortWord c (by omega)]
  all_goals
    intros
    refine lext ?_ ?_
    · first
      | rfl
      | exact (pathStrict 3).st ..
      | exact (pathStrict 3).ts ..
      | exact (pathStrict 3).src ..
      | exact (pathStrict 3).tgt ..
      | exact (pathStrict 3).left ..
      | exact (pathStrict 3).right ..
      | exact (pathStrict 3).assoc ..
    · simp [lifted, ls, lt, lm, emptyLift, List.append_assoc]

private theorem homExt {C E : Two} {F G : Hom C E} (h : ∀ a, F.f a = G.f a) : F = G := by
  have hf : F.f = G.f := funext h
  cases F
  cases G
  cases hf
  rfl

private def project : Hom lifted (oriental 3) :=
  ⟨Lift.x, by intros; rfl, by intros; rfl, by intros; rfl⟩

private theorem oneIdentity {n : ℕ} (hn : n ≤ 2) {i} {x y : Path n}
    (h : Path.t i x = Path.s i y) : x.a = x.b ∨ y.a = y.b := by
  classical
  by_contra! hh
  have missing (z : Path n) (hz : z.a ≠ z.b) : ∃ j, inserts z j := by
    by_contra! e
    exact hz (Finset.Subset.antisymm z.inc (fun j hj => by
      by_contra k
      exact e j ⟨hj, k⟩))
  obtain ⟨j, hj⟩ := missing x hh.1
  obtain ⟨k, hk⟩ := missing y hh.2
  have hj' := insideInsert hj
  have hk' := insideInsert hk
  have hx := x.bound
  have hy := y.bound
  cases i
  · have e : x.r = y.l := congrArg Path.l h
    omega
  · have e : x.b = y.a := congrArg Path.a h
    have ne : j ≠ k := fun eq => hk.2 (eq ▸ e ▸ hj.1)
    omega

private theorem canonEmpty (x : Path 3) (h : x.a = x.b) : (canon x).w = [] := by
  simp [canon, h]

private theorem canonMul {i} {x y : Path 3} (h : Path.t i x = Path.s i y)
    (e : x.a = x.b ∨ y.a = y.b) :
    (canon (OMA.S_mo_445744_c2.Path.mul i x y h)).w = (canon x).w ++ (canon y).w := by
  let z := OMA.S_mo_445744_c2.Path.mul i x y h
  rcases e with e | e
  · rw [canonEmpty x e, List.nil_append]
    have he : z.b \ z.a = y.b \ y.a := by
      ext j
      simp only [Finset.mem_sdiff]
      change inserts z j ↔ inserts y j
      rw [appendInsert h]
      simp [inserts, e]
    exact congrArg (fun a : Finset ℕ => a.sort) he
  · rw [canonEmpty y e, List.append_nil]
    have he : z.b \ z.a = x.b \ x.a := by
      ext j
      simp only [Finset.mem_sdiff]
      change inserts z j ↔ inserts x j
      rw [appendInsert h]
      simp [inserts, e]
    exact congrArg (fun a : Finset ℕ => a.sort) he

private def liftHom {n} (hn : n ≤ 2) (F : Hom (oriental n) (oriental 3)) :
    Hom (oriental n) lifted where
  f a := canon (F.f a)
  src i a := by
    apply lext (F.src i a)
    exact canonEmpty _ (by rw [F.src i a]; cases i <;> rfl)
  tgt i a := by
    apply lext (F.tgt i a)
    exact canonEmpty _ (by rw [F.tgt i a]; cases i <;> rfl)
  comp i a b h k := by
    have eq := F.comp i a b h (congrArg Lift.x k)
    apply lext eq
    change (canon (F.f (OMA.S_mo_445744_c2.Path.mul i a b h))).w = _
    rw [eq]
    apply canonMul
    have idImage (x : Path n) (e : x.a = x.b) : (F.f x).a = (F.f x).b := by
      have hs : Path.s true x = x := pe rfl rfl rfl e
      have he := F.src true x
      change F.f (Path.s true x) = Path.s true (F.f x) at he
      rw [hs] at he
      exact (congrArg Path.b he).symm
    exact (oneIdentity hn h).imp (idImage a) (idImage b)

private def face (a b : Finset ℕ) (ha : 0 ∈ a) (hb : 3 ∈ a) (h : a ⊆ b)
    (hi : ∀ j ∈ b, j ≤ 3) : Path 3 :=
  ⟨0, 3, a, b, le_rfl, ha, hb, h, fun j hj => ⟨Nat.zero_le _, hi j hj⟩⟩

private def firstOne : Path 3 := face {0, 3} {0, 1, 3} (by decide) (by decide)
  (by decide) (by simp)

private def firstTwo : Path 3 := face {0, 3} {0, 2, 3} (by decide) (by decide)
  (by decide) (by simp)

private def thenTwo : Path 3 := face {0, 1, 3} {0, 1, 2, 3} (by decide) (by decide)
  (by decide) (by simp)

private def thenOne : Path 3 := face {0, 2, 3} {0, 1, 2, 3} (by decide) (by decide)
  (by decide) (by simp)

private theorem impossible (F : Hom (oriental 3) lifted) (hf : ∀ x, (F.f x).x = x) : False := by
  have ha : Path.t true firstOne = Path.s true thenTwo := rfl
  have hb : Path.t true firstTwo = Path.s true thenOne := rfl
  have hc : OMA.S_mo_445744_c2.Path.mul true firstOne thenTwo ha = OMA.S_mo_445744_c2.Path.mul true firstTwo thenOne hb := rfl
  have k (a b : Path 3) (h : Path.t true a = Path.s true b) :
      lt true (F.f a) = ls true (F.f b) :=
    (F.tgt true a).symm.trans ((congrArg F.f h).trans (F.src true b))
  have he := (F.comp true firstOne thenTwo ha (k _ _ ha)).symm.trans
    ((congrArg F.f hc).trans (F.comp true firstTwo thenOne hb (k _ _ hb)))
  have hw := congrArg Lift.w he
  change (F.f firstOne).w ++ (F.f thenTwo).w = (F.f firstTwo).w ++ (F.f thenOne).w at hw
  have hm (x : Path 3) (j : ℕ) : j ∈ (F.f x).w ↔ inserts x j := by
    rw [(F.f x).ok, hf]
  cases h1 : (F.f firstOne).w with
  | nil => have hh := (hm firstOne 1).mpr (by simp [inserts, firstOne, face]); simp [h1] at hh
  | cons j js =>
    cases h2 : (F.f firstTwo).w with
    | nil => have hh := (hm firstTwo 2).mpr (by simp [inserts, firstTwo, face]); simp [h2] at hh
    | cons z zs =>
      have hj := (hm firstOne j).mp (by simp [h1])
      have hz := (hm firstTwo z).mp (by simp [h2])
      simp [inserts, firstOne, firstTwo, face] at hj hz
      simp [h1, h2] at hw
      omega

theorem OMA.solution : type_of% @OMA.S_mo_445744_c2.main := by
  refine ⟨pathStrict, ?_⟩
  rintro ⟨D, p, hp, univ⟩
  let q i := liftHom (n := (D.dim i).val) (by have := (D.dim i).isLt; omega) (p i)
  have hq : Compatible D lifted q := by
    intro i j e
    apply homExt
    intro x
    exact congrArg canon (congrArg (fun F => F.f x) (hp i j e))
  obtain ⟨f, hf, _⟩ := univ lifted liftStrict q hq
  obtain ⟨g, _, hg⟩ := univ (oriental 3) (pathStrict 3) p hp
  let idH : Hom (oriental 3) (oriental 3) := ⟨id, by intros; rfl, by intros; rfl, by intros; rfl⟩
  have hId : idH = g := hg _ (fun i => homExt (fun _ => rfl))
  have hProj : f.post project = g := hg _ (fun i => homExt (fun x =>
    congrArg Lift.x (congrArg (fun F => F.f x) (hf i))))
  exact impossible f (fun x => congrArg (fun F => F.f x) (hProj.trans hId.symm))
