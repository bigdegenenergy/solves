import OMAStatements.S_mo_298885_c3

/-!
The strict DG functor framework follows mo-298885-c2. The counterexample uses
the identity in the one-object scalar category and a square-zero element of
degree minus one in the target. It works over every nontrivial commutative ring.
-/
namespace OMA.P_mo_298885_c3

open OMA.S_mo_298885_c3

noncomputable section

universe u v w z
variable {K : Type u} [CommRing K]

private theorem subD {D : DG.{v,w,u} K} {X Y : D.O} {n : ℤ} {a b : D.H X Y}
    (ha : D.deg n a) (hb : D.deg n b) : D.deg n (a - b) := by
  simpa [sub_eq_add_neg] using D.addD ha (D.smulD (-1 : K) hb)

private theorem map_zeroD {D E : DG.{v,w,u} K} (F : FunDG D E)
    (X Y : D.O) (n : ℤ) :
    F.map (X := X) (Y := Y) (n := n) 0 D.zeroD = 0 := by
  simpa using F.smul (0 : K) (0 : D.H X Y) (D.zeroD (n := n))

private theorem map_eq_of_eq {D E : DG.{v,w,u} K} (F : FunDG D E)
    {X Y : D.O} {n : ℤ} {a b : D.H X Y} (ha : D.deg n a) (hb : D.deg n b)
    (h : a = b) : F.map a ha = F.map b hb := by
  subst b
  rfl

private theorem map_subD {D E : DG.{v,w,u} K} (F : FunDG D E)
    {X Y : D.O} {n : ℤ} {a b : D.H X Y} (ha : D.deg n a) (hb : D.deg n b) :
    F.map (a - b) (subD ha hb) = F.map a ha - F.map b hb := by
  have hneg : D.deg n (-b) := by simpa using D.smulD (-1 : K) hb
  have hn : F.map (-b) hneg = -F.map b hb := by
    simpa using F.smul (-1 : K) b hb
  calc
    _ = F.map (a + -b) (D.addD ha hneg) := map_eq_of_eq F _ _ (sub_eq_add_neg a b)
    _ = _ := by rw [F.add a (-b) ha hneg, hn, sub_eq_add_neg]

private theorem map_closed {D E : DG.{v,w,u} K} (F : FunDG D E)
    {X Y : D.O} {n : ℤ} {a : D.H X Y} (ha : D.deg n a) (h : D.d a = 0) :
    E.d (F.map a ha) = 0 := by
  calc
    _ = F.map (D.d a) (D.diffD ha) := (F.diff a ha).symm
    _ = F.map 0 D.zeroD := map_eq_of_eq F _ _ h
    _ = 0 := map_zeroD F X Y (n+1)

private theorem exact_map {D E : DG.{v,w,u} K} (F : FunDG D E)
    {X Y : D.O} {n : ℤ} {a : D.H X Y} (ha : D.deg n a)
    (h : ExactD D n a) : ExactD E n (F.map a ha) := by
  rcases h with ⟨s, hs, he⟩
  refine ⟨F.map s hs, F.grade s hs, ?_⟩
  have hd : D.deg n (D.d s) := by simpa using D.diffD hs
  have hF : F.map (D.d s) hd = E.d (F.map s hs) := by
    simpa only [sub_add_cancel] using F.diff s hs
  rw [← hF]
  congr 1

private theorem exact_add {D : DG.{v,w,u} K} {X Y : D.O} {a b : D.H X Y}
    (ha : ExactD D 0 a) (hb : ExactD D 0 b) : ExactD D 0 (a+b) := by
  rcases ha with ⟨s, hs, rfl⟩
  rcases hb with ⟨t, ht, rfl⟩
  exact ⟨s+t, D.addD hs ht, map_add _ _ _⟩

private theorem closed_comp {D : DG.{v,w,u} K} {X Y Z : D.O}
    {b : D.H Y Z} {a : D.H X Y} (hb : D.deg 0 b)
    (hc : D.d b = 0) (ha : D.d a = 0) : D.d (D.c b a) = 0 := by
  simp [D.leib a hb, hc, ha, sign]

private theorem exact_comp_left {D : DG.{v,w,u} K} {X Y Z : D.O}
    {b : D.H Y Z} {a : D.H X Y} (hb : D.deg 0 b)
    (hc : D.d b = 0) (ha : ExactD D 0 a) : ExactD D 0 (D.c b a) := by
  rcases ha with ⟨s, hs, rfl⟩
  refine ⟨D.c b s, ?_, by simp [D.leib s hb, hc, sign]⟩
  simpa using D.compD hb hs

private theorem exact_comp_right {D : DG.{v,w,u} K} {X Y Z : D.O}
    {b : D.H Y Z} {a : D.H X Y}
    (hb : ExactD D 0 b) (ha : D.deg 0 a) (hca : D.d a = 0) : ExactD D 0 (D.c b a) := by
  rcases hb with ⟨s, hs, rfl⟩
  exact ⟨D.c s a, by simpa using D.compD hs ha, by simp [D.leib a hs, hca]⟩

private theorem deg_comp_zero {D : DG.{v,w,u} K} {X Y Z : D.O}
    {b : D.H Y Z} {a : D.H X Y} (hb : D.deg 0 b) (ha : D.deg 0 a) :
    D.deg 0 (D.c b a) := by simpa using D.compD hb ha

private theorem map_comp_sub_unit {D E : DG.{v,w,u} K} (F : FunDG D E)
    {X Y : D.O} {a : D.H X Y} {b : D.H Y X}
    (ha : D.deg 0 a) (hb : D.deg 0 b) :
    F.map (D.c b a - D.e X) (subD (deg_comp_zero hb ha) (D.unitD X)) =
      E.c (F.map b hb) (F.map a ha) - E.e (F.obj X) := by
  rw [map_subD F (deg_comp_zero hb ha) (D.unitD X), F.unit]
  exact congrArg (· - E.e (F.obj X)) (by simpa only [zero_add] using F.comp b a hb ha)

private theorem exact_comp_change {D : DG.{v,w,u} K} {X Y Z : D.O}
    {b b' : D.H Y Z} {a a' : D.H X Y}
    (hb : D.deg 0 b) (hcb : D.d b = 0) (ha' : D.deg 0 a') (hca' : D.d a' = 0)
    (eb : ExactD D 0 (b-b')) (ea : ExactD D 0 (a-a')) :
    ExactD D 0 (D.c b a - D.c b' a') := by
  have h := exact_add (exact_comp_left hb hcb ea) (exact_comp_right eb ha' hca')
  have he : D.c b (a-a') + D.c (b-b') a' = D.c b a - D.c b' a' := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rwa [he] at h

private theorem iso_symm {D : DG.{v,w,u} K} {X Y : D.O}
    (h : IsoD D X Y) : IsoD D Y X := by
  obtain ⟨a, ha, hca, b, hb, hcb, eba, eab⟩ := h
  exact ⟨b, hb, hcb, a, ha, hca, eab, eba⟩

private theorem exact_conjugate {D : DG.{v,w,u} K} {X Y : D.O}
    {b : D.H X Y} {a : D.H Y X} {q : D.H Y Y}
    (ha : D.deg 0 a) (hca : D.d a = 0) (hb : D.deg 0 b) (hcb : D.d b = 0)
    (eq : ExactD D 0 (q - D.e Y)) (eab : ExactD D 0 (D.c a b - D.e X)) :
    ExactD D 0 (D.c a (D.c q b) - D.e X) := by
  have h := exact_add (exact_comp_left ha hca (exact_comp_right eq hb hcb)) eab
  simp only [map_sub, LinearMap.sub_apply, D.left] at h
  convert h using 1
  abel

private theorem iso_trans {D : DG.{v,w,u} K} {X Y Z : D.O}
    (h : IsoD D X Y) (j : IsoD D Y Z) : IsoD D X Z := by
  obtain ⟨a, ha, hca, b, hb, hcb, eba, eab⟩ := h
  obtain ⟨c, hc, hcc, d, hd, hcd, edc, ecd⟩ := j
  refine ⟨D.c c a, deg_comp_zero hc ha, closed_comp hc hcc hca,
    D.c b d, deg_comp_zero hb hd, closed_comp hb hcb hcd, ?_, ?_⟩
  · simpa only [D.assoc] using exact_conjugate hb hcb ha hca edc eba
  · simpa only [D.assoc] using exact_conjugate hc hcc hd hcd eab ecd

private theorem iso_map {D E : DG.{v,w,u} K} (F : FunDG D E) {X Y : D.O}
    (h : IsoD D X Y) : IsoD E (F.obj X) (F.obj Y) := by
  obtain ⟨a, ha, hca, b, hb, hcb, eba, eab⟩ := h
  refine ⟨F.map a ha, F.grade a ha, map_closed F ha hca,
    F.map b hb, F.grade b hb, map_closed F hb hcb, ?_, ?_⟩
  · have h := exact_map F (subD (deg_comp_zero hb ha) (D.unitD X)) eba
    rwa [map_comp_sub_unit F ha hb] at h
  · have h := exact_map F (subD (deg_comp_zero ha hb) (D.unitD Y)) eab
    rwa [map_comp_sub_unit F hb ha] at h

private theorem lift_inverse {D E : DG.{u+1,u,u} K} (F : FunDG D E) (hF : Quasi F)
    {X Y : D.O} {a : D.H X Y} {b : D.H Y X} (ha : D.deg 0 a) (hb : D.deg 0 b)
    (hca : D.d a = 0) (hcb : D.d b = 0)
    {a' : E.H (F.obj X) (F.obj Y)} {b' : E.H (F.obj Y) (F.obj X)}
    (ha' : E.deg 0 a') (hca' : E.d a' = 0)
    (ea : ExactD E 0 (F.map a ha - a')) (eb : ExactD E 0 (F.map b hb - b'))
    (eba : ExactD E 0 (E.c b' a' - E.e (F.obj X))) :
    ExactD D 0 (D.c b a - D.e X) := by
  have h := exact_add (exact_comp_change (F.grade b hb) (map_closed F hb hcb) ha' hca' eb ea) eba
  have he : E.c (F.map b hb) (F.map a ha) - E.c b' a' +
      (E.c b' a' - E.e (F.obj X)) = E.c (F.map b hb) (F.map a ha) - E.e (F.obj X) := by
    abel
  rw [he] at h
  apply (hF.1 X X 0).1 _ (subD (deg_comp_zero hb ha) (D.unitD X))
  · simp [map_sub, closed_comp hb hcb hca, D.de]
  · rwa [map_comp_sub_unit F ha hb]

private theorem iso_lift {D E : DG.{u+1,u,u} K} (F : FunDG D E) (hF : Quasi F)
    {X Y : D.O} (h : IsoD E (F.obj X) (F.obj Y)) : IsoD D X Y := by
  obtain ⟨a', ha', hca', b', hb', hcb', eba, eab⟩ := h
  obtain ⟨a, ha, hca, ea⟩ := (hF.1 X Y 0).2 a' ha' hca'
  obtain ⟨b, hb, hcb, eb⟩ := (hF.1 Y X 0).2 b' hb' hcb'
  exact ⟨a, ha, hca, b, hb, hcb,
    lift_inverse F hF ha hb hca hcb ha' hca' ea eb eba,
    lift_inverse F hF hb ha hcb hca hb' hcb' eb ea eab⟩

private def AllIso (D : DG.{u+1,u,u} K) : Prop :=
  ∀ X Y : D.O, IsoD D X Y

private theorem allIso_quasi {D E : DG.{u+1,u,u} K} (F : FunDG D E) (hF : Quasi F) :
    AllIso D ↔ AllIso E := by
  constructor
  · intro h X Y
    obtain ⟨x, hx⟩ := hF.2 X
    obtain ⟨y, hy⟩ := hF.2 Y
    exact iso_trans (iso_symm hx) (iso_trans (iso_map F (h x y)) hy)
  · intro h X Y
    exact iso_lift F hF (h (F.obj X) (F.obj Y))

private theorem allIso_zigzag {D E : DG.{u+1,u,u} K} (h : QuasiEquivalent D E) :
    AllIso D ↔ AllIso E := by
  induction h with
  | rel _ _ h => obtain ⟨F, hF⟩ := h; exact allIso_quasi F hF
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂


private abbrev oneObj (K : Type u) [CommRing K] (R : Type u) [Ring R] [Algebra K R]
    (degree : ℤ → R → Prop)
    (zeroD : ∀ n, degree n 0)
    (addD : ∀ n a b, degree n a → degree n b → degree n (a+b))
    (smulD : ∀ n (r : K) a, degree n a → degree n (r • a))
    (independentD : ∀ (s : Finset ℤ) (a : ℤ → R),
      (∀ n ∈ s, degree n (a n)) → (∑ n ∈ s, a n) = 0 → ∀ n ∈ s, a n = 0)
    (unitD : degree 0 1)
    (compD : ∀ n m a b, degree n a → degree m b → degree (n+m) (a*b)) :
    DG.{u,u,u} K where
  O := PUnit.{u+1}
  H _ _ := ModuleCat.of K R
  deg := fun {_ _} => degree
  e _ := 1
  d := 0
  c := LinearMap.mul K R
  zeroD := zeroD _
  addD h h' := addD _ _ _ h h'
  smulD := fun {_ _ n} r {_} h => smulD n r _ h
  independentD := independentD
  unitD _ := unitD
  diffD _ := zeroD _
  compD h h' := compD _ _ _ _ h h'
  dd _ := rfl
  de _ := rfl
  left := one_mul
  right := mul_one
  assoc := mul_assoc
  leib _ _ := by simp

private theorem supported_sum_zero {R : Type u} [AddCommMonoid R]
    (s : Finset ℤ) (a : ℤ → R) (j : ℤ) (ha : ∀ n ∈ s, n ≠ j → a n = 0)
    (hz : (∑ n ∈ s, a n) = 0) (n : ℤ) (hn : n ∈ s) : a n = 0 := by
  by_cases h : n = j
  · subst j
    rwa [Finset.sum_eq_single n (fun b hb hbn => ha b hb hbn) (fun h => (h hn).elim)] at hz
  · exact ha n hn h

private abbrev scalar (K : Type u) [CommRing K] : DG.{u,u,u} K :=
  oneObj K K (fun n a => n ≠ 0 → a = 0)
    (by simp)
    (by intro n a b ha hb h; simp [ha h, hb h])
    (by intro n r a ha h; simp [ha h])
    (fun s a ha hz n hn => supported_sum_zero s a 0 ha hz n hn)
    (by simp)
    (by
      intro n m a b ha hb h
      by_cases hn : n = 0
      · have hm : m ≠ 0 := by omega
        simp [hb hm]
      · simp [ha hn])

private abbrev Dual (K : Type u) [CommRing K] := TrivSqZeroExt K K

private abbrev dual (K : Type u) [CommRing K] : DG.{u,u,u} K :=
  oneObj K (Dual K) (fun n a => (n ≠ 0 → a.fst = 0) ∧ (n ≠ -1 → a.snd = 0))
    (by simp)
    (by intro n a b ha hb; exact ⟨fun h => by simp [ha.1 h, hb.1 h],
                                  fun h => by simp [ha.2 h, hb.2 h]⟩)
    (by intro n r a ha; exact ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2 h]⟩)
    (by
      intro s a ha hz n hn
      apply TrivSqZeroExt.ext
      · simpa using supported_sum_zero s (fun i => (a i).fst) 0 (fun i hi => (ha i hi).1)
          (by simpa only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_zero] using
            congrArg TrivSqZeroExt.fst hz) n hn
      · simpa using supported_sum_zero s (fun i => (a i).snd) (-1) (fun i hi => (ha i hi).2)
          (by simpa only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero] using
            congrArg TrivSqZeroExt.snd hz) n hn)
    (by simp)
    (by
      intro n m a b ha hb
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
      constructor
      · intro h
        by_cases hn : n = 0
        · have hm : m ≠ 0 := by omega
          simp [hb.1 hm]
        · simp [ha.1 hn]
      · intro h
        have h₁ : a.fst • b.snd = 0 := by
          by_cases hn : n = 0
          · have hm : m ≠ -1 := by omega
            simp [hb.2 hm]
          · simp [ha.1 hn]
        have h₂ : MulOpposite.op b.fst • a.snd = 0 := by
          by_cases hm : m = 0
          · have hn : n ≠ -1 := by omega
            simp [ha.2 hn]
          · simp [hb.1 hm]
        rw [h₁, h₂, zero_add])

private def identityArrow (K : Type u) [CommRing K] : Arrow (scalar K) where
  X := PUnit.unit
  Y := PUnit.unit
  f := (1 : K)
  hf := (scalar K).unitD _
  closed := rfl

private def scalarInclusion (K : Type u) [CommRing K] : FunDG (scalar K) (dual K) where
  obj := id
  map a _ := algebraMap K (Dual K) a
  grade a h := by
    change (_ → (algebraMap K (Dual K) a).fst = 0) ∧
      (_ → (algebraMap K (Dual K) a).snd = 0)
    rw [TrivSqZeroExt.algebraMap_eq_inl]
    exact ⟨fun hn => h hn, fun _ => rfl⟩
  add a b _ _ := map_add _ a b
  smul r a _ := by
    change algebraMap K (Dual K) (r • (a : K)) = r • algebraMap K (Dual K) a
    simp [Algebra.smul_def]
  unit _ := map_one _
  diff _ _ := map_zero _
  comp a b _ _ := map_mul _ a b

private def testModel (K : Type u) [CommRing K] (r : K) : Model (identityArrow K) where
  A := dual K
  F := scalarInclusion K
  g := (1 : Dual K)
  r := TrivSqZeroExt.inr r
  s := TrivSqZeroExt.inr r
  t := 0
  hg := (dual K).unitD _
  hr := ⟨by simp, by simp⟩
  hs := ⟨by simp, by simp⟩
  ht := (dual K).zeroD
  dg := rfl
  dr := by change 0 = 1 * algebraMap K (Dual K) 1 - 1; simp
  ds := by change 0 = algebraMap K (Dual K) 1 * 1 - 1; simp
  dt := by
    change 0 = algebraMap K (Dual K) 1 * TrivSqZeroExt.inr r -
      TrivSqZeroExt.inr r * algebraMap K (Dual K) 1
    simp

private def evaluate {C : DG.{u,u,u} K} {f : Arrow C} (M : Model f) :
    FunDG (LH f) M.A where
  obj := M.F.obj
  map a _ := a M
  grade _ h := h.2 M
  add _ _ _ _ := rfl
  smul _ _ _ := rfl
  unit _ := rfl
  diff _ _ := rfl
  comp _ _ _ _ := rfl

private theorem on_scalars (F : FunDG (scalar K) (dual K))
    {X Y : (scalar K).O} {m : ℤ} (a : (scalar K).H X Y) (ha : (scalar K).deg m a) :
    F.map a ha = algebraMap K (Dual K) a := by
  cases X
  cases Y
  by_cases hm : m = 0
  · subst m
    have h := F.smul a ((scalar K).e PUnit.unit) ((scalar K).unitD PUnit.unit)
    have hu := F.unit PUnit.unit
    rw [hu] at h
    change F.map ((a : K) • (1 : K)) _ = (a : K) • (1 : Dual K) at h
    simpa [Algebra.smul_def] using h
  · have h : a = 0 := ha hm
    subst a
    calc
      _ = (0 : Dual K) := map_zeroD F PUnit.unit PUnit.unit m
      _ = _ := (map_zero _).symm

private theorem allIso_scalar :
    AllIso (DGFun (scalar K) (dual K) (Inverts (identityArrow K) (dual K))) := by
  intro F G
  have units (F G : (DGFun (scalar K) (dual K)
      (Inverts (identityArrow K) (dual K))).O) :
      (DGFun (scalar K) (dual K) (Inverts (identityArrow K) (dual K))).deg 0
        (X := F) (Y := G) (fun _ => (1 : Dual K)) := by
    refine ⟨fun _ => (dual K).unitD _, ?_⟩
    intro X Y m b hb
    change (1 : Dual K) * F.down.val.map b hb =
      sign K (0*m) • (G.down.val.map b hb * 1)
    simp [sign, on_scalars F.down.val b hb, on_scalars G.down.val b hb]
  refine ⟨fun _ => (1 : Dual K), units F G, rfl, fun _ => (1 : Dual K), units G F, rfl, ?_, ?_⟩
  all_goals
    refine ⟨0, (DGFun _ _ _).zeroD, ?_⟩
    funext X
    change (0 : Dual K) = 1 * 1 - 1
    simp

private theorem not_allIso_loc [Nontrivial K] :
    ¬ AllIso (DGFun (LH (identityArrow K)) (dual K) (fun _ => True)) := by
  intro h
  let f := identityArrow K
  let D := DGFun (LH f) (dual K) (fun _ => True)
  let F : D.O := ⟨⟨evaluate (testModel K 0), trivial⟩⟩
  let G : D.O := ⟨⟨evaluate (testModel K 1), trivial⟩⟩
  obtain ⟨a, ha, _, b, _, _, ⟨s, _, hs⟩, _⟩ := h F G
  let r : (LH f).H f.X f.X := fun M => M.r
  have hr : (LH f).deg (-1) r := ⟨Word.rx, fun M => M.hr⟩
  have hn := ha.2 r hr
  change (a f.X : Dual K) * TrivSqZeroExt.inr 0 =
    sign K (0 * (-1)) • (TrivSqZeroExt.inr 1 * (a f.X : Dual K)) at hn
  have hf : (a f.X).fst = 0 := by
    simpa [sign, TrivSqZeroExt.snd_mul] using (congrArg TrivSqZeroExt.snd hn).symm
  have he := congrFun hs f.X
  change (0 : Dual K) = (b f.X : Dual K) * (a f.X : Dual K) - 1 at he
  have ho := congrArg TrivSqZeroExt.fst he
  simp [TrivSqZeroExt.fst_mul, hf] at ho

theorem counterexample (K : Type u) [CommRing K] [Nontrivial K] :
    ¬ QuasiEquivalent
      (DGFun (scalar K) (dual K) (Inverts (identityArrow K) (dual K)))
      (DGFun (LH (identityArrow K)) (dual K) (fun _ => True)) := by
  intro h
  exact not_allIso_loc ((allIso_zigzag h).mp allIso_scalar)

end

end OMA.P_mo_298885_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298885_c3.main) := by
  intro h
  let k := ULift ℤ
  exact OMA.P_mo_298885_c3.counterexample k (h _ _ _ _)
