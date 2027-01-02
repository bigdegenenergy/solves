import OMAStatements.S_mo_439170_c2

namespace OMA.S_mo_439170_c2

private abbrev D (n : ℕ) : Vertex := P n

private lemma memD (n : ℕ) (p : OddPrime) : p ∈ D n ↔ p.val ∣ n := by
  simp [D, P, Int.natCast_dvd]

private lemma finiteP {x : ℤ} (h : x ≠ 0) : (P x).Finite := by
  refine Set.Finite.of_injOn (f := fun p : OddPrime => p.val) ?_
    Subtype.val_injective.injOn (Set.finite_le_nat x.natAbs)
  intro p hp
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natCast_dvd.mp hp)

private lemma represent {A : Vertex} (h : A.Finite) : ∃ n : ℕ, 0 < n ∧ D n = A := by
  classical
  refine ⟨∏ p ∈ h.toFinset, p.val, Finset.prod_pos (fun p _ => p.property.1.pos), ?_⟩
  ext p
  rw [memD, p.property.1.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    have eq : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property.1 q.property.1).mp hd)
    exact eq.symm ▸ h.mem_toFinset.mp hq
  · intro hp
    exact ⟨p, h.mem_toFinset.mpr hp, dvd_refl _⟩

private lemma Pmul (x y : ℤ) : P (x*y) = P x ∪ P y := by
  ext p
  exact (Nat.prime_iff_prime_int.mp p.property.1).dvd_mul

private lemma Pneg (x : ℤ) : P (-x) = P x := by
  ext p
  exact dvd_neg

private lemma D_one : D 1 = ∅ := by
  ext p
  rw [memD]
  exact iff_of_false p.property.1.not_dvd_one id

private lemma bigPrime (n : ℕ) : ∃ r : OddPrime, n < r.val := by
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (n+3)
  exact ⟨⟨p,h,by omega⟩,show n < p by omega⟩

private lemma infPrimes : (Set.univ : Vertex).Infinite := by
  intro hf
  obtain ⟨n, hn⟩ := (hf.image (fun p : OddPrime => p.val)).bddAbove
  obtain ⟨p,hp⟩ := bigPrime n
  exact hp.not_ge (hn (Set.mem_image_of_mem _ (Set.mem_univ p)))

private lemma finiteFaces {A B C : Vertex} (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (h : Realizes A B C) : A.Finite ∧ B.Finite ∧ C.Finite := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := h
  refine ⟨finiteP (fun hx => bc (by rw [hx,zero_add])),
    finiteP (fun hy => ac (by rw [hy,add_zero])), finiteP ?_⟩
  intro h
  exact ab (by rw [eq_neg_of_add_eq_zero_left h,Pneg])

private def OnTriangles (e : Equiv.Perm Vertex) : Prop :=
  ∀ A B C : Vertex, A ≠ B → A ≠ C → B ≠ C →
    (Realizes A B C ↔ Realizes (e A) (e B) (e C))

private lemma flip12 {A B C : Vertex} (h : Realizes A B C) : Realizes B A C := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := h
  exact ⟨y,x,rfl,rfl,by rw [add_comm]⟩

private lemma flip23 {A B C : Vertex} (h : Realizes A B C) : Realizes A C B := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := h
  exact ⟨-x,x+y,Pneg x,rfl,by rw [neg_add_cancel_left]⟩

private lemma triangle {A B C : Vertex} (h : Realizes A B C) : Simplex {A,B,C} := by
  refine ⟨((Set.finite_singleton C).insert B).insert A,?_⟩
  intro X hx Y hy Z hz xy xz yz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
  have h1 := flip12 h
  have h2 := flip23 h
  have h3 := flip12 h2
  have h4 := flip23 h1
  have h5 := flip12 h4
  grind

private lemma inverseAut {e : Equiv.Perm Vertex} (h : OnTriangles e) : OnTriangles e.symm := by
  intro A B C ab ac bc
  simpa using (h (e.symm A) (e.symm B) (e.symm C)
    (e.symm.injective.ne ab) (e.symm.injective.ne ac) (e.symm.injective.ne bc)).symm

private lemma mapTriangle {e : Equiv.Perm Vertex} (he : IsAut e)
    {A B C : Vertex} (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (h : Realizes A B C) :
    Realizes (e A) (e B) (e C) := by
  have t := (he _).mp (triangle h)
  exact t.2 _ ⟨A,by simp,rfl⟩ _ ⟨B,by simp,rfl⟩ _ ⟨C,by simp,rfl⟩
    (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne bc)

private lemma mapSimplex {e : Equiv.Perm Vertex} (he : OnTriangles e)
    {S : Set Vertex} (h : Simplex S) : Simplex (e '' S) := by
  refine ⟨h.1.image _,?_⟩
  rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ _ ⟨C,hc,rfl⟩ ab ac bc
  have x := ne_of_apply_ne e ab
  have y := ne_of_apply_ne e ac
  have z := ne_of_apply_ne e bc
  exact (he A B C x y z).mp (h.2 A ha B hb C hc x y z)

private lemma aut_iff (e : Equiv.Perm Vertex) : IsAut e ↔ OnTriangles e := by
  constructor
  · intro he A B C ab ac bc
    have hi : IsAut e.symm := by
      intro S
      simpa using (he (e.symm '' S)).symm
    refine ⟨mapTriangle he ab ac bc,fun h => ?_⟩
    simpa using mapTriangle hi (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne bc) h
  · intro he S
    refine ⟨mapSimplex he,fun h => ?_⟩
    simpa using mapSimplex (inverseAut he) h

/-- 将 m 换成同支持的幂 t，使 t-1 有一个可任意大的素因子。 -/
private lemma auxiliary {m : ℕ} (hm : 0 < m) (hne : D m ≠ ∅) (b : ℕ) :
    ∃ t : ℕ, 1 < t ∧ D t = D m ∧ ∃ r : OddPrime, b < r.val ∧ r ∈ D (t-1) ∧ r ∉ D m := by
  obtain ⟨r,hr⟩ := bigPrime (m+b)
  have hd : ¬ r.val ∣ m := fun d => by have := Nat.le_of_dvd hm d; omega
  have hc := (r.property.1.coprime_iff_not_dvd.mpr hd).symm
  have hk := Nat.totient_pos.mpr r.property.1.pos
  let t := m ^ r.val.totient
  have ht : D t = D m := by
    ext p
    rw [memD, memD]
    exact ⟨p.property.1.dvd_of_dvd_pow, fun h => dvd_pow h hk.ne'⟩
  have gt : 1 < t := by
    have hpos : 0 < t := pow_pos hm _
    by_contra! h
    exact hne (ht.symm.trans (by rw [show t = 1 by omega,D_one]))
  exact ⟨t,gt,ht,r,by omega,(memD _ _).mpr (Nat.ModEq.pow_totient hc).symm.dvd',
    fun h => hd ((memD _ _).mp h)⟩

private lemma posFace {m : ℕ} (hm : 0 < m) (hne : D m ≠ ∅) :
    ∃ C, D m ≠ C ∧ (∅ : Vertex) ≠ C ∧ Realizes (D m) ∅ C := by
  obtain ⟨t,ht,eq,r,_,hr,hn⟩ := auxiliary hm hne 0
  refine ⟨D (t-1),fun h => hn (h.symm ▸ hr),fun h => ?_,(t : ℤ),-1,eq,?_,?_⟩
  · rw [← h] at hr
    exact hr
  · simpa [Pneg] using (show P (1 : ℤ) = ∅ by simpa [D] using D_one)
  · unfold D
    rw [Nat.cast_sub ht.le, Nat.cast_one, sub_eq_add_neg]

private lemma mapsFinite {e : Equiv.Perm Vertex} (he : OnTriangles e) {A : Vertex}
    (ha : A.Finite) : (e A).Finite := by
  have aux : ∀ m : ℕ, 0 < m → D m ≠ ∅ → (e (D m)).Finite ∧ (e ∅).Finite := by
    intro m hm hne
    obtain ⟨C,hc,hc',h⟩ := posFace hm hne
    have H := finiteFaces (e.injective.ne hne) (e.injective.ne hc) (e.injective.ne hc')
      ((he _ _ _ hne hc hc').mp h)
    exact ⟨H.1,H.2.1⟩
  obtain ⟨m,hm,rfl⟩ := represent ha
  by_cases h : D m = ∅
  · rw [h]
    have h3 : D 3 ≠ ∅ := by
      have hmem : (⟨3,by decide⟩ : OddPrime) ∈ D 3 := (memD _ _).mpr (dvd_refl 3)
      exact Set.nonempty_iff_ne_empty.mp ⟨_, hmem⟩
    exact (aux 3 (by decide) h3).2
  exact (aux m hm h).1


/-- 两个不同的支持都属于同一族时，族中也包含和与差的支持。 -/
private def Closed (F : Vertex → Prop) : Prop :=
  ∀ x y : ℤ, F (P x) → F (P y) → P x ≠ P y → F (P (x+y))

private lemma addClosed {F : Vertex → Prop} (hc : Closed F) (m n : ℕ)
    (hm : F (D m)) (hn : F (D n)) (h : D m ≠ D n) : F (D (m+n)) := by
  rw [D, Nat.cast_add]
  exact hc _ _ hm hn h

private lemma subClosed {F : Vertex → Prop} (hc : Closed F) {m n : ℕ} (le : n ≤ m)
    (hm : F (D m)) (hn : F (D n)) (h : D m ≠ D n) : F (D (m-n)) := by
  rw [D, Nat.cast_sub le, sub_eq_add_neg]
  exact hc _ _ hm (by rw [Pneg]; exact hn) (by rw [Pneg]; exact h)

private lemma fullOfEmpty {F : Vertex → Prop} (hc : Closed F) (h0 : F ∅)
    {m : ℕ} (hm : 0 < m) (fm : F (D m)) (ne : D m ≠ ∅) :
    ∀ n : ℕ, 0 < n → F (D n) := by
  have f1 : F (D 1) := D_one.symm ▸ h0
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; exact f1
    have fn := ih (by omega)
    by_cases h : D n = D 1
    · obtain ⟨t,gt,eq,r,hr,hd,_⟩ := auxiliary hm ne (n+1)
      have ft : F (D t) := eq.symm ▸ fm
      have nt : D t ≠ D 1 := by rw [eq,D_one]; exact ne
      have fa := addClosed hc n t fn ft (by rw [h]; exact Ne.symm nt)
      have fb := subClosed hc gt.le ft f1 nt
      have diff : D (n+t) ≠ D (t-1) := by
        intro e
        have da := (memD (n+t) r).mp (e.symm ▸ hd)
        have db := (memD _ _).mp hd
        have dc := Nat.dvd_sub da db
        rw [show n+t-(t-1) = n+1 by omega] at dc
        exact hr.not_ge (Nat.le_of_dvd (by omega) dc)
      have H := subClosed hc (by omega : t-1 ≤ n+t) fa fb diff
      rwa [show n+t-(t-1) = n+1 by omega] at H
    exact addClosed hc n 1 fn f1 h


/-- 真闭族中只要有两个不同的有限顶点，就有公共奇素因子。
取支持在族内的最小正整数 d，逐次减去 d。 -/
private lemma commonPrime {F : Vertex → Prop} (hc : Closed F)
    {A B C : Vertex} (ha : A.Finite) (hb : B.Finite) (hC : C.Finite)
    (ab : A ≠ B) (fa : F A) (fb : F B) (fc : ¬ F C) :
    ∃ p : OddPrime, ∀ X : Vertex, X.Finite → F X → p ∈ X := by
  classical
  obtain ⟨a,pa,rfl⟩ := represent ha
  obtain ⟨b,pb,rfl⟩ := represent hb
  obtain ⟨c,pc,rfl⟩ := represent hC
  have noEmpty : ¬ F ∅ := by
    intro fe
    apply fc
    by_cases h : D a = ∅
    · exact fullOfEmpty hc fe pb fb (by rw [← h]; exact Ne.symm ab) c pc
    exact fullOfEmpty hc fe pa fa h c pc
  have ex : ∃ d : ℕ, 0 < d ∧ F (D d) := ⟨a,pa,fa⟩
  let d := Nat.find ex
  have hd : 0 < d ∧ F (D d) := Nat.find_spec ex
  obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.mpr
    (show D d ≠ ∅ from fun h => noEmpty (h ▸ hd.2))
  refine ⟨p,?_⟩
  intro X hx fx
  obtain ⟨x,px,rfl⟩ := represent hx
  rw [memD]
  clear hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : D x = D d
    · exact (memD _ _).mp (he.symm ▸ hp)
    have le : d ≤ x := Nat.find_min' ex ⟨px,fx⟩
    have lt : d < x := lt_of_le_of_ne le (fun h => he (by rw [h]))
    have dd := (memD _ _).mp hp
    exact (Nat.dvd_sub_iff_left le dd).mp
      (ih (x-d) (Nat.sub_lt px hd.1) (Nat.sub_pos_of_lt lt) (subClosed hc le fx hd.2 he))

private lemma pullPrime {e : Equiv.Perm Vertex} (he : OnTriangles e) (p : OddPrime) :
    ∃ q : OddPrime, ∀ X : Vertex, X.Finite → p ∈ e X → q ∈ X := by
  classical
  let F : Vertex → Prop := fun X => p ∈ e X
  have cl : Closed F := by
    intro x y fx fy h
    by_cases hx : P x = P (x+y)
    · rwa [← hx]
    by_cases hy : P y = P (x+y)
    · rwa [← hy]
    obtain ⟨a,b,ha,hb,hc⟩ := (he _ _ _ h hx hy).mp ⟨x,y,rfl,rfl,rfl⟩
    change p ∈ e (P x) at fx
    change p ∈ e (P y) at fy
    change p ∈ e (P (x+y))
    rw [← ha] at fx
    rw [← hb] at fy
    rw [← hc]
    exact dvd_add fx fy
  obtain ⟨r,hr⟩ := bigPrime p.val
  have rp : r ≠ p := fun h => hr.ne (congrArg Subtype.val h.symm)
  have hne : ({p} : Vertex) ≠ {p,r} := by
    intro h
    have t : r ∈ ({p} : Vertex) := h.symm ▸ (show r ∈ ({p,r} : Vertex) by simp)
    exact rp t
  have hi := inverseAut he
  exact commonPrime (F := F) cl (mapsFinite hi (Set.finite_singleton p))
    (mapsFinite hi ((Set.finite_singleton r).insert p)) (mapsFinite hi Set.finite_empty)
    (e.symm.injective.ne hne) (by simp [F]) (by simp [F]) (by simp [F])

/-- 对逆映射再用同一结论，得到逐素数的双射。 -/
private lemma recover {e : Equiv.Perm Vertex} (he : OnTriangles e) :
    ∃ σ : Equiv.Perm OddPrime, ∀ A : Vertex, A.Finite → e A = σ '' A := by
  choose g hg using pullPrime he
  choose f hf using pullPrime (inverseAut he)
  have map : ∀ p : OddPrime, ∀ X : Vertex, X.Finite → p ∈ X → f p ∈ e X := by
    intro p X hx hp
    exact hf p (e X) (mapsFinite he hx) (by simpa)
  have gf : Function.LeftInverse g f := by
    intro p
    exact hg (f p) {p} (Set.finite_singleton p)
      (map p {p} (Set.finite_singleton p) (by simp))
  have fg : Function.RightInverse g f := by
    intro p
    have h := mapsFinite (inverseAut he) (Set.finite_singleton p)
    have eq := map (g p) _ h (hg p _ h (by simp))
    simpa using eq
  refine ⟨⟨f,g,gf,fg⟩,?_⟩
  intro X hx
  ext p
  exact ⟨fun h => ⟨g p,hg p X hx h,fg p⟩,by
    rintro ⟨q,hq,rfl⟩
    exact map q X hx hq⟩


private def Acts (e : Equiv.Perm Vertex) (σ : Equiv.Perm OddPrime) : Prop :=
  ∀ X : Vertex, X.Finite → e X = σ '' X

private lemma inverseActs {e : Equiv.Perm Vertex} {σ : Equiv.Perm OddPrime}
    (h : Acts e σ) : Acts e.symm σ.symm := by
  intro X hx
  apply e.injective
  rw [e.apply_symm_apply, h _ (hx.image _), σ.image_symm_image]

private lemma necessary {e : Equiv.Perm Vertex} {σ : Equiv.Perm OddPrime}
    (he : OnTriangles e) (h : Acts e σ) : PreservesSums σ := by
  intro x y _ ab ac bc
  have hr : Realizes (P x) (P y) (P (x+y)) := ⟨x,y,rfl,rfl,rfl⟩
  obtain ⟨fa,fb,fc⟩ := finiteFaces ab ac bc hr
  have t := (he _ _ _ ab ac bc).mp hr
  rw [h _ fa,h _ fb,h _ fc] at t
  exact t

private lemma extendSums {σ : Equiv.Perm OddPrime} (h : PreservesSums σ)
    (x y : ℤ) (ab : P x ≠ P y) (ac : P x ≠ P (x+y)) (bc : P y ≠ P (x+y)) :
    Realizes (σ '' P x) (σ '' P y) (σ '' P (x+y)) := by
  have hy : y ≠ 0 := fun hy => ac (by rw [hy,add_zero])
  let d := GCDMonoid.gcd x y
  have hd : d ≠ 0 := gcd_ne_zero_of_right hy
  let a := x / d
  let b := y / d
  have ex : d*a = x := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_left _ _)
  have ey : d*b = y := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_right _ _)
  have ez : d*(a+b) = x+y := by rw [mul_add,ex,ey]
  have ax : P x = P d ∪ P a := (congrArg P ex.symm).trans (Pmul _ _)
  have ay : P y = P d ∪ P b := (congrArg P ey.symm).trans (Pmul _ _)
  have az : P (x+y) = P d ∪ P (a+b) := (congrArg P ez.symm).trans (Pmul _ _)
  rw [ax,ay] at ab
  rw [ax,az] at ac
  rw [ay,az] at bc
  obtain ⟨u,v,eu,ev,es⟩ := h a b (isCoprime_div_gcd_div_gcd hy)
    (fun eq => ab (by rw [eq])) (fun eq => ac (by rw [eq])) (fun eq => bc (by rw [eq]))
  obtain ⟨m,_,em⟩ := represent ((finiteP hd).image σ)
  change P (m : ℤ) = _ at em
  refine ⟨m*u,m*v,?_,?_,?_⟩
  · rw [Pmul,em,eu,ax,Set.image_union]
  · rw [Pmul,em,ev,ay,Set.image_union]
  · rw [← mul_add,Pmul,em,es,az,Set.image_union]


private lemma forward {e : Equiv.Perm Vertex} {σ : Equiv.Perm OddPrime}
    (h : Acts e σ) (hs : PreservesSums σ) {A B C : Vertex}
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (hr : Realizes A B C) :
    Realizes (e A) (e B) (e C) := by
  obtain ⟨fa,fb,fc⟩ := finiteFaces ab ac bc hr
  rw [h _ fa,h _ fb,h _ fc]
  obtain ⟨x,y,rfl,rfl,rfl⟩ := hr
  exact extendSums hs x y ab ac bc

private lemma sufficient {e : Equiv.Perm Vertex} {σ : Equiv.Perm OddPrime}
    (h : Acts e σ) (hs : PreservesSums σ) (ht : PreservesSums σ.symm) : OnTriangles e := by
  intro A B C ab ac bc
  refine ⟨forward h hs ab ac bc,fun hr => ?_⟩
  simpa using forward (inverseActs h) ht (e.injective.ne ab) (e.injective.ne ac)
    (e.injective.ne bc) hr

private lemma nontrivialAut : ∃ e : Equiv.Perm Vertex, OnTriangles e ∧ e ≠ 1 := by
  classical
  let p : OddPrime := ⟨3,by decide⟩
  let X : Vertex := Set.univ
  let Y : Vertex := X \ {p}
  have yi : Y.Infinite := infPrimes.sdiff (Set.finite_singleton p)
  have xy : X ≠ Y := by
    intro eq
    have hp : p ∈ X := Set.mem_univ _
    exact (show p ∈ Y from eq ▸ hp).2 rfl
  let e := Equiv.swap X Y
  have act : Acts e 1 := by
    intro A ha
    have ax : A ≠ X := fun h => infPrimes (show X.Finite from h ▸ ha)
    have ay : A ≠ Y := fun h => yi (h ▸ ha)
    rw [show e A = A from Equiv.swap_apply_of_ne_of_ne ax ay]
    simp
  have hid : PreservesSums 1 := by
    intro x y _ _ _ _
    exact ⟨x,y,by simp⟩
  refine ⟨e,sufficient act hid hid,fun eq => xy ?_⟩
  calc X = e X := by rw [eq]; rfl
       _ = Y := Equiv.swap_apply_left _ _


/-- 只观察选中的 n 个素数时，三个数的支持分别为指定的单点。 -/
private def Marks {n : ℕ} (v : Fin n → OddPrime) (a : ℕ) (i : Fin n) : Prop :=
  ∀ l, v l ∈ D a ↔ l = i

private lemma residues {n : ℕ} {v : Fin n → OddPrime} (hv : Function.Injective v)
    (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Marks v a i ∧ Marks v b j ∧ Marks v (a+b) k := by
  let p := fun l => (v l).val
  have hp : ∀ l, 2 < p l := fun l => (v l).property.2
  have crt (r : Fin n → ℕ) : ∃ a, ∀ l, a ≡ r l [MOD p l] := by
    obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r p Finset.univ
      (fun l _ => (v l).property.1.ne_zero)
      (fun l _ m _ h => (Nat.coprime_primes (v l).property.1 (v m).property.1).mpr
        (fun eq => h (hv (Subtype.ext eq))))
    exact ⟨a,fun l => ha l (Finset.mem_univ _)⟩
  obtain ⟨a,ha⟩ := crt (fun l => if l = i then 0 else 1)
  obtain ⟨b,hb⟩ := crt (fun l => if l = j then 0 else if l = k then p l - 1 else 1)
  have no1 (l : Fin n) : ¬ p l ∣ 1 := (v l).property.1.not_dvd_one
  have ma : Marks v a i := by
    intro l
    rw [memD, (ha l).dvd_iff (dvd_refl _)]
    by_cases h : l = i <;> simp [h,no1]
  have mb : Marks v b j := by
    intro l
    have hl := hp l
    have hn : ¬ p l ∣ p l - 1 := fun h => by
      have := Nat.le_of_dvd (by omega : 0 < p l - 1) h
      omega
    rw [memD,(hb l).dvd_iff (dvd_refl _)]
    by_cases hj : l = j
    · simp [hj]
    simp only [hj, ↓reduceIte, iff_false]
    split <;> first | exact hn | exact no1 l
  have pa : 0 < a := Nat.pos_of_ne_zero fun h =>
    ij ((ma j).mp ((memD _ _).mpr (by rw [h]; exact dvd_zero _))).symm
  have pb : 0 < b := Nat.pos_of_ne_zero fun h =>
    ij ((mb i).mp ((memD _ _).mpr (by rw [h]; exact dvd_zero _)))
  refine ⟨a,b,pa,pb,ma,mb,?_⟩
  intro l
  rw [memD, ((ha l).add (hb l)).dvd_iff (dvd_refl _)]
  by_cases hi : l = i
  · subst l
    simp [ij,ik,no1]
  by_cases hj : l = j
  · subst l
    simp [hi,jk,no1]
  by_cases hk : l = k
  · have := hp l
    simp only [if_neg hi, if_neg hj, if_pos hk, show 1 + (p l - 1) = p l by omega]
    exact iff_of_true (dvd_refl _) hk
  have no2 : ¬ p l ∣ 2 := fun h => (hp l).not_ge (Nat.le_of_dvd (by decide) h)
  simp [hi,hj,hk,no2]


/-- 把所有三元组中用到的额外奇素数集中在公共集合 K 中，统一乘上它们的积。 -/
private lemma unbounded (n : ℕ) :
    ∃ f : Fin n → Vertex, Function.Injective f ∧ Simplex (Set.range f) := by
  classical
  let : Infinite OddPrime := Set.infinite_univ_iff.mp infPrimes
  let v : Fin n → OddPrime := fun i => Infinite.natEmbedding OddPrime i.val
  have hv : Function.Injective v := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding OddPrime).injective h)
  let T := {t : Fin n × Fin n × Fin n //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  choose a b spec using fun t : T =>
    residues hv t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2.1 t.property.2.2
  let U : Vertex := ⋃ t : T, D (a t) ∪ D (b t) ∪ D (a t + b t)
  have fin : U.Finite := by
    apply Set.finite_iUnion
    intro t
    have pa := (spec t).1
    have pb := (spec t).2.1
    exact ((finiteP (by exact_mod_cast pa.ne' : (a t : ℤ) ≠ 0)).union
      (finiteP (by exact_mod_cast pb.ne' : (b t : ℤ) ≠ 0))).union
      (finiteP (by exact_mod_cast (Nat.add_pos_left pa (b t)).ne' :
        ((a t + b t : ℕ) : ℤ) ≠ 0))
  let K := U \ Set.range v
  obtain ⟨m,_,hm⟩ := represent (show K.Finite from fin.sdiff)
  let f : Fin n → Vertex := fun i => K ∪ {v i}
  have inj : Function.Injective f := by
    intro i j e
    have hi : v i ∈ f i := Or.inr rfl
    rw [e] at hi
    rcases hi with h|h
    · exact (h.2 ⟨i,rfl⟩).elim
    exact hv h
  have supp {x : ℕ} {i : Fin n} (hx : Marks v x i) (hu : D x ⊆ U) :
      P ((m : ℤ) * x) = f i := by
    rw [Pmul,show P (m : ℤ) = K from hm]
    ext q
    change q ∈ K ∨ q ∈ D x ↔ q ∈ K ∨ q = v i
    by_cases hK : q ∈ K
    · exact iff_of_true (.inl hK) (.inl hK)
    rw [or_iff_right hK,or_iff_right hK]
    constructor
    · intro hq
      by_cases mem : q ∈ Set.range v
      · obtain ⟨l,rfl⟩ := mem
        exact congrArg v ((hx l).mp hq)
      · exact False.elim (hK ⟨hu hq,mem⟩)
    · rintro rfl
      exact (hx i).mpr rfl
  refine ⟨f,inj,Set.finite_range f,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ ij ik jk
  let t : T := ⟨(i,j,k),ne_of_apply_ne f ij,ne_of_apply_ne f ik,ne_of_apply_ne f jk⟩
  obtain ⟨_,_,ma,mb,mc⟩ := spec t
  have sub : D (a t) ∪ D (b t) ∪ D (a t+b t) ⊆ U :=
    Set.subset_iUnion (fun s : T => D (a s) ∪ D (b s) ∪ D (a s+b s)) t
  refine ⟨(m : ℤ)*a t,(m : ℤ)*b t,supp ma (fun _ h => sub (.inl (.inl h))),
    supp mb (fun _ h => sub (.inl (.inr h))),?_⟩
  rw [← mul_add, ← Nat.cast_add]
  exact supp mc (fun _ h => sub (.inr h))

end OMA.S_mo_439170_c2

open OMA.S_mo_439170_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_439170_c2.main := by
  obtain ⟨g,hg,ne⟩ := nontrivialAut
  refine ⟨unbounded,⟨g,(aut_iff g).mpr hg,ne⟩,?_⟩
  intro e
  rw [aut_iff]
  constructor
  · intro he
    obtain ⟨σ,h⟩ := recover he
    exact ⟨σ,necessary he h,necessary (inverseAut he) (inverseActs h),h⟩
  · rintro ⟨σ,hs,ht,h⟩
    exact sufficient h hs ht
