import OMAStatements.S_mo_143909_c2

open OMA.S_mo_143909_c2

namespace OMA.P_mo_143909_c2

open AddSubgroup CategoryTheory

abbrev LC (G : Type*) [AddGroup G] :=
  ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = n • c ∧ b = m • c

theorem lc_injective {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hf : Function.Injective f) (h : LC H) : LC G := by
  intro a b
  obtain ⟨c,n,m,ha,hb⟩ := h (f a) (f b)
  let K := (zmultiples c).comap f
  let g : K →+ zmultiples c := f.addSubgroupComap (zmultiples c)
  have hc : IsAddCyclic K := isAddCyclic_of_injective g (by
    intro x y e
    exact Subtype.ext (hf (congrArg (fun z : zmultiples c => (z : H)) e)))
  obtain ⟨d,hd⟩ := K.isAddCyclic_iff_exists_zmultiples_eq_top.mp hc
  obtain ⟨i,hi⟩ := mem_zmultiples_iff.mp (hd.ge (show a ∈ K from ⟨n,ha.symm⟩))
  obtain ⟨j,hj⟩ := mem_zmultiples_iff.mp (hd.ge (show b ∈ K from ⟨m,hb.symm⟩))
  exact ⟨d,i,j,hi.symm,hj.symm⟩

theorem lc_surjective {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hf : Function.Surjective f) (h : LC G) : LC H := by
  intro a b
  obtain ⟨a,rfl⟩ := hf a
  obtain ⟨b,rfl⟩ := hf b
  obtain ⟨c,n,m,rfl,rfl⟩ := h a b
  exact ⟨f c,n,m,map_zsmul f n c,map_zsmul f m c⟩

theorem rat_lc : LC ℚ := by
  intro a b
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  refine ⟨((a.den : ℚ) * b.den)⁻¹,a.num * b.den,b.num * a.den,?_,?_⟩
  · calc
      a = (a.num : ℚ) / a.den := a.num_div_den.symm
      _ = _ := by simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; field_simp
  · calc
      b = (b.num : ℚ) / b.den := b.num_div_den.symm
      _ = _ := by simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; field_simp

abbrev ZQ := zmultiples (1 : ℚ)
abbrev T := ℚ ⧸ ZQ

theorem extend {X Y : Type u} {D : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup D] [DivisibleBy D ℤ] (i : X →+ Y) (hi : Function.Injective i)
    (g : X →+ D) : ∃ f : Y →+ D, ∀ x, f (i x) = g x := by
  let j := AddCommGrpCat.ofHom i
  let k := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp g : X →+ ULift.{u} D)
  letI : Mono j := ConcreteCategory.mono_of_injective j hi
  let l := Injective.factorThru k j
  refine ⟨AddEquiv.ulift.toAddMonoidHom.comp l.hom, fun x => ?_⟩
  exact congrArg (fun m : AddCommGrpCat.of X ⟶ AddCommGrpCat.of (ULift.{u} D) =>
    (m.hom x).down) (Injective.comp_factorThru k j)

theorem cyclic_gen {G : Type*} [AddGroup G] (x : G) :
    ∀ y : zmultiples x, y ∈ zmultiples (⟨x,mem_zmultiples x⟩ : zmultiples x) := by
  intro ⟨y,hy⟩
  obtain ⟨n,hn⟩ := mem_zmultiples_iff.mp hy
  exact ⟨n,Subtype.ext hn⟩

theorem infinite_case {G : Type*} [AddCommGroup G] (h : LC G) (x : G)
    (hx : addOrderOf x = 0) : ∃ f : G →+ ℚ, Function.Injective f := by
  let a : zmultiples x := ⟨x,mem_zmultiples x⟩
  haveI : Infinite (zmultiples x) := Set.infinite_coe_iff.mpr (infinite_zmultiples.mpr (addOrderOf_eq_zero_iff.mp hx))
  have ha : zmultiples a = ⊤ := le_antisymm le_top (fun y _ => cyclic_gen x y)
  let g := (Int.castAddHom ℚ).comp (intEquivOfZMultiplesEqTop a ha).symm.toAddMonoidHom
  obtain ⟨f,hf⟩ := extend (zmultiples x).subtype Subtype.val_injective g
  have hfx : f x = 1 := (hf a).trans (by simp [g])
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun y hy => ?_⟩
  obtain ⟨c,n,m,hn,hm⟩ := h x y
  have hc : f c ≠ 0 := by
    intro e
    rw [hn, map_zsmul, e, smul_zero] at hfx
    exact zero_ne_one hfx
  have hz : m = 0 := by simpa [hm, map_zsmul, zsmul_eq_mul, hc] using hy
  simp [hm,hz]

theorem prime_target {p : ℕ} (hp : p.Prime) :
    addOrderOf (QuotientAddGroup.mk' ZQ ((p : ℚ)⁻¹)) = p := by
  letI : Fact p.Prime := ⟨hp⟩
  have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine addOrderOf_eq_prime ?_ ?_
  · rw [← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ h0]
    exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).mpr (mem_zmultiples 1)
  · intro hz
    obtain ⟨n,hn⟩ := mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff ((p : ℚ)⁻¹)).mp hz)
    have he : (n : ℚ) * p = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      rw [hn, inv_mul_cancel₀ h0]
    have he' : n * (p : ℤ) = 1 := by exact_mod_cast he
    have : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast this))

theorem prime_piece {G : Type*} [AddCommGroup G] (h : LC G) {p : ℕ} (hp : p.Prime) :
    ∃ f : Submodule.torsionBy ℤ G (p : ℤ) →+ T, Function.Injective f := by
  let K := Submodule.torsionBy ℤ G (p : ℤ)
  have hk (x : K) : p • x = 0 := by
    apply Subtype.ext
    change (p • (x : G)) = 0
    have hx : (p : ℤ) • (x : G) = 0 := x.property
    exact_mod_cast hx
  by_cases he : ∃ a : K, a ≠ 0
  · obtain ⟨a,ha⟩ := he
    letI : Fact p.Prime := ⟨hp⟩
    have hg (b : K) : b ∈ zmultiples a := by
      obtain ⟨c,n,m,hn,hm⟩ := lc_injective K.subtype.toAddMonoidHom Subtype.val_injective h a b
      have hc : c ≠ 0 := fun e => ha (by simp [hn,e])
      have hcard : Nat.card (zmultiples c) = p := (Nat.card_zmultiples c).trans
        (addOrderOf_eq_prime (hk c) hc)
      let a' : zmultiples c := ⟨a, n, hn.symm⟩
      obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp (zmultiples_eq_top_of_prime_card hcard
        (show a' ≠ 0 from fun e => ha (congrArg Subtype.val e)) ▸
        (show (⟨b,m,hm.symm⟩ : zmultiples c) ∈ (⊤ : AddSubgroup (zmultiples c)) from trivial))
      exact ⟨k,congrArg Subtype.val hk⟩
    let y : T := QuotientAddGroup.mk' ZQ ((p : ℚ)⁻¹)
    have ha' : Nat.card K = p := (addOrderOf_eq_card_of_forall_mem_zmultiples hg).symm.trans
      (addOrderOf_eq_prime (hk a) ha)
    have hy' : Nat.card (zmultiples y) = p := (Nat.card_zmultiples y).trans (prime_target hp)
    let e := (zmodAddEquivOfGenerator hg ha').symm.trans (zmodAddEquivOfGenerator (cyclic_gen y) hy')
    exact ⟨(zmultiples y).subtype.comp e.toAddMonoidHom, Subtype.val_injective.comp e.injective⟩
  · exact ⟨0,fun x y _ => by push_neg at he; rw [he x,he y]⟩

theorem torsion_case {G : Type*} [AddCommGroup G] (h : LC G)
    (ht : ∀ x : G, addOrderOf x ≠ 0) : ∃ f : G →+ T, Function.Injective f := by
  classical
  let P := {p : ℕ // p.Prime}
  let K (p : P) := Submodule.torsionBy ℤ G (p.val : ℤ)
  have hi : iSupIndep K := by
    rw [iSupIndep_iff_supIndep]
    intro s
    apply Submodule.supIndep_torsionBy
    intro a _ b _ hab
    exact Int.isCoprime_iff_nat_coprime.mpr (by
      simpa using (Nat.coprime_primes a.property b.property).mpr (Subtype.val_injective.ne hab))
  choose g hg using fun p : P => prime_piece h p.property
  let i := DFinsupp.lsum ℤ (fun p : P => (K p).subtype)
  let q := QuotientAddGroup.mk' ZQ
  letI : DivisibleBy T ℤ := (QuotientAddGroup.mk'_surjective ZQ).divisibleBy q (fun a n => map_zsmul q n a)
  obtain ⟨f,hf⟩ := extend i.toAddMonoidHom hi.dfinsupp_lsum_injective (DFinsupp.sumAddHom g)
  refine ⟨f,(injective_iff_map_eq_zero f).mpr fun x hx => ?_⟩
  by_contra hne
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show addOrderOf x ≠ 1 by simpa using hne)
  let a : P := ⟨p,hp⟩
  let y := (addOrderOf x / p) • x
  have hy : p • y = 0 := by
    rw [← mul_nsmul, Nat.div_mul_cancel hpd, addOrderOf_nsmul_eq_zero]
  let z : K a := ⟨y,by
    change ((p : ℤ) • y) = 0
    exact_mod_cast hy⟩
  have hh := hf (DFinsupp.single a z)
  have hz : g a z = 0 := by
    simpa [i,z,y,map_nsmul,hx] using hh.symm
  have hy0 : y = 0 := congrArg Subtype.val (hg a (hz.trans (map_zero (g a)).symm))
  have hd := addOrderOf_dvd_of_nsmul_eq_zero hy0
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (ht x)) hpd)
    hp.pos) hd)) (Nat.div_lt_self (Nat.pos_of_ne_zero (ht x)) hp.one_lt)

theorem commutes {G : Type*} [Group G] (h : LC (Additive G)) (a b : G) :
    a * b = b * a := by
  obtain ⟨c,n,m,hn,hm⟩ := h a b
  change a = c.toMul ^ n at hn
  change b = c.toMul ^ m at hm
  rw [hn,hm,zpow_mul_comm]

theorem fg_equiv (G : Type*) [Group G] :
    LC (Additive G) ↔ ∀ H : Subgroup G, H.FG → IsCyclic H := by
  classical
  constructor
  · intro h H ⟨s,hs⟩
    have aux (t : Finset G) : ∃ c : G, ∀ x ∈ t, x ∈ Subgroup.zpowers c := by
      induction t using Finset.induction_on with
      | empty => exact ⟨1,by simp⟩
      | insert a t hat ih =>
        obtain ⟨c,hc⟩ := ih
        obtain ⟨d,n,m,ha,hd⟩ := h a c
        refine ⟨d.toMul,?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨n,congrArg Additive.toMul ha.symm⟩
        · exact Subgroup.zpowers_le_of_mem (show c ∈ Subgroup.zpowers d.toMul from ⟨m,congrArg Additive.toMul hd.symm⟩) (hc x hx)
    obtain ⟨c,hc⟩ := aux s
    rw [← hs]
    exact Subgroup.isCyclic_of_le ((Subgroup.closure_le _).mpr hc)
  · intro h a b
    let s : Finset G := {a.toMul,b.toMul}
    let H := Subgroup.closure (↑s : Set G)
    obtain ⟨c,hc⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp (h H ⟨s,rfl⟩)
    have ha : a.toMul ∈ H := Subgroup.subset_closure (by simp [s])
    have hb : b.toMul ∈ H := Subgroup.subset_closure (by simp [s])
    rw [← hc] at ha hb
    obtain ⟨n,hn⟩ := ha
    obtain ⟨m,hm⟩ := hb
    exact ⟨c,n,m,hn.symm,hm.symm⟩

theorem present {H D : Type*} [AddGroup H] [AddCommGroup D] (f : H →+ D)
    (hf : Function.Injective f) (q : ℚ →+ D) (hq : Function.Surjective q) :
    ∃ A B : AddSubgroup ℚ, B ≤ A ∧ Nonempty (H ≃+ A ⧸ B.addSubgroupOf A) := by
  let A := f.range.comap q
  let k : A →+ f.range := q.addSubgroupComap f.range
  have hk : Function.Surjective k := by
    intro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨⟨x,hy⟩,rfl⟩
  have hker : k.ker = q.ker.addSubgroupOf A := by
    ext x
    change k x = 0 ↔ q x = 0
    exact Subtype.ext_iff
  exact ⟨A,q.ker,fun x hx => show q x ∈ f.range from hx.symm ▸ f.range.zero_mem,
    ⟨(AddMonoidHom.ofInjective hf).trans (hker ▸ (QuotientAddGroup.quotientKerEquivOfSurjective k hk).symm)⟩⟩

end OMA.P_mo_143909_c2

open OMA.P_mo_143909_c2

theorem OMA.solution : type_of% @OMA.S_mo_143909_c2.main := by
  classical
  constructor
  · intro G _
    exact ⟨commutes,fg_equiv G⟩
  · intro G _
    change (LC (Additive G) ↔ _) ∧ (LC (Additive G) ↔ _)
    have embed (h : LC (Additive G)) :
        (∃ f : Additive G →+ ℚ, Function.Injective f) ∨
          ∃ f : Additive G →+ T, Function.Injective f := by
      letI : CommGroup G := { ‹Group G› with mul_comm := commutes h }
      by_cases he : ∃ x : Additive G, addOrderOf x = 0
      · obtain ⟨x,hx⟩ := he
        exact Or.inl (infinite_case h x hx)
      · push_neg at he
        exact Or.inr (torsion_case h he)
    constructor
    · refine ⟨fun h => ?_,?_⟩
      · rcases embed h with ⟨f,hf⟩ | ⟨f,hf⟩
        · exact Or.inl ⟨f.toMultiplicativeRight,hf⟩
        · exact Or.inr ⟨f.toMultiplicativeRight,hf⟩
      · rintro (⟨f,hf⟩ | ⟨f,hf⟩)
        · exact lc_injective f.toAdditiveLeft hf rat_lc
        · exact lc_injective f.toAdditiveLeft hf
            (lc_surjective (QuotientAddGroup.mk' ZQ) (QuotientAddGroup.mk'_surjective ZQ) rat_lc)
    · refine ⟨fun h => ?_,?_⟩
      · have he : ∃ A B : AddSubgroup ℚ, B ≤ A ∧
            Nonempty (Additive G ≃+ A ⧸ B.addSubgroupOf A) := by
          rcases embed h with ⟨f,hf⟩ | ⟨f,hf⟩
          · exact present f hf (AddMonoidHom.id ℚ) Function.surjective_id
          · exact present f hf (QuotientAddGroup.mk' ZQ) (QuotientAddGroup.mk'_surjective ZQ)
        obtain ⟨A,B,hBA,⟨e⟩⟩ := he
        exact ⟨A,B,hBA,⟨{ e.toEquiv with map_mul' := e.map_add }⟩⟩
      · rintro ⟨A,B,_,⟨e⟩⟩
        exact lc_injective e.toMonoidHom.toAdditiveLeft e.injective <|
          lc_surjective (QuotientAddGroup.mk' (B.addSubgroupOf A)) (QuotientAddGroup.mk'_surjective _)
            (lc_injective A.subtype Subtype.val_injective rat_lc)
