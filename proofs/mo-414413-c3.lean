import OMAStatements.S_mo_414413_c3

namespace OMA.P_mo_414413_c3

open OMA.S_mo_414413_c3

/-! Part 1: General structural theory -/

theorem max_subgroup_unique {G : Type} [Group G] {H K : Subgroup G}
    (hStar : DoubleCosetComplement H K) {M : Subgroup G} (hKM : K ≤ M) (hMlt : M < ⊤) :
    M ≤ H := by
  by_contra hMH
  have hex : ∃ g ∈ M, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hMH hall
  obtain ⟨g, hgM, hgH⟩ := hex
  have hmem : ∀ x : G, x ∉ H → x ∈ M := by
    intro x hxH
    rcases hStar g hgH x with hx | ⟨u, hu, v, hv, rfl⟩
    · exact absurd hx hxH
    · exact M.mul_mem (M.mul_mem (hKM hu) hgM) (hKM hv)
  have htop : M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hxH : x ∈ H
    · have hxg : x * g ∉ H := by
        intro h
        have hEq : g = x⁻¹ * (x * g) := by group
        rw [hEq] at hgH
        exact hgH (H.mul_mem (H.inv_mem hxH) h)
      have h1 : x * g ∈ M := hmem (x * g) hxg
      have hEq : x = (x * g) * g⁻¹ := by group
      rw [hEq]
      exact M.mul_mem h1 (M.inv_mem hgM)
    · exact hmem x hxH
  exact hMlt.ne htop

theorem normal_sup_and_nonabelian {G : Type} [Group G] {H K : Subgroup G}
    (hKH : K < H) (hStar : DoubleCosetComplement H K) (hCore : H.normalCore = ⊥)
    {N : Subgroup G} (hN : N.Normal) (hNne : N ≠ ⊥) :
    N ⊔ K = ⊤ ∧ ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x := by
  have : N.Normal := hN
  have hNnotH : ¬ (N ≤ H) := by
    intro hNH
    have hle : N ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr hNH
    rw [hCore] at hle
    exact hNne (le_bot_iff.mp hle)
  have hNKnotH : ¬ (N ⊔ K ≤ H) := fun h => hNnotH (le_trans le_sup_left h)
  have hNsup : N ⊔ K = ⊤ := by
    by_contra hne
    exact hNKnotH (max_subgroup_unique hStar le_sup_right (lt_top_iff_ne_top.mpr hne))
  refine ⟨hNsup, ?_⟩
  by_contra hab
  push Not at hab
  let S : Subgroup G :=
    { carrier := {g : G | ∃ n ∈ N, ∃ k ∈ K, g = n * k}
      one_mem' := ⟨1, N.one_mem, 1, K.one_mem, by group⟩
      mul_mem' := by
        rintro _ _ ⟨n₁, hn₁, k₁, hk₁, rfl⟩ ⟨n₂, hn₂, k₂, hk₂, rfl⟩
        refine ⟨n₁ * (k₁ * n₂ * k₁⁻¹), N.mul_mem hn₁ (hN.conj_mem n₂ hn₂ k₁),
          k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨n, hn, k, hk, rfl⟩
        refine ⟨k⁻¹ * n⁻¹ * k, by simpa using hN.conj_mem n⁻¹ (N.inv_mem hn) k⁻¹,
          k⁻¹, K.inv_mem hk, ?_⟩
        group }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hNsup]
    refine sup_le ?_ ?_
    · intro n hn
      exact ⟨n, hn, 1, K.one_mem, by group⟩
    · intro k hk
      exact ⟨1, N.one_mem, k, hk, by group⟩
  have hfactor : ∀ g : G, ∃ n ∈ N, ∃ k ∈ K, g = n * k := by
    intro g
    have : g ∈ S := by rw [hS_top]; trivial
    exact this
  obtain ⟨h, hhH, hhK⟩ := SetLike.exists_of_lt hKH
  obtain ⟨n, hnN, k, hkK, rfl⟩ := hfactor h
  have hnH : n ∈ H := by
    have hEq : n = n * k * k⁻¹ := by group
    rw [hEq]
    exact H.mul_mem hhH (H.inv_mem (hKH.le hkK))
  have hn1 : n ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hhK
    exact hhK hkK
  have hNH_norm : (N ⊓ H).Normal := by
    constructor
    intro x hx g
    obtain ⟨n', hn'N, k', hk'K, rfl⟩ := hfactor g
    have hyN : k' * x * k'⁻¹ ∈ N := hN.conj_mem x hx.1 k'
    have hyH : k' * x * k'⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (hKH.le hk'K) hx.2) (H.inv_mem (hKH.le hk'K))
    have hcomm : n' * (k' * x * k'⁻¹) = (k' * x * k'⁻¹) * n' := hab n' hn'N _ hyN
    have hEq : n' * k' * x * (n' * k')⁻¹ = k' * x * k'⁻¹ := by
      calc n' * k' * x * (n' * k')⁻¹
          = n' * (k' * x * k'⁻¹) * n'⁻¹ := by group
        _ = (k' * x * k'⁻¹) * n' * n'⁻¹ := by rw [hcomm]
        _ = k' * x * k'⁻¹ := by group
    rw [hEq]
    exact ⟨hyN, hyH⟩
  have : (N ⊓ H).Normal := hNH_norm
  have hle : N ⊓ H ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr inf_le_right
  rw [hCore] at hle
  have hmem : n ∈ (⊥ : Subgroup G) := hle ⟨hnN, hnH⟩
  exact hn1 (Subgroup.mem_bot.mp hmem)

theorem not_solvable_of_core_bot {G : Type} [Group G] {H K : Subgroup G}
    (hH : H < ⊤) (hKH : K < H) (hStar : DoubleCosetComplement H K) (hCore : H.normalCore = ⊥) :
    ¬ Group.IsSolvable G := by
  intro hSolv
  have hex : ∃ n, derivedSeries G n = ⊥ := (Group.isSolvable_def G).mp hSolv
  classical
  let m := Nat.find hex
  have hm : derivedSeries G m = ⊥ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    have htop : (⊤ : Subgroup G) = ⊥ := by
      simpa [m, h0, derivedSeries] using hm
    obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt hH
    have hg1 : g = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top g)
    exact hg (hg1 ▸ H.one_mem)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hkne : derivedSeries G k ≠ ⊥ := Nat.find_min hex (by omega)
  have hcomm : ⁅derivedSeries G k, derivedSeries G k⁆ = ⊥ := by
    rw [← derivedSeries_succ]
    change derivedSeries G k.succ = ⊥
    rw [← hk]
    exact hm
  obtain ⟨-, x, hx, y, hy, hxy⟩ :=
    normal_sup_and_nonabelian hKH hStar hCore (derivedSeries_normal G k) hkne
  have hmem := Subgroup.commutator_mem_commutator hx hy
  rw [hcomm] at hmem
  have hc1 : x * y * x⁻¹ * y⁻¹ = 1 := Subgroup.mem_bot.mp hmem
  apply hxy
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = 1 * (y * x) := by rw [hc1]
    _ = y * x := one_mul _

theorem card_mul_inter_eq_sq {G : Type} [Group G] [Fintype G] {H K : Subgroup G}
    (hKH : K < H) (hStar : DoubleCosetComplement H K) {g : G} (hgH : g ∉ H) :
    (Nat.card G - Nat.card H) * Nat.card ↥(K ⊓ K.map (MulAut.conj g).toMonoidHom) =
      (Nat.card K) ^ 2 := by
  classical
  let I : Subgroup G := K ⊓ K.map (MulAut.conj g).toMonoidHom
  have hrep : ∀ x : {x : G // x ∉ H}, ∃ p : ↥K × ↥K, x.1 = p.1.1 * g * p.2.1 := by
    intro x
    rcases (hStar g hgH x.1).resolve_left x.2 with ⟨u, hu, v, hv, hEq⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), hEq⟩
  let u₀ : {x : G // x ∉ H} → ↥K := fun x => (Classical.choose (hrep x)).1
  let v₀ : {x : G // x ∉ H} → ↥K := fun x => (Classical.choose (hrep x)).2
  have huv₀ : ∀ x : {x : G // x ∉ H}, x.1 = (u₀ x).1 * g * (v₀ x).1 :=
    fun x => Classical.choose_spec (hrep x)
  have hnotH : ∀ u v : ↥K, u.1 * g * v.1 ∉ H := by
    intro u v hmem
    have hEq : g = u.1⁻¹ * (u.1 * g * v.1) * v.1⁻¹ := by group
    rw [hEq] at hgH
    exact hgH (H.mul_mem (H.mul_mem (H.inv_mem (hKH.le u.2)) hmem) (H.inv_mem (hKH.le v.2)))
  have hconj_mem : ∀ w : ↥I, g⁻¹ * w.1 * g ∈ K := by
    intro w
    rcases w.2.2 with ⟨t, htK, htEq⟩
    have hEq : g⁻¹ * w.1 * g = t := by
      have : w.1 = g * t * g⁻¹ := htEq.symm
      rw [this]
      group
    rw [hEq]
    exact htK
  let e : (↥K × ↥K) ≃ {x : G // x ∉ H} × ↥I :=
    { toFun := fun p =>
        let x : {x : G // x ∉ H} := ⟨p.1.1 * g * p.2.1, hnotH p.1 p.2⟩
        have hwK : (u₀ x).1⁻¹ * p.1.1 ∈ K := K.mul_mem (K.inv_mem (u₀ x).2) p.1.2
        have hwC : (u₀ x).1⁻¹ * p.1.1 ∈ K.map (MulAut.conj g).toMonoidHom := by
          refine ⟨(v₀ x).1 * p.2.1⁻¹, K.mul_mem (v₀ x).2 (K.inv_mem p.2.2), ?_⟩
          change g * ((v₀ x).1 * p.2.1⁻¹) * g⁻¹ = (u₀ x).1⁻¹ * p.1.1
          have hx : (u₀ x).1 * g * (v₀ x).1 = p.1.1 * g * p.2.1 := (huv₀ x).symm
          calc g * ((v₀ x).1 * p.2.1⁻¹) * g⁻¹
              = (u₀ x).1⁻¹ * ((u₀ x).1 * g * (v₀ x).1) * p.2.1⁻¹ * g⁻¹ := by group
            _ = (u₀ x).1⁻¹ * (p.1.1 * g * p.2.1) * p.2.1⁻¹ * g⁻¹ := by rw [hx]
            _ = (u₀ x).1⁻¹ * p.1.1 := by group
        (x, ⟨(u₀ x).1⁻¹ * p.1.1, hwK, hwC⟩)
      invFun := fun q =>
        let u : ↥K := ⟨(u₀ q.1).1 * q.2.1, K.mul_mem (u₀ q.1).2 q.2.2.1⟩
        let v : ↥K :=
          ⟨(g⁻¹ * q.2.1 * g)⁻¹ * (v₀ q.1).1, K.mul_mem (K.inv_mem (hconj_mem q.2)) (v₀ q.1).2⟩
        (u, v)
      left_inv := by
        rintro ⟨u, v⟩
        let x : {x : G // x ∉ H} := ⟨u.1 * g * v.1, hnotH u v⟩
        have hx : (u₀ x).1 * g * (v₀ x).1 = u.1 * g * v.1 := (huv₀ x).symm
        ext
        · change (u₀ x).1 * ((u₀ x).1⁻¹ * u.1) = u.1
          group
        · change (g⁻¹ * ((u₀ x).1⁻¹ * u.1) * g)⁻¹ * (v₀ x).1 = v.1
          have h1 : g⁻¹ * ((u₀ x).1⁻¹ * u.1) * g = (v₀ x).1 * v.1⁻¹ := by
            calc g⁻¹ * ((u₀ x).1⁻¹ * u.1) * g
                = g⁻¹ * (u₀ x).1⁻¹ * (u.1 * g * v.1) * v.1⁻¹ := by group
              _ = g⁻¹ * (u₀ x).1⁻¹ * ((u₀ x).1 * g * (v₀ x).1) * v.1⁻¹ := by rw [← hx]
              _ = (v₀ x).1 * v.1⁻¹ := by group
          rw [h1]
          group
      right_inv := by
        rintro ⟨x, w⟩
        have hxEq : (u₀ x).1 * w.1 * g * ((g⁻¹ * w.1 * g)⁻¹ * (v₀ x).1) = x.1 := by
          calc (u₀ x).1 * w.1 * g * ((g⁻¹ * w.1 * g)⁻¹ * (v₀ x).1)
              = (u₀ x).1 * g * (v₀ x).1 := by group
            _ = x.1 := (huv₀ x).symm
        have hsub :
            (⟨(u₀ x).1 * w.1 * g * ((g⁻¹ * w.1 * g)⁻¹ * (v₀ x).1),
              hnotH ⟨(u₀ x).1 * w.1, K.mul_mem (u₀ x).2 w.2.1⟩
                ⟨(g⁻¹ * w.1 * g)⁻¹ * (v₀ x).1,
                  K.mul_mem (K.inv_mem (hconj_mem w)) (v₀ x).2⟩⟩ : {x : G // x ∉ H}) = x :=
          Subtype.ext hxEq
        refine Prod.ext hsub ?_
        apply Subtype.ext
        change (u₀ _).1⁻¹ * ((u₀ x).1 * w.1) = w.1
        rw [hsub]
        group }
  have hcard_e : Nat.card (↥K × ↥K) = Nat.card ({x : G // x ∉ H} × ↥I) := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_prod, ← sq] at hcard_e
  have hsum : Nat.card ↥H + Nat.card {x : G // x ∉ H} = Nat.card G := by
    have heq := Nat.card_congr (Equiv.sumCompl (fun x : G => x ∈ H))
    rw [Nat.card_sum] at heq
    exact heq
  have hsub : Nat.card {x : G // x ∉ H} = Nat.card G - Nat.card H := by omega
  rw [hsub] at hcard_e
  exact hcard_e.symm

theorem index_dvd_card {G : Type} [Group G] [Fintype G] {H K : Subgroup G}
    (hH : H < ⊤) (hKH : K < H) (hStar : DoubleCosetComplement H K) :
    (H.index - 1) * (K.subgroupOf H).index ∣ Nat.card K := by
  obtain ⟨g, -, hgH⟩ := SetLike.exists_of_lt hH
  have hEq := card_mul_inter_eq_sq hKH hStar hgH
  have hG : Nat.card ↥H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hHcard : Nat.card ↥(K.subgroupOf H) * (K.subgroupOf H).index = Nat.card ↥H :=
    Subgroup.card_mul_index (K.subgroupOf H)
  have hKeq : Nat.card ↥(K.subgroupOf H) = Nat.card ↥K := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hKH.le y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hKeq] at hHcard
  have hdiff : Nat.card G - Nat.card H = Nat.card ↥K * ((H.index - 1) * (K.subgroupOf H).index) := by
    rw [← hG, ← hHcard]
    have hidx : 1 ≤ H.index := by
      have : 0 < H.index := by
        by_contra h0
        have h0' : H.index = 0 := by omega
        rw [h0', mul_zero] at hG
        have hpos : 0 < Nat.card G := Nat.card_pos
        omega
      omega
    calc Nat.card ↥K * (K.subgroupOf H).index * H.index - Nat.card ↥K * (K.subgroupOf H).index
        = Nat.card ↥K * (K.subgroupOf H).index * (H.index - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
      _ = Nat.card ↥K * ((H.index - 1) * (K.subgroupOf H).index) := by ring
  rw [hdiff, sq] at hEq
  have hEq' :
      Nat.card ↥K * ((H.index - 1) * (K.subgroupOf H).index *
        Nat.card ↥(K ⊓ K.map (MulAut.conj g).toMonoidHom)) =
      Nat.card ↥K * Nat.card ↥K := by
    linarith
  have hKpos : 0 < Nat.card ↥K := Nat.card_pos
  have hcancel := Nat.eq_of_mul_eq_mul_left hKpos hEq'
  exact ⟨Nat.card ↥(K ⊓ K.map (MulAut.conj g).toMonoidHom), hcancel.symm⟩

/-! Part 2: Wreath product realization of arbitrary (M, L) -/

structure Wreath2 (M : Type) where
  fst : M
  snd : M
  swap : Bool

def wreathMul {M : Type} [Mul M] (x y : Wreath2 M) : Wreath2 M :=
  match x.swap with
  | false => ⟨x.fst * y.fst, x.snd * y.snd, y.swap⟩
  | true => ⟨x.fst * y.snd, x.snd * y.fst, !y.swap⟩

def wreathInv {M : Type} [Inv M] (x : Wreath2 M) : Wreath2 M :=
  match x.swap with
  | false => ⟨x.fst⁻¹, x.snd⁻¹, false⟩
  | true => ⟨x.snd⁻¹, x.fst⁻¹, true⟩

instance instGroupWreath2 (M : Type) [Group M] : Group (Wreath2 M) where
  mul := wreathMul
  one := ⟨1, 1, false⟩
  inv := wreathInv
  mul_assoc := by
    rintro ⟨a₁, b₁, s₁⟩ ⟨a₂, b₂, s₂⟩ ⟨a₃, b₃, s₃⟩
    change wreathMul (wreathMul ⟨a₁, b₁, s₁⟩ ⟨a₂, b₂, s₂⟩) ⟨a₃, b₃, s₃⟩ =
      wreathMul ⟨a₁, b₁, s₁⟩ (wreathMul ⟨a₂, b₂, s₂⟩ ⟨a₃, b₃, s₃⟩)
    cases s₁ <;> cases s₂ <;> cases s₃ <;> simp [wreathMul, mul_assoc]
  one_mul := by
    rintro ⟨a, b, s⟩
    change wreathMul ⟨1, 1, false⟩ ⟨a, b, s⟩ = ⟨a, b, s⟩
    cases s <;> simp [wreathMul]
  mul_one := by
    rintro ⟨a, b, s⟩
    change wreathMul ⟨a, b, s⟩ ⟨1, 1, false⟩ = ⟨a, b, s⟩
    cases s <;> simp [wreathMul]
  inv_mul_cancel := by
    rintro ⟨a, b, s⟩
    change wreathMul (wreathInv ⟨a, b, s⟩) ⟨a, b, s⟩ = ⟨1, 1, false⟩
    cases s <;> simp [wreathMul, wreathInv]

theorem wreath_realizes (M : Type) [Group M] (L : Subgroup M) (hL : L < ⊤) :
    ∃ (G : Type) (_ : Group G) (H K : Subgroup G),
      H < ⊤ ∧ K < H ∧ DoubleCosetComplement H K ∧
      (Finite M → Finite G) ∧
      ∃ φ : H →* M, Function.Surjective φ ∧ L.comap φ = K.subgroupOf H := by
  let H : Subgroup (Wreath2 M) :=
    { carrier := {x | x.swap = false}
      one_mem' := rfl
      mul_mem' := by
        rintro ⟨a₁, b₁, s₁⟩ ⟨a₂, b₂, s₂⟩ h1 h2
        change s₁ = false at h1
        change s₂ = false at h2
        subst h1; subst h2; rfl
      inv_mem' := by
        rintro ⟨a, b, s⟩ h
        change s = false at h
        subst h; rfl }
  let K : Subgroup (Wreath2 M) :=
    { carrier := {x | x.swap = false ∧ x.fst ∈ L}
      one_mem' := ⟨rfl, L.one_mem⟩
      mul_mem' := by
        rintro ⟨a₁, b₁, s₁⟩ ⟨a₂, b₂, s₂⟩ ⟨h1, hL1⟩ ⟨h2, hL2⟩
        change s₁ = false at h1
        change s₂ = false at h2
        subst h1; subst h2
        exact ⟨rfl, L.mul_mem hL1 hL2⟩
      inv_mem' := by
        rintro ⟨a, b, s⟩ ⟨h, hLa⟩
        change s = false at h
        subst h
        exact ⟨rfl, L.inv_mem hLa⟩ }
  have hHlt : H < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have hmem : (⟨1, 1, true⟩ : Wreath2 M) ∈ H := by rw [htop]; trivial
    exact Bool.noConfusion hmem
  have hKHle : K ≤ H := fun x hx => hx.1
  have hKHlt : K < H := by
    refine lt_of_le_of_ne hKHle fun hEq => ?_
    obtain ⟨m, -, hmL⟩ := SetLike.exists_of_lt hL
    have hmH : (⟨m, 1, false⟩ : Wreath2 M) ∈ H := rfl
    rw [← hEq] at hmH
    exact hmL hmH.2
  have hStar : DoubleCosetComplement H K := by
    intro g hg x
    by_cases hx : x ∈ H
    · exact Or.inl hx
    · right
      rcases g with ⟨g₁, g₂, sg⟩
      rcases x with ⟨x₁, x₂, sx⟩
      have hsg : sg = true := by
        cases sg
        · exact absurd rfl hg
        · rfl
      have hsx : sx = true := by
        cases sx
        · exact absurd rfl hx
        · rfl
      subst hsg; subst hsx
      refine ⟨⟨1, x₂ * g₂⁻¹, false⟩, ⟨rfl, L.one_mem⟩, ⟨1, g₁⁻¹ * x₁, false⟩, ⟨rfl, L.one_mem⟩, ?_⟩
      change (⟨x₁, x₂, true⟩ : Wreath2 M) =
        wreathMul (wreathMul ⟨1, x₂ * g₂⁻¹, false⟩ ⟨g₁, g₂, true⟩) ⟨1, g₁⁻¹ * x₁, false⟩
      simp [wreathMul]
  have hFin : Finite M → Finite (Wreath2 M) := by
    intro hM
    let e : Wreath2 M ≃ (M × M) × Bool :=
      { toFun := fun x => ((x.fst, x.snd), x.swap)
        invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact Finite.of_equiv ((M × M) × Bool) e.symm
  let φ : H →* M :=
    { toFun := fun h => h.1.fst
      map_one' := rfl
      map_mul' := by
        rintro ⟨⟨a₁, b₁, s₁⟩, h1⟩ ⟨⟨a₂, b₂, s₂⟩, h2⟩
        change s₁ = false at h1
        change s₂ = false at h2
        subst h1; subst h2
        rfl }
  have hSurj : Function.Surjective φ := fun m => ⟨⟨⟨m, 1, false⟩, rfl⟩, rfl⟩
  have hComap : L.comap φ = K.subgroupOf H := by
    ext ⟨⟨a, b, s⟩, hs⟩
    change s = false at hs
    subst hs
    change a ∈ L ↔ (false = false ∧ a ∈ L)
    simp
  exact ⟨Wreath2 M, inferInstance, H, K, hHlt, hKHlt, hStar, hFin, φ, hSurj, hComap⟩

/-! Part 3: Finite trivial-core non-rank-3 examples via SL₃(𝔽_q) -/

section SL3Examples

variable (F : Type) [Field F]

abbrev SL3 := Matrix.SpecialLinearGroup (Fin 3) F

theorem sl3_h_entry_ne_zero {A : SL3 F} (h1 : A.1 1 0 = 0) (h2 : A.1 2 0 = 0) :
    A.1 0 0 ≠ 0 := by
  intro h0
  have hdet := A.2
  rw [Matrix.det_fin_three, h0, h1, h2] at hdet
  simp at hdet

def slH : Subgroup (SL3 F) where
  carrier := {A | A.1 1 0 = 0 ∧ A.1 2 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    constructor
    · change (A.1 * B.1) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA1, hB1, hB2]
    · change (A.1 * B.1) 2 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA2, hB1, hB2]
  inv_mem' := by
    rintro A ⟨hA1, hA2⟩
    have h0 : A.1 0 0 ≠ 0 := sl3_h_entry_ne_zero F hA1 hA2
    have hinv : A⁻¹.1 * A.1 = 1 := by
      have := congrArg Subtype.val (inv_mul_cancel A)
      exact this
    constructor
    · have h1 := congrFun (congrFun hinv 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA1, hA2] at h1
      exact h1.resolve_right h0
    · have h2 := congrFun (congrFun hinv 2) 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA1, hA2] at h2
      exact h2.resolve_right h0

def slK : Subgroup (SL3 F) where
  carrier := {A | A.1 0 0 = 1 ∧ A.1 1 0 = 0 ∧ A.1 2 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨hA0, hA1, hA2⟩ ⟨hB0, hB1, hB2⟩
    refine ⟨?_, ?_, ?_⟩
    · change (A.1 * B.1) 0 0 = 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA0, hB0, hB1, hB2]
    · change (A.1 * B.1) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA1, hB1, hB2]
    · change (A.1 * B.1) 2 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA2, hB1, hB2]
  inv_mem' := by
    rintro A ⟨hA0, hA1, hA2⟩
    have hinv : A⁻¹.1 * A.1 = 1 := by
      have := congrArg Subtype.val (inv_mul_cancel A)
      exact this
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun (congrFun hinv 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hA0, hA1, hA2] using h0
    · have h1 := congrFun (congrFun hinv 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hA0, hA1, hA2] using h1
    · have h2 := congrFun (congrFun hinv 2) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hA0, hA1, hA2] using h2

def slM : Subgroup (SL3 F) where
  carrier := {A | A.1 1 0 = 0 ∧ A.1 2 0 = 0 ∧ (A.1 0 0) ^ 2 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨hA1, hA2, hA0⟩ ⟨hB1, hB2, hB0⟩
    refine ⟨?_, ?_, ?_⟩
    · change (A.1 * B.1) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA1, hB1, hB2]
    · change (A.1 * B.1) 2 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA2, hB1, hB2]
    · change ((A.1 * B.1) 0 0) ^ 2 = 1
      have h00 : (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, hB1, hB2]
      rw [h00, mul_pow, hA0, hB0, one_mul]
  inv_mem' := by
    rintro A ⟨hA1, hA2, hA0⟩
    have hinvH := (slH F).inv_mem ⟨hA1, hA2⟩
    refine ⟨hinvH.1, hinvH.2, ?_⟩
    have hinv : A⁻¹.1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have h00 := congrFun (congrFun hinv 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hA1, hA2, mul_zero, add_zero,
      Matrix.one_apply_eq] at h00
    have hsq : (A⁻¹.1 0 0) ^ 2 * (A.1 0 0) ^ 2 = 1 := by
      rw [← mul_pow, h00, one_pow]
    rw [hA0, mul_one] at hsq
    exact hsq

def matS : SL3 F :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

def matSInv : SL3 F :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem matS_inv_eq : (matS F)⁻¹ = matSInv F := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change (matSInv F).1 * (matS F).1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matS, matSInv, Matrix.mul_apply, Fin.sum_univ_three]

def matT : SL3 F :=
  ⟨!![0, 0, 1; 0, 1, 0; -1, 0, 0], by simp [Matrix.det_fin_three]⟩

def matTInv : SL3 F :=
  ⟨!![0, 0, -1; 0, 1, 0; 1, 0, 0], by simp [Matrix.det_fin_three]⟩

theorem matT_inv_eq : (matT F)⁻¹ = matTInv F := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change (matTInv F).1 * (matT F).1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]

def matE1 : SL3 F :=
  ⟨!![1, 0, 0; 1, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

def matE1Inv : SL3 F :=
  ⟨!![1, 0, 0; -1, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem matE1_inv_eq : (matE1 F)⁻¹ = matE1Inv F := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change (matE1Inv F).1 * (matE1 F).1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matE1, matE1Inv, Matrix.mul_apply, Fin.sum_univ_three]

def matE2 : SL3 F :=
  ⟨!![1, 0, 0; 0, 1, 0; 1, 0, 1], by simp [Matrix.det_fin_three]⟩

def matE2Inv : SL3 F :=
  ⟨!![1, 0, 0; 0, 1, 0; -1, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem matE2_inv_eq : (matE2 F)⁻¹ = matE2Inv F := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change (matE2Inv F).1 * (matE2 F).1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matE2, matE2Inv, Matrix.mul_apply, Fin.sum_univ_three]

def matD (c : F) (hc : c ≠ 0) : SL3 F :=
  ⟨!![c, 0, 0; 0, c⁻¹, 0; 0, 0, 1], by simp [Matrix.det_fin_three, hc]⟩

theorem matD_mem_slH (c : F) (hc : c ≠ 0) : matD F c hc ∈ slH F :=
  ⟨by simp [matD], by simp [matD]⟩

theorem matD_mem_slM (c : F) (hc : c ≠ 0) (hsq : c ^ 2 = 1) : matD F c hc ∈ slM F :=
  ⟨by simp [matD], by simp [matD], by simpa [matD] using hsq⟩

theorem sl_in_K_s_K (y : SL3 F) (hy : y ∉ slH F) :
    ∃ u ∈ slK F, ∃ v ∈ slK F, y = u * matS F * v := by
  have hbc : y.1 1 0 ≠ 0 ∨ y.1 2 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hy h
  have hex : ∃ u₁ ∈ slK F, (u₁ * y).1 0 0 = 0 ∧ (u₁ * y).1 1 0 = 1 ∧ (u₁ * y).1 2 0 = 0 := by
    by_cases hb : y.1 1 0 ≠ 0
    · let a := y.1 0 0
      let b := y.1 1 0
      let c := y.1 2 0
      let u₁ : SL3 F :=
        ⟨!![1, -a * b⁻¹, 0; 0, b⁻¹, 0; 0, -c, b], by
          simp [Matrix.det_fin_three]
          exact inv_mul_cancel₀ hb⟩
      refine ⟨u₁, ⟨by simp [u₁], by simp [u₁], by simp [u₁]⟩, ?_, ?_, ?_⟩
      · change (u₁.1 * y.1) 0 0 = 0
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_three, a, b, hb]
      · change (u₁.1 * y.1) 1 0 = 1
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_three, b, hb]
      · change (u₁.1 * y.1) 2 0 = 0
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_three, b, c]
        ring
    · push Not at hb
      have hc : y.1 2 0 ≠ 0 := hbc.resolve_left (not_not.mpr hb)
      let a := y.1 0 0
      let c := y.1 2 0
      let u₁ : SL3 F :=
        ⟨!![1, 0, -a * c⁻¹; 0, 0, c⁻¹; 0, -c, 0], by
          simp [Matrix.det_fin_three]
          exact inv_mul_cancel₀ hc⟩
      refine ⟨u₁, ⟨by simp [u₁], by simp [u₁], by simp [u₁]⟩, ?_, ?_, ?_⟩
      · change (u₁.1 * y.1) 0 0 = 0
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_three, a, c, hb, hc]
      · change (u₁.1 * y.1) 1 0 = 1
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_three, c, hb, hc]
      · change (u₁.1 * y.1) 2 0 = 0
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_three, hb]
  obtain ⟨u₁, hu₁K, h0, h1, h2⟩ := hex
  have hvK : (matS F)⁻¹ * (u₁ * y) ∈ slK F := by
    rw [matS_inv_eq]
    generalize u₁ * y = z at h0 h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    · change ((matSInv F).1 * z.1) 0 0 = 1
      simp [matSInv, Matrix.mul_apply, Fin.sum_univ_three, h1]
    · change ((matSInv F).1 * z.1) 1 0 = 0
      simp [matSInv, Matrix.mul_apply, Fin.sum_univ_three, h0]
    · change ((matSInv F).1 * z.1) 2 0 = 0
      simp [matSInv, Matrix.mul_apply, Fin.sum_univ_three, h2]
  refine ⟨u₁⁻¹, (slK F).inv_mem hu₁K, (matS F)⁻¹ * (u₁ * y), hvK, ?_⟩
  group

theorem sl_star : DoubleCosetComplement (slH F) (slK F) := by
  intro g hg x
  by_cases hx : x ∈ slH F
  · exact Or.inl hx
  · right
    obtain ⟨u₁, hu₁, v₁, hv₁, hgEq⟩ := sl_in_K_s_K F g hg
    obtain ⟨u₂, hu₂, v₂, hv₂, hxEq⟩ := sl_in_K_s_K F x hx
    refine ⟨u₂ * u₁⁻¹, (slK F).mul_mem hu₂ ((slK F).inv_mem hu₁),
      v₁⁻¹ * v₂, (slK F).mul_mem ((slK F).inv_mem hv₁) hv₂, ?_⟩
    rw [hxEq, hgEq]
    group

theorem sl_core_bot (hcube : ∀ c : F, c ^ 3 = 1 → c = 1) : (slH F).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  have hconj : ∀ B : SL3 F, B⁻¹ * A * B ∈ slH F := fun B => by
    simpa using Subgroup.normalCore_le (slH F) ((Subgroup.normalCore_normal (slH F)).conj_mem A hA B⁻¹)
  have hI : A ∈ slH F := Subgroup.normalCore_le (slH F) hA
  have h10 : A.1 1 0 = 0 := hI.1
  have h20 : A.1 2 0 = 0 := hI.2
  have hS := hconj (matS F)
  rw [matS_inv_eq] at hS
  have h01 : A.1 0 1 = 0 := by
    have := hS.1
    change (((matSInv F).1 * A.1) * (matS F).1) 1 0 = 0 at this
    simpa [matS, matSInv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h21 : A.1 2 1 = 0 := by
    have := hS.2
    change (((matSInv F).1 * A.1) * (matS F).1) 2 0 = 0 at this
    simpa [matS, matSInv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hT := hconj (matT F)
  rw [matT_inv_eq] at hT
  have h12 : A.1 1 2 = 0 := by
    have := hT.1
    change (((matTInv F).1 * A.1) * (matT F).1) 1 0 = 0 at this
    simpa [matT, matTInv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h02 : A.1 0 2 = 0 := by
    have := hT.2
    change (((matTInv F).1 * A.1) * (matT F).1) 2 0 = 0 at this
    simpa [matT, matTInv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hE1 := hconj (matE1 F)
  rw [matE1_inv_eq] at hE1
  have h11 : A.1 1 1 = A.1 0 0 := by
    have := hE1.1
    change (((matE1Inv F).1 * A.1) * (matE1 F).1) 1 0 = 0 at this
    simp [matE1, matE1Inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      h10, h01] at this
    linear_combination this
  have hE2 := hconj (matE2 F)
  rw [matE2_inv_eq] at hE2
  have h22 : A.1 2 2 = A.1 0 0 := by
    have := hE2.2
    change (((matE2Inv F).1 * A.1) * (matE2 F).1) 2 0 = 0 at this
    simp [matE2, matE2Inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      h20, h02] at this
    linear_combination this
  have hdet := A.2
  rw [Matrix.det_fin_three, h10, h20, h01, h21, h02, h12, h11, h22] at hdet
  have h00_cube : (A.1 0 0) ^ 3 = 1 := by
    linear_combination hdet
  have h00 : A.1 0 0 = 1 := hcube (A.1 0 0) h00_cube
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h22, h10, h20, h01, h21, h02, h12]

def slHProj : slH F →* Fˣ where
  toFun A := Units.mk0 (A.1.1 0 0) (sl3_h_entry_ne_zero F A.2.1 A.2.2)
  map_one' := by ext; simp
  map_mul' := by
    rintro ⟨A, hA1, hA2⟩ ⟨B, hB1, hB2⟩
    ext
    change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, hB1, hB2]

theorem slK_eq_ker : (slK F).subgroupOf (slH F) = (slHProj F).ker := by
  ext ⟨A, hA1, hA2⟩
  change (A.1 0 0 = 1 ∧ A.1 1 0 = 0 ∧ A.1 2 0 = 0) ↔
    Units.mk0 (A.1 0 0) (sl3_h_entry_ne_zero F hA1 hA2) = 1
  simp [Units.ext_iff, hA1, hA2]

theorem sl_normal_and_abelian :
    ((slK F).subgroupOf (slH F)).Normal ∧
    ∀ x y : slH F, x * y * x⁻¹ * y⁻¹ ∈ (slK F).subgroupOf (slH F) := by
  rw [slK_eq_ker F]
  refine ⟨(slHProj F).normal_ker, ?_⟩
  intro x y
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
  calc (slHProj F) x * (slHProj F) y * ((slHProj F) x)⁻¹ * ((slHProj F) y)⁻¹
      = (slHProj F) x * ((slHProj F) x)⁻¹ * ((slHProj F) y * ((slHProj F) y)⁻¹) := by
          ac_rfl
    _ = 1 := by simp

theorem sl_not_two_trans (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ¬ (∀ a b c d : slH F ⧸ (slK F).subgroupOf (slH F),
      a ≠ b → c ≠ d → ∃ h : slH F, h • a = c ∧ h • b = d) := by
  intro h2t
  have hm1_ne_0 : (-1 : F) ≠ 0 := by simp
  have hm1_ne_1 : (-1 : F) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  have h2_ne_1 : (2 : F) ≠ 1 := by
    intro h
    have : (1 : F) = 0 := by linear_combination h
    exact one_ne_zero this
  let e1 : slH F := 1
  let bm : slH F := ⟨matD F (-1) hm1_ne_0, matD_mem_slH F (-1) hm1_ne_0⟩
  let dm : slH F := ⟨matD F 2 h2, matD_mem_slH F 2 h2⟩
  have hab : (e1 : slH F ⧸ (slK F).subgroupOf (slH F)) ≠ bm := by
    intro hEq
    have hmem : e1⁻¹ * bm ∈ (slK F).subgroupOf (slH F) := QuotientGroup.eq.mp hEq
    rw [slK_eq_ker F, MonoidHom.mem_ker] at hmem
    have hval := congrArg Units.val hmem
    simp [slHProj, e1, bm, matD] at hval
    exact hm1_ne_1 hval
  have hcd : (e1 : slH F ⧸ (slK F).subgroupOf (slH F)) ≠ dm := by
    intro hEq
    have hmem : e1⁻¹ * dm ∈ (slK F).subgroupOf (slH F) := QuotientGroup.eq.mp hEq
    rw [slK_eq_ker F, MonoidHom.mem_ker] at hmem
    have hval := congrArg Units.val hmem
    simp [slHProj, e1, dm, matD] at hval
    exact h2_ne_1 hval
  obtain ⟨h, h1, h2'⟩ := h2t e1 bm e1 dm hab hcd
  have h1' : (h * e1)⁻¹ * e1 ∈ (slK F).subgroupOf (slH F) := QuotientGroup.eq.mp h1
  have h2'' : (h * bm)⁻¹ * dm ∈ (slK F).subgroupOf (slH F) := QuotientGroup.eq.mp h2'
  rw [slK_eq_ker F, MonoidHom.mem_ker] at h1' h2''
  have hφ1 : (slHProj F) h = 1 := by
    have : ((slHProj F) h)⁻¹ = 1 := by simpa [e1] using h1'
    exact inv_eq_one.mp this
  have hφ2 : ((slHProj F) bm)⁻¹ * (slHProj F) dm = 1 := by
    simpa [hφ1] using h2''
  have hval := congrArg Units.val hφ2
  simp [slHProj, bm, dm, matD] at hval
  apply h3
  linear_combination -hval

theorem sl_strict_chain (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    slH F < ⊤ ∧ slK F < slH F ∧ ∃ M : Subgroup (SL3 F), slK F < M ∧ M < slH F := by
  have hm1_ne_0 : (-1 : F) ≠ 0 := by simp
  have hm1_ne_1 : (-1 : F) ≠ 1 := by
    intro h; apply h2; linear_combination -h
  have h2sq_ne_1 : (2 : F) ^ 2 ≠ 1 := by
    intro h; apply h3; linear_combination h
  have hHlt : slH F < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have hmem : matS F ∈ slH F := by rw [htop]; trivial
    have h10 : (matS F).1 1 0 = 0 := hmem.1
    simp [matS] at h10
  have hKMle : slK F ≤ slM F := fun A ⟨h0, h1, h2⟩ => ⟨h1, h2, by simp [h0]⟩
  have hKMlt : slK F < slM F := by
    refine lt_of_le_of_ne hKMle fun hEq => ?_
    have hmem : matD F (-1) hm1_ne_0 ∈ slM F := matD_mem_slM F (-1) hm1_ne_0 (by ring)
    rw [← hEq] at hmem
    have h00 : (matD F (-1) hm1_ne_0).1 0 0 = 1 := hmem.1
    simp [matD] at h00
    exact hm1_ne_1 h00
  have hMHle : slM F ≤ slH F := fun A ⟨h1, h2, _⟩ => ⟨h1, h2⟩
  have hMHlt : slM F < slH F := by
    refine lt_of_le_of_ne hMHle fun hEq => ?_
    have hmem : matD F 2 h2 ∈ slH F := matD_mem_slH F 2 h2
    rw [← hEq] at hmem
    have hsq : ((matD F 2 h2).1 0 0) ^ 2 = 1 := hmem.2.2
    have h00 : (matD F 2 h2).1 0 0 = 2 := by simp [matD]
    rw [h00] at hsq
    exact h2sq_ne_1 hsq
  exact ⟨hHlt, lt_trans hKMlt hMHlt, slM F, hKMlt, hMHlt⟩

theorem sl_many_double_cosets {k : ℕ} (e : Fin k ↪ F) :
    ∃ f : Fin k → SL3 F, Pairwise fun i j => ∀ u ∈ slK F, ∀ v ∈ slK F, f i ≠ u * f j * v := by
  classical
  let f : Fin k → SL3 F := fun i =>
    if h : e i = 0 then matS F else matD F (e i) h
  refine ⟨f, ?_⟩
  intro i j hij u hu v hv hEq
  have heij : e i ≠ e j := fun h => hij (e.injective h)
  have hKH : slK F ≤ slH F := fun A h => ⟨h.2.1, h.2.2⟩
  by_cases hi : e i = 0
  · have hj : e j ≠ 0 := by intro h; exact heij (hi.trans h.symm)
    have hfi : f i = matS F := by simp [f, hi]
    have hfj : f j = matD F (e j) hj := by simp [f, hj]
    have hfjH : f j ∈ slH F := by rw [hfj]; exact matD_mem_slH F (e j) hj
    have hmemH : matS F ∈ slH F := by
      rw [← hfi, hEq]
      exact (slH F).mul_mem ((slH F).mul_mem (hKH hu) hfjH) (hKH hv)
    have h10 : (matS F).1 1 0 = 0 := hmemH.1
    simp [matS] at h10
  · by_cases hj : e j = 0
    · have hfi : f i = matD F (e i) hi := by simp [f, hi]
      have hfj : f j = matS F := by simp [f, hj]
      have hfiH : f i ∈ slH F := by rw [hfi]; exact matD_mem_slH F (e i) hi
      have hsH : matS F ∈ slH F := by
        have hEq' : matS F = u⁻¹ * f i * v⁻¹ := by rw [← hfj, hEq]; group
        rw [hEq']
        exact (slH F).mul_mem ((slH F).mul_mem ((slH F).inv_mem (hKH hu)) hfiH)
          ((slH F).inv_mem (hKH hv))
      have h10 : (matS F).1 1 0 = 0 := hsH.1
      simp [matS] at h10
    · have hfi : f i = matD F (e i) hi := by simp [f, hi]
      have hfj : f j = matD F (e j) hj := by simp [f, hj]
      have hfiH : f i ∈ slH F := by rw [hfi]; exact matD_mem_slH F (e i) hi
      have hfjH : f j ∈ slH F := by rw [hfj]; exact matD_mem_slH F (e j) hj
      have hprod : (⟨f i, hfiH⟩ : slH F) =
          ⟨u, hKH hu⟩ * ⟨f j, hfjH⟩ * ⟨v, hKH hv⟩ := by
        apply Subtype.ext
        exact hEq
      have hproj := congrArg (fun x => (slHProj F x).val) hprod
      simp only [map_mul, Units.val_mul] at hproj
      have hu0 : (slHProj F ⟨u, hKH hu⟩).val = 1 := hu.1
      have hv0 : (slHProj F ⟨v, hKH hv⟩).val = 1 := hv.1
      rw [hu0, hv0, one_mul, mul_one] at hproj
      have hei : (slHProj F ⟨f i, hfiH⟩).val = e i := by simp [slHProj, hfi, matD]
      have hej : (slHProj F ⟨f j, hfjH⟩).val = e j := by simp [slHProj, hfj, matD]
      rw [hei, hej] at hproj
      exact heij hproj

end SL3Examples

theorem pow_five_odd_mod_three (m : ℕ) : 5 ^ (2 * m + 1) % 3 = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hEq : 5 ^ (2 * (m + 1) + 1) = 25 * 5 ^ (2 * m + 1) := by ring
      rw [hEq]
      omega

theorem pow_five_odd_ge_max (n : ℕ) : max n 5 ≤ 5 ^ (2 * n + 1) := by
  have h1 : 5 ≤ 5 ^ (2 * n + 1) := by
    calc 5 = 5 ^ 1 := by ring
      _ ≤ 5 ^ (2 * n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : n ≤ 5 ^ (2 * n + 1) := by
    induction n with
    | zero => omega
    | succ k ih =>
        have hEq : 5 ^ (2 * (k + 1) + 1) = 25 * 5 ^ (2 * k + 1) := by ring
        have hpos : 1 ≤ 5 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
        omega
  exact max_le h2 h1

theorem trivial_core_examples (n : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H K : Subgroup G),
      H < ⊤ ∧ K < H ∧ DoubleCosetComplement H K ∧
      H.normalCore = ⊥ ∧
      (K.subgroupOf H).Normal ∧
      (∀ x y : H, x * y * x⁻¹ * y⁻¹ ∈ K.subgroupOf H) ∧
      (∃ M : Subgroup G, K < M ∧ M < H) ∧
      ¬ (∀ a b c d : H ⧸ K.subgroupOf H, a ≠ b → c ≠ d → ∃ h : H, h • a = c ∧ h • b = d) ∧
      ∃ f : Fin (max n 5) → G, Pairwise fun i j => ∀ u ∈ K, ∀ v ∈ K, f i ≠ u * f j * v := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 (2 * n + 1)
  have hcard : Nat.card F = 5 ^ (2 * n + 1) := GaloisField.card 5 (2 * n + 1) (by omega)
  let _ : Fintype F := Fintype.ofFinite F
  have hfcard : Fintype.card F = 5 ^ (2 * n + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hdvd : 5 ∣ 2 := (CharP.cast_eq_zero_iff F 5 2).mp (by simpa using h)
    omega
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have hdvd : 5 ∣ 3 := (CharP.cast_eq_zero_iff F 5 3).mp (by simpa using h)
    omega
  have hcube : ∀ c : F, c ^ 3 = 1 → c = 1 := by
    intro c hc3
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at hc3
      simp at hc3
    have hpow : c ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc0
    rw [hfcard] at hpow
    have hmod := pow_five_odd_mod_three n
    have hge : 5 ≤ 5 ^ (2 * n + 1) := le_trans (le_max_right n 5) (pow_five_odd_ge_max n)
    let k := (5 ^ (2 * n + 1) - 1) / 3
    have hk : 5 ^ (2 * n + 1) - 1 = 3 * k + 1 := by omega
    rw [hk, pow_add, pow_mul, hc3, one_pow, one_mul, pow_one] at hpow
    exact hpow
  have hle : max n 5 ≤ Fintype.card F := by
    rw [hfcard]
    exact pow_five_odd_ge_max n
  let emb : Fin (max n 5) ↪ F :=
    (Fin.castLEOrderEmb hle).toEmbedding.trans (Fintype.equivFin F).symm.toEmbedding
  let _ : Fintype (SL3 F) := Fintype.ofFinite (SL3 F)
  obtain ⟨hHlt, hKHlt, hM⟩ := sl_strict_chain F h2 h3
  obtain ⟨hNorm, hAb⟩ := sl_normal_and_abelian F
  obtain ⟨f, hf⟩ := sl_many_double_cosets F emb
  exact ⟨SL3 F, inferInstance, inferInstance, slH F, slK F,
    hHlt, hKHlt, sl_star F, sl_core_bot F hcube, hNorm, hAb, hM,
    sl_not_two_trans F h2 h3, f, hf⟩

end OMA.P_mo_414413_c3

theorem OMA.solution : type_of% @OMA.S_mo_414413_c3.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H K hH hKH hStar
    refine ⟨?_, ?_, ?_⟩
    · intro M hKM hMlt
      exact OMA.P_mo_414413_c3.max_subgroup_unique hStar hKM hMlt
    · intro hCore
      exact ⟨fun N hN hNne => OMA.P_mo_414413_c3.normal_sup_and_nonabelian hKH hStar hCore hN hNne,
        OMA.P_mo_414413_c3.not_solvable_of_core_bot hH hKH hStar hCore⟩
    · intro _
      exact ⟨fun g hg => OMA.P_mo_414413_c3.card_mul_inter_eq_sq hKH hStar hg,
        OMA.P_mo_414413_c3.index_dvd_card hH hKH hStar⟩
  · intro M _ L hL
    exact OMA.P_mo_414413_c3.wreath_realizes M L hL
  · intro n
    exact OMA.P_mo_414413_c3.trivial_core_examples n
