import OMAStatements.S_mo_391422_c2

open OMA.S_mo_391422_c2

namespace OMA.P_mo_391422_c2

section lin
variable {K V V' : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V']

def FE {J : Type} (A : J → V →ₗ[K] V) : Prop :=
  (∀ i v, A i (A i v) = v) ∧ (∀ i j, i ≠ j → ∀ v, A i (A j v) = -(A j (A i v)))

def Pl (a : V →ₗ[K] V) : Submodule K V := LinearMap.ker (a - LinearMap.id)

theorem mem_Pl (a : V →ₗ[K] V) (v : V) : v ∈ Pl a ↔ a v = v := by
  simp [Pl, sub_eq_zero]

theorem half_add (v : V) : (1/2 : K) • (v + v) = v := by
  rw [← two_smul K v, smul_smul]; norm_num

def Phi (a b : V →ₗ[K] V) (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v)
    (hab : ∀ v, a (b v) = -(b (a v))) : (Pl a × Pl a) ≃ₗ[K] V where
  toFun z := (z.1 : V) + b z.2
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
  map_smul' c z := by simp
  invFun v := (⟨(1/2 : K) • (v + a v), by rw [mem_Pl, map_smul, map_add, ha, add_comm]⟩,
    ⟨(1/2 : K) • (b v + a (b v)), by rw [mem_Pl, map_smul, map_add, ha, add_comm]⟩)
  left_inv z := by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := z
    rw [mem_Pl] at hx hy
    ext
    · change (1/2 : K) • ((x + b y) + a (x + b y)) = x
      rw [map_add, hab, hx, hy]
      have : x + b y + (x + -(b y)) = x + x := by abel
      rw [this, half_add]
    · change (1/2 : K) • (b (x + b y) + a (b (x + b y))) = y
      rw [map_add, map_add, hb, hab, hx, hy]
      have : b x + y + (-(b x) + y) = y + y := by abel
      rw [this, half_add]
  right_inv v := by
    change (1/2 : K) • (v + a v) + b ((1/2 : K) • (b v + a (b v))) = v
    rw [map_smul, map_add, hb, hab, map_neg, hb, ← smul_add]
    have : v + a v + (v + -(a v)) = v + v := by abel
    rw [this, half_add]

theorem Phi_apply (a b : V →ₗ[K] V) (ha) (hb) (hab) (x y : Pl a) :
    Phi a b ha hb hab (x, y) = (x : V) + b y := rfl

/-- twisted operator -/
def tw (I : K) (a b c : V →ₗ[K] V) : V →ₗ[K] V := I • (a ∘ₗ b ∘ₗ c)

theorem tw_apply (I : K) (a b c : V →ₗ[K] V) (v : V) : tw I a b c v = I • a (b (c v)) := rfl

theorem tw_mem (I : K) (a b c : V →ₗ[K] V) (ha : ∀ v, a (a v) = v)
    (hab : ∀ v, a (b v) = -(b (a v)))
    (hac : ∀ v, a (c v) = -(c (a v))) (v : V) (hv : v ∈ Pl a) : tw I a b c v ∈ Pl a := by
  rw [mem_Pl] at hv ⊢
  rw [tw_apply, map_smul, ha, hab, hac, hv, map_neg, neg_neg]

theorem tw_tw (I : K) (hI : I * I = -1) (a b c d : V →ₗ[K] V) (ha : ∀ v, a (a v) = v)
    (hb : ∀ v, b (b v) = v) (hab : ∀ v, a (b v) = -(b (a v)))
    (hac : ∀ v, a (c v) = -(c (a v))) (hbc : ∀ v, b (c v) = -(c (b v))) (v : V) :
    tw I a b c (tw I a b d v) = c (d v) := by
  rw [tw_apply, tw_apply]
  simp only [map_smul, smul_smul, hI]
  have h1 : c (a (b (d v))) = a (b (c (d v))) := by
    have e1 := hac (b (d v))
    have e2 := hbc (d v)
    rw [e2, map_neg, e1, neg_neg]
  rw [h1]
  have h2 : ∀ w, a (b (a (b w))) = -w := by
    intro w
    rw [hab w, map_neg, map_neg, hb, ha]
  rw [h2]; simp

theorem c_eq (I : K) (hI : I * I = -1) (a b c : V →ₗ[K] V) (ha : ∀ v, a (a v) = v)
    (hb : ∀ v, b (b v) = v) (hab : ∀ v, a (b v) = -(b (a v))) (v : V) :
    c v = I • a (b (tw I a b c v)) := by
  rw [tw_apply]
  simp only [map_smul, smul_smul, hI]
  rw [hab (a _), ha, hb]; simp

def res (I : K) (a b c : V →ₗ[K] V) (ha : ∀ v, a (a v) = v)
    (hab : ∀ v, a (b v) = -(b (a v)))
    (hac : ∀ v, a (c v) = -(c (a v))) : Pl a →ₗ[K] Pl a :=
  (tw I a b c).restrict (tw_mem I a b c ha hab hac)

theorem res_coe (I : K) (a b c : V →ₗ[K] V) (ha) (hab) (hac) (x : Pl a) :
    ((res I a b c ha hab hac x : Pl a) : V) = tw I a b c x := rfl

theorem c_Phi (I : K) (hI : I * I = -1) (a b c : V →ₗ[K] V) (ha : ∀ v, a (a v) = v)
    (hb : ∀ v, b (b v) = v) (hab : ∀ v, a (b v) = -(b (a v)))
    (hac : ∀ v, a (c v) = -(c (a v))) (hbc : ∀ v, b (c v) = -(c (b v))) (x y : Pl a) :
    c (Phi a b ha hb hab (x, y)) = Phi a b ha hb hab
      (I • res I a b c ha hab hac y, -(I • res I a b c ha hab hac x)) := by
  have key : ∀ z : Pl a, c (z : V) = -(I • b (res I a b c ha hab hac z : V)) := by
    intro z
    have h := (mem_Pl a _).1 (res I a b c ha hab hac z).2
    rw [c_eq I hI a b c ha hb hab, ← res_coe I a b c ha hab hac, hab, h, smul_neg]
  rw [Phi_apply, Phi_apply, map_add, key x]
  have e : c (b (y : V)) = I • (res I a b c ha hab hac y : V) := by
    have := hbc (y : V)
    rw [key y, map_neg, map_smul, hb] at this
    exact (neg_injective this).symm
  rw [e]
  simp only [Submodule.coe_smul, Submodule.coe_neg, map_neg, map_smul]
  abel

theorem a_Phi (a b : V →ₗ[K] V) (ha) (hb) (hab) (x y : Pl a) :
    a (Phi a b ha hb hab (x, y)) = Phi a b ha hb hab (x, -y) := by
  have hx := (mem_Pl a _).1 x.2
  have hy := (mem_Pl a _).1 y.2
  rw [Phi_apply, Phi_apply, map_add, hab, hx, hy]; simp

theorem b_Phi (a b : V →ₗ[K] V) (ha) (hb : ∀ v, b (b v) = v) (hab) (x y : Pl a) :
    b (Phi a b ha hb hab (x, y)) = Phi a b ha hb hab (y, x) := by
  rw [Phi_apply, Phi_apply, map_add, hb, add_comm]

theorem finrank_Pl [FiniteDimensional K V] (a b : V →ₗ[K] V) (ha : ∀ v, a (a v) = v)
    (hb : ∀ v, b (b v) = v) (hab : ∀ v, a (b v) = -(b (a v))) (n : ℕ)
    (h : Module.finrank K V = 2^(n+1)) : Module.finrank K (Pl a) = 2^n := by
  have := (Phi a b ha hb hab).finrank_eq
  rw [Module.finrank_prod, h, pow_succ] at this
  omega

end lin

variable {K : Type} [Field K] [CharZero K]

theorem one_dim {V : Type} [AddCommGroup V] [Module K V] (h : Module.finrank K V = 1)
    (A : V →ₗ[K] V) (hA : ∀ v, A (A v) = v) :
    ∃ c : K, c * c = 1 ∧ ∀ v, A v = c • v := by
  obtain ⟨v, hv, hs⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hs (A v)
  refine ⟨c, ?_, ?_⟩
  · have h1 := hA v
    rw [← hc, map_smul, ← hc, smul_smul] at h1
    have h2 : (c * c - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 hv
  · intro w
    obtain ⟨d, rfl⟩ := hs w
    rw [map_smul, ← hc, smul_comm]

theorem conj (I : K) (hI : I * I = -1) (n : ℕ) : ∀ (V V' : Type) [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V] [FiniteDimensional K V'],
    Module.finrank K V = 2^n → Module.finrank K V' = 2^n →
    ∀ (A : Fin (2*n+1) → V →ₗ[K] V) (B : Fin (2*n+1) → V' →ₗ[K] V'), FE A → FE B →
    ∃ e : V ≃ₗ[K] V', ∃ ε : Fin (2*n+1) → K, (∀ i, ε i * ε i = 1) ∧
      ∀ i v, e (A i v) = ε i • B i (e v) := by
  induction n with
  | zero =>
    intro V V' _ _ _ _ _ _ h h' A B hA hB
    have e : V ≃ₗ[K] V' := LinearEquiv.ofFinrankEq V V' (h.trans h'.symm)
    have h1 : ∀ i, ∃ c : K, c * c = 1 ∧ ∀ v, A i v = c • v :=
      fun i => one_dim (by simpa using h) (A i) (hA.1 i)
    have h2 : ∀ i, ∃ c : K, c * c = 1 ∧ ∀ v, B i v = c • v :=
      fun i => one_dim (by simpa using h') (B i) (hB.1 i)
    choose c hc hc' using h1
    choose d hd hd' using h2
    refine ⟨e, fun i => c i * d i, ?_, ?_⟩
    · intro i
      calc c i * d i * (c i * d i) = (c i * c i) * (d i * d i) := by ring
        _ = 1 := by rw [hc, hd, one_mul]
    · intro i v
      rw [hc', hd', map_smul, smul_smul, mul_assoc, hd, mul_one]
  | succ n ih =>
    intro V V' _ _ _ _ _ _ h h' A B hA hB
    change Fin ((2*n+1)+1+1) → V →ₗ[K] V at A
    change Fin ((2*n+1)+1+1) → V' →ₗ[K] V' at B
    have n01 : (0 : Fin ((2*n+1)+1+1)) ≠ (0 : Fin ((2*n+1)+1)).succ := (Fin.succ_ne_zero _).symm
    have n0 : ∀ i : Fin (2*n+1), (0 : Fin ((2*n+1)+1+1)) ≠ i.succ.succ :=
      fun i => (Fin.succ_ne_zero _).symm
    have n1 : ∀ i : Fin (2*n+1), (0 : Fin ((2*n+1)+1)).succ ≠ i.succ.succ :=
      fun i hh => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ hh)
    have nn : ∀ i j : Fin (2*n+1), i ≠ j → i.succ.succ ≠ j.succ.succ :=
      fun i j hij hh => hij (Fin.succ_injective _ (Fin.succ_injective _ hh))
    have a1 := hA.1 0
    have a2 := hA.1 (0 : Fin ((2*n+1)+1)).succ
    have a3 := hA.2 _ _ n01
    have a4 := fun i => hA.2 _ _ (n0 i)
    have a5 := fun i => hA.2 _ _ (n1 i)
    have b1 := hB.1 0
    have b2 := hB.1 (0 : Fin ((2*n+1)+1)).succ
    have b3 := hB.2 _ _ n01
    have b4 := fun i => hB.2 _ _ (n0 i)
    have b5 := fun i => hB.2 _ _ (n1 i)
    obtain ⟨f, ε, hε, hf⟩ := ih (Pl (A 0)) (Pl (B 0)) (finrank_Pl _ _ a1 a2 a3 n h)
      (finrank_Pl _ _ b1 b2 b3 n h')
      (fun i => res I _ _ (A i.succ.succ) a1 a3 (a4 i))
      (fun i => res I _ _ (B i.succ.succ) b1 b3 (b4 i))
      (by
        constructor
        · intro i v
          apply Subtype.ext
          rw [res_coe, res_coe, tw_tw I hI _ _ _ _ a1 a2 a3 (a4 i) (a5 i)]
          exact hA.1 _ _
        · intro i j hij v
          apply Subtype.ext
          rw [Submodule.coe_neg, res_coe, res_coe, res_coe, res_coe,
            tw_tw I hI _ _ _ _ a1 a2 a3 (a4 i) (a5 i), tw_tw I hI _ _ _ _ a1 a2 a3 (a4 j) (a5 j)]
          exact hA.2 _ _ (nn i j hij) _)
      (by
        constructor
        · intro i v
          apply Subtype.ext
          rw [res_coe, res_coe, tw_tw I hI _ _ _ _ b1 b2 b3 (b4 i) (b5 i)]
          exact hB.1 _ _
        · intro i j hij v
          apply Subtype.ext
          rw [Submodule.coe_neg, res_coe, res_coe, res_coe, res_coe,
            tw_tw I hI _ _ _ _ b1 b2 b3 (b4 i) (b5 i), tw_tw I hI _ _ _ _ b1 b2 b3 (b4 j) (b5 j)]
          exact hB.2 _ _ (nn i j hij) _)
    let e : V ≃ₗ[K] V' := (Phi _ _ a1 a2 a3).symm.trans
      ((LinearEquiv.prodCongr f f).trans (Phi _ _ b1 b2 b3))
    have he : ∀ x y, e (Phi _ _ a1 a2 a3 (x, y)) = Phi _ _ b1 b2 b3 (f x, f y) := by
      intro x y
      simp [e]
    have hall : ∀ i, ∃ c : K, c * c = 1 ∧ ∀ v, e (A i v) = c • B i (e v) := by
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · refine ⟨1, one_mul 1, fun v => ?_⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := (Phi _ _ a1 a2 a3).surjective v
        rw [a_Phi, he, he, a_Phi, one_smul, map_neg]
      · refine ⟨1, one_mul 1, fun v => ?_⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := (Phi _ _ a1 a2 a3).surjective v
        rw [b_Phi, he, he, b_Phi, one_smul]
      · refine ⟨ε i, hε i, fun v => ?_⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := (Phi _ _ a1 a2 a3).surjective v
        rw [c_Phi I hI _ _ _ a1 a2 a3 (a4 i) (a5 i), he, he,
          c_Phi I hI _ _ _ b1 b2 b3 (b4 i) (b5 i),
          ← map_smul (Phi _ _ b1 b2 b3) (ε i)]
        congr 1
        rw [map_neg, map_smul, map_smul, hf i x, hf i y, Prod.smul_mk, smul_neg,
          smul_comm I (ε i), smul_comm I (ε i)]
    choose c hc hc' using hall
    exact ⟨e, c, hc, hc'⟩

theorem exF (I : K) (hI : I * I = -1) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V], Module.finrank K V = 2^n →
    ∃ A : Fin (2*n+1) → V →ₗ[K] V, FE A := by
  induction n with
  | zero =>
    intro V _ _ _ _
    refine ⟨fun _ => LinearMap.id, fun _ _ => rfl, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
  | succ n ih =>
    intro V _ _ _ h
    obtain ⟨C, hC⟩ := ih (Fin (2^n) → K) (by simp)
    let W := Fin (2^n) → K
    have e : V ≃ₗ[K] W × W := LinearEquiv.ofFinrankEq _ _ (by
      rw [h, Module.finrank_prod]; simp [W, pow_succ, mul_two])
    let a : W × W →ₗ[K] W × W :=
      { toFun := fun z => (z.1, -z.2)
        map_add' := fun z w => by
          change (z.1 + w.1, -(z.2 + w.2)) = (z.1 + w.1, -z.2 + -w.2)
          rw [neg_add]
        map_smul' := fun c z => by
          change (c • z.1, -(c • z.2)) = (c • z.1, c • -z.2)
          rw [smul_neg] }
    let b : W × W →ₗ[K] W × W :=
      { toFun := fun z => (z.2, z.1)
        map_add' := fun z w => rfl
        map_smul' := fun c z => rfl }
    let c : Fin (2*n+1) → W × W →ₗ[K] W × W := fun i =>
      { toFun := fun z => (I • C i z.2, -(I • C i z.1))
        map_add' := fun z w => by
          change (I • C i (z.2 + w.2), -(I • C i (z.1 + w.1))) =
            (I • C i z.2 + I • C i w.2, -(I • C i z.1) + -(I • C i w.1))
          rw [map_add, map_add, smul_add, smul_add, neg_add]
        map_smul' := fun c z => by
          change (I • C i (c • z.2), -(I • C i (c • z.1))) = (c • (I • C i z.2), c • -(I • C i z.1))
          rw [map_smul, map_smul, smul_comm I c, smul_comm I c, smul_neg] }
    have ca : ∀ x y, a (x, y) = (x, -y) := fun _ _ => rfl
    have cb : ∀ x y, b (x, y) = (y, x) := fun _ _ => rfl
    have cc : ∀ i x y, c i (x, y) = (I • C i y, -(I • C i x)) := fun _ _ _ => rfl
    let D : Fin ((2*n+1)+1+1) → W × W →ₗ[K] W × W := Fin.cons a (Fin.cons b c)
    have d0 : D 0 = a := rfl
    have d1 : D (0 : Fin ((2*n+1)+1)).succ = b := rfl
    have d2 : ∀ i : Fin (2*n+1), D i.succ.succ = c i := fun i => rfl
    have ccc : ∀ i j x y, c i (c j (x, y)) = (C i (C j x), C i (C j y)) := by
      intro i j x y
      rw [cc, cc]
      simp only [map_neg, map_smul, smul_neg, smul_smul, hI, neg_smul, one_smul, neg_neg]
    have hD : FE D := by
      constructor
      · intro i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
        · rintro ⟨x, y⟩; rw [d0, ca, ca, neg_neg]
        · rintro ⟨x, y⟩; rw [d1, cb, cb]
        · rintro ⟨x, y⟩; rw [d2, ccc, hC.1, hC.1]
      · intro i j
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
        · intro hh; exact absurd rfl hh
        · rintro - ⟨x, y⟩; rw [d0, d1, cb, ca, ca, cb]; simp
        · rintro - ⟨x, y⟩; rw [d0, d2, cc, ca, ca, cc]; simp
        · rintro - ⟨x, y⟩; rw [d0, d1, cb, ca, ca, cb]; simp
        · intro hh; exact absurd rfl hh
        · rintro - ⟨x, y⟩; rw [d1, d2, cc, cb, cb, cc]; simp
        · rintro - ⟨x, y⟩; rw [d0, d2, cc, ca, ca, cc]; simp
        · rintro - ⟨x, y⟩; rw [d1, d2, cc, cb, cb, cc]; simp
        · rintro hh ⟨x, y⟩
          have hij : i ≠ j := fun h => hh (by rw [h])
          rw [d2, d2, ccc, ccc, hC.2 i j hij, hC.2 i j hij]; rfl
    refine ⟨fun i => e.symm.toLinearMap ∘ₗ D i ∘ₗ e.toLinearMap, ?_, ?_⟩
    · intro i v
      simp [hD.1 i]
    · intro i j hij v
      simp [hD.2 i j hij]

section mat
variable {I J : Type} [Fintype I] [DecidableEq I]

theorem FE_of_Frame {A : J → Matrix I I K} (h : Frame A) : FE (fun i => Matrix.toLin' (A i)) := by
  constructor
  · intro i v
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h.1, Matrix.one_mulVec]
  · intro i j hij v
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [h.2 i j hij, Matrix.neg_mulVec]

theorem Frame_of_FE {A : J → (I → K) →ₗ[K] (I → K)} (h : FE A) :
    Frame (fun i => LinearMap.toMatrix' (A i)) := by
  constructor
  · intro i
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext; intro w; exact h.1 i w
  · intro i j hij
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_neg]
    congr 1
    apply LinearMap.ext; intro w; exact h.2 i j hij w

theorem move_one' (W : Submodule K (Matrix I I K)) : move 1 W = W :=
  (planeAction K I).one_smul W

theorem move_mul' (a b : (Matrix I I K)ˣ) (W : Submodule K (Matrix I I K)) :
    move (a*b) W = move a (move b W) :=
  (planeAction K I).mul_smul a b W

theorem mem_GSpin (W : Submodule K (Matrix I I K)) (g : (Matrix I I K)ˣ) :
    g ∈ GSpin W ↔ move g W = W := Iff.rfl

theorem frame_li [Nonempty I] [Fintype J] [DecidableEq J] {A : J → Matrix I I K} (h : Frame A) :
    LinearIndependent K A := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 : (∑ i, g i • A i) * A j + A j * (∑ i, g i • A i) = (2 * g j) • (1 : Matrix I I K) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single j]
    · rw [smul_mul_assoc, mul_smul_comm, h.1, two_mul, add_smul]
    · intro i _ hij
      rw [smul_mul_assoc, mul_smul_comm, h.2 i j hij, smul_neg, neg_add_cancel]
    · intro hh; exact absurd (Finset.mem_univ j) hh
  rw [hg, zero_mul, mul_zero, add_zero] at h1
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · simpa using h2
  · exact absurd h2 one_ne_zero

theorem span_signs (A B : J → Matrix I I K) (g : (Matrix I I K)ˣ) (ε : J → K)
    (hε : ∀ i, ε i * ε i = 1) (h : ∀ i, g.val * A i = ε i • (B i * g.val)) :
    move g (Submodule.span K (Set.range A)) = Submodule.span K (Set.range B) := by
  have h1 : ∀ i, LinearMap.mulLeftRight K (g.val, (g⁻¹).val) (A i) = ε i • B i := by
    intro i
    rw [LinearMap.mulLeftRight_apply, h i, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  unfold move
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [h1 i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : B i = ε i • LinearMap.mulLeftRight K (g.val, (g⁻¹).val) (A i) := by
      rw [h1 i, smul_smul, hε, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)

end mat

theorem plane_move (n : ℕ) (W : Submodule K (Matrix (Fin (2^n)) (Fin (2^n)) K))
    (hW : CliffordPlane n W) (g : (Matrix (Fin (2^n)) (Fin (2^n)) K)ˣ) :
    CliffordPlane n (move g W) := by
  obtain ⟨A, hA, rfl⟩ := hW
  have hm : ∀ X Y : Matrix (Fin (2^n)) (Fin (2^n)) K,
      (g.val * X * (g⁻¹).val) * (g.val * Y * (g⁻¹).val) = g.val * (X * Y) * (g⁻¹).val := by
    intro X Y
    calc _ = g.val * X * ((g⁻¹).val * g.val) * Y * (g⁻¹).val := by simp only [mul_assoc]
      _ = _ := by rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
  refine ⟨fun i => g.val * A i * (g⁻¹).val, ⟨?_, ?_⟩, ?_⟩
  · intro i
    change (g.val * A i * (g⁻¹).val) * (g.val * A i * (g⁻¹).val) = 1
    rw [hm, hA.1, mul_one, Units.mul_inv]
  · intro i j hij
    change (g.val * A i * (g⁻¹).val) * (g.val * A j * (g⁻¹).val) =
      -((g.val * A j * (g⁻¹).val) * (g.val * A i * (g⁻¹).val))
    rw [hm, hm, hA.2 i j hij, mul_neg, neg_mul]
  · apply span_signs _ _ g (fun _ => 1) (fun _ => one_mul 1)
    intro i
    change g.val * A i = (1 : K) • (g.val * A i * (g⁻¹).val * g.val)
    rw [one_smul, mul_assoc (g.val * A i), Units.inv_mul, mul_one]

theorem plane_trans (I : K) (hI : I * I = -1) (n : ℕ)
    (W U : Submodule K (Matrix (Fin (2^n)) (Fin (2^n)) K))
    (hW : CliffordPlane n W) (hU : CliffordPlane n U) :
    ∃ g : (Matrix (Fin (2^n)) (Fin (2^n)) K)ˣ, move g W = U := by
  obtain ⟨A, hA, rfl⟩ := hW
  obtain ⟨B, hB, rfl⟩ := hU
  obtain ⟨e, ε, hε, he⟩ := conj I hI n (Fin (2^n) → K) (Fin (2^n) → K) (by simp) (by simp)
    _ _ (FE_of_Frame hA) (FE_of_Frame hB)
  let g : (Matrix (Fin (2^n)) (Fin (2^n)) K)ˣ :=
    ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨g, span_signs A B g ε hε fun i => ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have := he i v
  change Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap * A i) v =
    Matrix.toLin' (ε i • (B i * LinearMap.toMatrix' e.toLinearMap)) v
  rw [map_smul, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact this

end OMA.P_mo_391422_c2

open OMA.P_mo_391422_c2

theorem OMA.solution : type_of% @OMA.S_mo_391422_c2.main := by
  intro ℓ _ n hn
  obtain ⟨I, hI'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl ℓ) (n := 2) (by norm_num)
  have hI : I * I = -1 := by rw [← pow_two, hI']
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA⟩ := exF I hI n (Fin (2^n) → PadicAlgCl ℓ) (by simp)
    exact ⟨_, _, Frame_of_FE hA, rfl⟩
  intro Γ _ _ _ ρ hρ W hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := hW
    rw [finrank_span_eq_card (frame_li hA), Fintype.card_fin]
  · intro φ hφ
    obtain ⟨a, ha⟩ := hφ.2
    refine ⟨move a W, ⟨plane_move n W hW a, ?_⟩, a, ha, rfl⟩
    intro γ
    have hf : move (spin W (φ γ)) W = W := (φ γ).property
    have h1 : ρ γ * a = a * spin W (φ γ) := by
      rw [ha γ]; simp
    rw [← move_mul', h1, move_mul', hf]
  · intro U hU
    obtain ⟨a, ha⟩ := plane_trans I hI n W U hW hU.1
    let φ : Γ → GSpin W := fun γ =>
      ⟨a⁻¹ * ρ γ * a, by
        rw [mem_GSpin, move_mul', move_mul', ha, hU.2 γ, ← ha, ← move_mul', inv_mul_cancel,
          move_one']⟩
    have hφ : Continuous φ := by
      apply Continuous.subtype_mk
      exact ((continuous_const.mul hρ).mul continuous_const)
    have hc : Conjugates a (spin W ∘ φ) ρ := by
      intro γ
      change ρ γ = a * (a⁻¹ * ρ γ * a) * a⁻¹
      group
    exact ⟨φ, ⟨hφ, a, hc⟩, a, hc, ha⟩
  · intro φ ψ U V _ _ hU hV
    obtain ⟨a, ha, rfl⟩ := hU
    obtain ⟨b, hb, rfl⟩ := hV
    have ha' : ∀ γ, ρ γ = a * spin W (φ γ) * a⁻¹ := ha
    have hb' : ∀ γ, ρ γ = b * spin W (ψ γ) * b⁻¹ := hb
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨b * h.val * a⁻¹, ?_, ?_⟩
      · intro γ
        have hh' : spin W (ψ γ) = h.val * spin W (φ γ) * h.val⁻¹ :=
          congrArg Subtype.val (hh γ)
        conv_lhs => rw [ha' γ]
        conv_rhs => rw [hb' γ, hh']
        group
      · have hhW : move h.val W = W := h.property
        rw [← move_mul', inv_mul_cancel_right, move_mul', hhW]
    · rintro ⟨c, hc, hcW⟩
      let h : GSpin W := ⟨b⁻¹ * c * a, by
        rw [mem_GSpin, move_mul', move_mul', hcW, ← move_mul', inv_mul_cancel, move_one']⟩
      refine ⟨h, ?_⟩
      intro γ
      apply Subtype.ext
      change spin W (ψ γ) =
        (b⁻¹ * c * a) * spin W (φ γ) * (b⁻¹ * c * a)⁻¹
      have he : c * (a * spin W (φ γ) * a⁻¹) =
          (b * spin W (ψ γ) * b⁻¹) * c := by
        rw [← ha' γ, ← hb' γ, hc γ]
      calc
        spin W (ψ γ) = b⁻¹ * ((b * spin W (ψ γ) * b⁻¹) * c) * c⁻¹ * b := by group
        _ = _ := by rw [← he]; group
