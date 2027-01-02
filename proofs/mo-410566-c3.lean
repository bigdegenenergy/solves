import OMAStatements.S_mo_410566_c3

namespace OMA.P_mo_410566_c3

open OMA.S_mo_410566_c3

variable {K : Type} [Field K] {n : ℕ}

section Decidable
variable [DecidableEq K]

private theorem findPivot_eq_none {v : Vec K n} {l : List (Fin n)}
    (h : findPivot v l = none) : ∀ i ∈ l, v i = 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [findPivot] at h
    split_ifs at h with ha
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact ih h i hi

private theorem findPivot_finRange_eq_none {v : Vec K n}
    (h : findPivot v (List.finRange n) = none) : v = 0 := by
  funext i
  exact findPivot_eq_none h i (List.mem_finRange i)

private theorem findPivot_eq_some {v : Vec K n} {l : List (Fin n)} {p : Fin n}
    (h : findPivot v l = some p) : v p ≠ 0 := by
  induction l with
  | nil => simp [findPivot] at h
  | cons a as ih =>
    simp only [findPivot] at h
    split_ifs at h with ha
    · exact ih h
    · injection h with hp
      subst hp
      exact ha

end Decidable

private theorem range_pow_succ_le (A : Vec K n →ₗ[K] Vec K n) (k : ℕ) :
    LinearMap.range (A ^ (k + 1)) ≤ LinearMap.range (A ^ k) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨A x, by rw [pow_succ, Module.End.mul_apply]⟩

private theorem range_pow_succ_eq_map (A : Vec K n →ₗ[K] Vec K n) (k : ℕ) :
    LinearMap.range (A ^ (k + 1)) = Submodule.map A (LinearMap.range (A ^ k)) := by
  rw [pow_succ', ← LinearMap.range_comp]
  rfl

private theorem range_pow_add_eq (A : Vec K n →ₗ[K] Vec K n) {m : ℕ}
    (hm : LinearMap.range (A ^ (m + 1)) = LinearMap.range (A ^ m)) :
    ∀ k : ℕ, LinearMap.range (A ^ (m + k)) = LinearMap.range (A ^ m)
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, range_pow_succ_eq_map, range_pow_add_eq A hm k,
      ← range_pow_succ_eq_map, hm]

private theorem exists_range_pow_eq (A : Vec K n →ₗ[K] Vec K n) :
    ∃ m ≤ n, LinearMap.range (A ^ (m + 1)) = LinearMap.range (A ^ m) := by
  by_contra h
  push Not at h
  have hdec : ∀ k ≤ n + 1, Module.finrank K (LinearMap.range (A ^ k)) + k ≤ n := by
    intro k
    induction k with
    | zero =>
      intro _
      have hle := Submodule.finrank_le (LinearMap.range (A ^ 0))
      simpa [Module.finrank_fin_fun] using hle
    | succ k ih =>
      intro hk
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hlt : LinearMap.range (A ^ (k + 1)) < LinearMap.range (A ^ k) :=
        lt_of_le_of_ne (range_pow_succ_le A k) (h k hkn)
      have hfr : Module.finrank K (LinearMap.range (A ^ (k + 1))) <
          Module.finrank K (LinearMap.range (A ^ k)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have ihk := ih (Nat.le_succ_of_le hkn)
      omega
  have hbad := hdec (n + 1) (le_refl _)
  omega

private theorem range_pow_n_succ (A : Vec K n →ₗ[K] Vec K n) :
    LinearMap.range (A ^ (n + 1)) = LinearMap.range (A ^ n) := by
  rcases exists_range_pow_eq A with ⟨m, hmn, hm⟩
  have h1 := range_pow_add_eq A hm (n - m)
  have h2 := range_pow_add_eq A hm (n - m + 1)
  have e1 : m + (n - m) = n := Nat.add_sub_of_le hmn
  have e2 : m + (n - m + 1) = n + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  exact h2.trans h1.symm

private theorem ker_inter_range_pow_n (A : Vec K n →ₗ[K] Vec K n)
    {x : Vec K n} (hx : A x = 0) (hr : x ∈ LinearMap.range (A ^ n)) : x = 0 := by
  let W : Submodule K (Vec K n) := LinearMap.range (A ^ n)
  have hinv : ∀ y ∈ W, A y ∈ W := by
    rintro y ⟨u, rfl⟩
    exact ⟨A u, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
  let Aw : W →ₗ[K] W := A.restrict hinv
  have hsurj : Function.Surjective Aw := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ LinearMap.range (A ^ (n + 1)) := by
      rwa [range_pow_n_succ A]
    rcases hy' with ⟨u, rfl⟩
    refine ⟨⟨(A ^ n) u, ⟨u, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change A ((A ^ n) u) = (A ^ (n + 1)) u
    rw [pow_succ', Module.End.mul_apply]
  have hinj : Function.Injective Aw := LinearMap.injective_iff_surjective.mpr hsurj
  have h0 : Aw ⟨x, hr⟩ = Aw 0 := by
    apply Subtype.ext
    simpa [Aw] using hx
  exact congrArg Subtype.val (hinj h0)

private theorem range_pow_n_ne_top_of_ker (A : Vec K n →ₗ[K] Vec K n)
    (h : ∃ y : Vec K n, y ≠ 0 ∧ A y = 0) : LinearMap.range (A ^ n) ≠ ⊤ := by
  intro htop
  rcases h with ⟨y, hne, hy⟩
  have hmem : y ∈ LinearMap.range (A ^ n) := by rw [htop]; trivial
  exact hne (ker_inter_range_pow_n A hy hmem)

private theorem krylovSubspace_le_range_pow_n (A : Vec K n →ₗ[K] Vec K n) {v₀ : Vec K n}
    (hv : v₀ ∈ LinearMap.range (A ^ n)) : krylovSubspace A v₀ ≤ LinearMap.range (A ^ n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  rcases hv with ⟨u, rfl⟩
  refine ⟨(A ^ (k : ℕ)) u, ?_⟩
  change (A ^ n) ((A ^ (k : ℕ)) u) = (A ^ (k : ℕ)) ((A ^ n) u)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, Nat.add_comm]

private noncomputable def evalPoly (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n)
    (p : Polynomial K) : Vec K n :=
  (Polynomial.aeval A p) v₀

private theorem evalPoly_zero (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) :
    evalPoly A v₀ 0 = 0 := by
  simp [evalPoly]

private theorem evalPoly_one (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) :
    evalPoly A v₀ 1 = v₀ := by
  simp [evalPoly]

private theorem evalPoly_C (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) (c : K) :
    evalPoly A v₀ (Polynomial.C c) = c • v₀ := by
  simp [evalPoly, Algebra.algebraMap_eq_smul_one]

private theorem evalPoly_X_pow (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) (k : ℕ) :
    evalPoly A v₀ (Polynomial.X ^ k) = (A ^ k) v₀ := by
  simp [evalPoly]

private theorem evalPoly_add (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n)
    (p q : Polynomial K) : evalPoly A v₀ (p + q) = evalPoly A v₀ p + evalPoly A v₀ q := by
  simp [evalPoly]

private theorem evalPoly_sub (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n)
    (p q : Polynomial K) : evalPoly A v₀ (p - q) = evalPoly A v₀ p - evalPoly A v₀ q := by
  simp [evalPoly]

private theorem evalPoly_smul (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n)
    (a : K) (p : Polynomial K) : evalPoly A v₀ (a • p) = a • evalPoly A v₀ p := by
  simp [evalPoly]

private theorem evalPoly_X_mul (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n)
    (p : Polynomial K) : evalPoly A v₀ (Polynomial.X * p) = A (evalPoly A v₀ p) := by
  simp [evalPoly, map_mul]

private theorem poly_eq_C_add_X_mul_divX (p : Polynomial K) :
    p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
  ext i
  cases i with
  | zero => simp
  | succ i => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]

private theorem divX_sub (p q : Polynomial K) : (p - q).divX = p.divX - q.divX := by
  ext i
  simp [Polynomial.coeff_divX]

private theorem divX_smul (a : K) (p : Polynomial K) : (a • p).divX = a • p.divX := by
  ext i
  simp [Polynomial.coeff_divX]

private theorem divX_X_pow_succ (k : ℕ) :
    (Polynomial.X ^ (k + 1) : Polynomial K).divX = Polynomial.X ^ k := by
  ext i
  simp [Polynomial.coeff_divX, Polynomial.coeff_X_pow]

private theorem evalPoly_decomp (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) (p : Polynomial K) :
    evalPoly A v₀ p = p.coeff 0 • v₀ + A (evalPoly A v₀ p.divX) := by
  conv_lhs => rw [poly_eq_C_add_X_mul_divX p]
  rw [evalPoly_add, evalPoly_C, evalPoly_X_mul]

private theorem evalPoly_mem_krylovSubspace (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n)
    (p : Polynomial K) (hp : ∀ i, p.coeff i ≠ 0 → i < n) :
    evalPoly A v₀ p ∈ krylovSubspace A v₀ := by
  rw [p.as_sum_support_C_mul_X_pow]
  simp only [evalPoly, map_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  have hne : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hin : i < n := hp i hne
  have heq : (Polynomial.aeval A (Polynomial.C (p.coeff i) * Polynomial.X ^ i)) v₀ =
      p.coeff i • (A ^ (⟨i, hin⟩ : Fin n).val) v₀ := by
    simp [map_mul, Algebra.algebraMap_eq_smul_one]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hin⟩, rfl⟩)

private theorem evalPoly_eq_sum_fin (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n)
    (k : ℕ) (p : Polynomial K) (hp : ∀ i, k ≤ i → p.coeff i = 0) :
    evalPoly A v₀ p = ∑ i : Fin k, p.coeff i.val • (A ^ i.val) v₀ := by
  have hsub : p.support ⊆ Finset.range k := by
    intro i hi
    rw [Finset.mem_range]
    by_contra hge
    exact (Polynomial.mem_support_iff.mp hi) (hp i (Nat.le_of_not_lt hge))
  have hsum : p = ∑ i ∈ Finset.range k, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    apply Finset.sum_subset hsub
    intro i _ hi
    have h0 : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
    simp [h0]
  conv_lhs => rw [hsum]
  simp only [evalPoly, map_sum, LinearMap.sum_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (Polynomial.aeval A (Polynomial.C (p.coeff i) * Polynomial.X ^ i)) v₀)]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_mul, Algebra.algebraMap_eq_smul_one]

private inductive BasisInv (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) :
    List (Fin n × Vec K n × K × Vec K n) → Prop
  | nil : BasisInv A v₀ []
  | cons {p : Fin n} {w : Vec K n} {c : K} {zb : Vec K n}
      {rest : List (Fin n × Vec K n × K × Vec K n)} :
      BasisInv A v₀ rest →
      w p = 1 →
      (∀ e ∈ rest, w e.1 = 0) →
      (∃ q : Polynomial K,
        (∀ i, rest.length < i → q.coeff i = 0) ∧
        q.coeff rest.length ≠ 0 ∧
        w = evalPoly A v₀ q ∧
        c = q.coeff 0 ∧
        zb = evalPoly A v₀ q.divX) →
      BasisInv A v₀ ((p, w, c, zb) :: rest)

private def basisSpan (basis : List (Fin n × Vec K n × K × Vec K n)) : Submodule K (Vec K n) :=
  Submodule.span K {w : Vec K n | ∃ e ∈ basis, e.2.1 = w}

private theorem span_eq_zero_of_pivots_zero {A : Vec K n →ₗ[K] Vec K n} {v₀ : Vec K n}
    {basis : List (Fin n × Vec K n × K × Vec K n)} (hb : BasisInv A v₀ basis) :
    ∀ u ∈ basisSpan basis, (∀ e ∈ basis, u e.1 = 0) → u = 0 := by
  induction hb with
  | nil =>
    intro u hu _
    simpa [basisSpan] using hu
  | @cons p w c zb rest hrest hwp hzero _ ih =>
    intro u hu hupiv
    have hset : {x : Vec K n | ∃ e ∈ (p, w, c, zb) :: rest, e.2.1 = x} =
        insert w {x : Vec K n | ∃ e ∈ rest, e.2.1 = x} := by
      ext x
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
      constructor
      · rintro ⟨e, rfl | he, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, he, rfl⟩
      · rintro (h | ⟨e, he, rfl⟩)
        · exact ⟨(p, w, c, zb), Or.inl rfl, h.symm⟩
        · exact ⟨e, Or.inr he, rfl⟩
    rw [basisSpan, hset, Submodule.mem_span_insert] at hu
    rcases hu with ⟨a, u', hu', rfl⟩
    have hu'_piv : ∀ e ∈ rest, u' e.1 = 0 := by
      intro e he
      have h1 : (a • w + u') e.1 = 0 := hupiv e (List.mem_cons_of_mem _ he)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzero e he, mul_zero, zero_add] at h1
      exact h1
    have hu'0 : u' = 0 := ih u' hu' hu'_piv
    subst hu'0
    have h2 : (a • w + 0) p = 0 := hupiv (p, w, c, zb) (List.mem_cons_self ..)
    simp only [add_zero, Pi.smul_apply, smul_eq_mul, hwp, mul_one] at h2
    simp [h2]

private theorem basisSpan_finrank {A : Vec K n →ₗ[K] Vec K n} {v₀ : Vec K n}
    {basis : List (Fin n × Vec K n × K × Vec K n)} (hb : BasisInv A v₀ basis) :
    Module.finrank K (basisSpan basis) = basis.length := by
  induction hb with
  | nil =>
    have hempty : ({w : Vec K n | ∃ e ∈ ([] : List (Fin n × Vec K n × K × Vec K n)), e.2.1 = w}) = ∅ := by
      ext x; simp
    rw [basisSpan, hempty, Submodule.span_empty, finrank_bot]
    rfl
  | @cons p w c zb rest hrest hwp hzero _ ih =>
    have hnotmem : w ∉ basisSpan rest := by
      intro hmem
      have hw0 := span_eq_zero_of_pivots_zero hrest w hmem hzero
      have : (0 : Vec K n) p = 1 := by rw [← hw0]; exact hwp
      simp at this
    have hset : basisSpan ((p, w, c, zb) :: rest) = (K ∙ w) ⊔ basisSpan rest := by
      have hset' : {x : Vec K n | ∃ e ∈ (p, w, c, zb) :: rest, e.2.1 = x} =
          insert w {x : Vec K n | ∃ e ∈ rest, e.2.1 = x} := by
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
        constructor
        · rintro ⟨e, rfl | he, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨e, he, rfl⟩
        · rintro (h | ⟨e, he, rfl⟩)
          · exact ⟨(p, w, c, zb), Or.inl rfl, h.symm⟩
          · exact ⟨e, Or.inr he, rfl⟩
      rw [basisSpan, hset', Submodule.span_insert, basisSpan]
    have hdisj : Disjoint (K ∙ w) (basisSpan rest) := by
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rw [Submodule.mem_span_singleton] at hx1
      rcases hx1 with ⟨a, rfl⟩
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        have : w ∈ basisSpan rest := by
          have := Submodule.smul_mem (basisSpan rest) a⁻¹ hx2
          simpa [smul_smul, inv_mul_cancel₀ ha] using this
        exact hnotmem this
    have hwne : w ≠ 0 := by
      intro h0
      have : (0 : Vec K n) p = 1 := by rw [← h0]; exact hwp
      simp at this
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ w) (basisSpan rest)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hwne, ih] at hdim
    rw [hset, List.length_cons]
    omega

private theorem pivots_nodup {A : Vec K n →ₗ[K] Vec K n} {v₀ : Vec K n}
    {basis : List (Fin n × Vec K n × K × Vec K n)} (hb : BasisInv A v₀ basis) :
    (basis.map Prod.fst).Nodup := by
  induction hb with
  | nil => simp
  | @cons p w c zb rest hrest hwp hzero _ ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e, he, hep⟩
    have h1 := hzero e he
    rw [hep, hwp] at h1
    exact one_ne_zero h1

private theorem all_coords_are_pivots {A : Vec K n →ₗ[K] Vec K n} {v₀ : Vec K n}
    {basis : List (Fin n × Vec K n × K × Vec K n)} (hb : BasisInv A v₀ basis)
    (hlen : basis.length = n) : ∀ i : Fin n, ∃ e ∈ basis, e.1 = i := by
  have hnodup := pivots_nodup hb
  have hcard : (basis.map Prod.fst).toFinset.card = Fintype.card (Fin n) := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen, Fintype.card_fin]
  have huniv : (basis.map Prod.fst).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  intro i
  have hi : i ∈ (basis.map Prod.fst).toFinset := by rw [huniv]; exact Finset.mem_univ i
  rw [List.mem_toFinset, List.mem_map] at hi
  exact hi

private theorem evalPoly_eq_zero_imp {A : Vec K n →ₗ[K] Vec K n} {v₀ : Vec K n}
    {basis : List (Fin n × Vec K n × K × Vec K n)} (hb : BasisInv A v₀ basis)
    (f : Polynomial K) (hdeg : ∀ i, basis.length ≤ i → f.coeff i = 0)
    (h0 : evalPoly A v₀ f = 0) : f = 0 := by
  let k := basis.length
  let T : (Fin k → K) →ₗ[K] Vec K n :=
    { toFun := fun c => ∑ i : Fin k, c i • (A ^ i.val) v₀
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hspan_le : basisSpan basis ≤ LinearMap.range T := by
    have hmem_all : ∀ {bs : List (Fin n × Vec K n × K × Vec K n)}, BasisInv A v₀ bs →
        bs.length ≤ k → ∀ e ∈ bs, e.2.1 ∈ LinearMap.range T := by
      intro bs hbs
      induction hbs with
      | nil => intro _ e he; simp at he
      | @cons p w c zb rest hrest _ _ hpoly ih =>
        intro hlen e he
        rcases List.mem_cons.mp he with rfl | he
        · rcases hpoly with ⟨q, hqdeg, _, rfl, _, _⟩
          have hqk : ∀ i, k ≤ i → q.coeff i = 0 := fun i hi =>
            hqdeg i (by simp only [List.length_cons] at hlen; omega)
          refine ⟨fun i : Fin k => q.coeff i.val, ?_⟩
          exact (evalPoly_eq_sum_fin A v₀ k q hqk).symm
        · exact ih (by simp only [List.length_cons] at hlen; omega) e he
    apply Submodule.span_le.mpr
    rintro w ⟨e, he, rfl⟩
    exact hmem_all hb (le_refl _) e he
  have hfr_ge : k ≤ Module.finrank K (LinearMap.range T) := by
    have h1 := basisSpan_finrank hb
    have h2 := Submodule.finrank_mono hspan_le
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fin_fun] at hrn
  have hker0 : Module.finrank K (LinearMap.ker T) = 0 := by omega
  have hker_bot : LinearMap.ker T = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hT0 : T (fun i : Fin k => f.coeff i.val) = 0 := by
    change ∑ i : Fin k, f.coeff i.val • (A ^ i.val) v₀ = 0
    rw [← evalPoly_eq_sum_fin A v₀ k f hdeg]
    exact h0
  have hc0 : (fun i : Fin k => f.coeff i.val) = 0 := by
    have hmem : (fun i : Fin k => f.coeff i.val) ∈ LinearMap.ker T := hT0
    rw [hker_bot] at hmem
    exact hmem
  ext i
  by_cases hi : i < k
  · exact congrFun hc0 ⟨i, hi⟩
  · exact hdeg i (Nat.le_of_not_lt hi)

private theorem reduce_spec {A : Vec K n →ₗ[K] Vec K n} {v₀ : Vec K n}
    {basis : List (Fin n × Vec K n × K × Vec K n)} (hb : BasisInv A v₀ basis)
    (q₀ : Polynomial K) :
    ∃ q : Polynomial K,
      reduce (evalPoly A v₀ q₀, q₀.coeff 0, evalPoly A v₀ q₀.divX) basis =
        (evalPoly A v₀ q, q.coeff 0, evalPoly A v₀ q.divX) ∧
      (∀ e ∈ basis, evalPoly A v₀ q e.1 = 0) ∧
      (∀ i, basis.length ≤ i → q.coeff i = q₀.coeff i) := by
  induction hb with
  | nil =>
    exact ⟨q₀, rfl, by simp, fun _ _ => rfl⟩
  | @cons p w c zb rest hrest hwp hzero hpoly ih =>
    rcases ih with ⟨q₁, hred, hpiv₁, hcoeff₁⟩
    rcases hpoly with ⟨qb, hqbdeg, _, rfl, rfl, rfl⟩
    let a := evalPoly A v₀ q₁ p
    let q := q₁ - a • qb
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [reduce, hred]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [q, a, evalPoly_sub, evalPoly_smul]
      · simp only [q, a, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
      · simp only [q, a, divX_sub, divX_smul, evalPoly_sub, evalPoly_smul]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [evalPoly_sub, evalPoly_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwp, mul_one, a, sub_self]
      · rw [evalPoly_sub, evalPoly_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpiv₁ e he, hzero e he,
          mul_zero, sub_self]
    · intro i hi
      simp only [List.length_cons] at hi
      have hqbi : qb.coeff i = 0 := hqbdeg i (by omega)
      have hq1i : q₁.coeff i = q₀.coeff i := hcoeff₁ i (by omega)
      simp [q, hqbi, hq1i]

private theorem poly_annihilate_range_pow (A : Vec K n →ₗ[K] Vec K n) {v₀ : Vec K n}
    (q : Polynomial K) (h0 : evalPoly A v₀ q = 0) (hc : q.coeff 0 ≠ 0) :
    ∀ m : ℕ, v₀ ∈ LinearMap.range (A ^ m) := by
  let g : Polynomial K := -(q.coeff 0)⁻¹ • q.divX
  have hstep : (Polynomial.aeval A (Polynomial.X * g)) v₀ = v₀ := by
    have hid : Polynomial.C (q.coeff 0) + Polynomial.X * q.divX = q :=
      (poly_eq_C_add_X_mul_divX q).symm
    have hmul : Polynomial.X * g = 1 - (q.coeff 0)⁻¹ • q := by
      have h1 : Polynomial.X * q.divX = q - Polynomial.C (q.coeff 0) :=
        eq_sub_of_add_eq' hid
      calc Polynomial.X * g
          = -(q.coeff 0)⁻¹ • (Polynomial.X * q.divX) := by simp [g]
        _ = -(q.coeff 0)⁻¹ • (q - Polynomial.C (q.coeff 0)) := by rw [h1]
        _ = (q.coeff 0)⁻¹ • Polynomial.C (q.coeff 0) - (q.coeff 0)⁻¹ • q := by
            rw [neg_smul, smul_sub, neg_sub]
        _ = 1 - (q.coeff 0)⁻¹ • q := by
            rw [Polynomial.smul_C, smul_eq_mul, inv_mul_cancel₀ hc, map_one]
    rw [hmul, map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply, map_smul,
      LinearMap.smul_apply]
    change v₀ - (q.coeff 0)⁻¹ • evalPoly A v₀ q = v₀
    rw [h0, smul_zero, sub_zero]
  have hpow : ∀ m : ℕ, (A ^ m) ((Polynomial.aeval A (g ^ m)) v₀) = v₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : (A ^ (m + 1)) ((Polynomial.aeval A (g ^ (m + 1))) v₀) =
          (A ^ m) ((Polynomial.aeval A (g ^ m)) ((Polynomial.aeval A (Polynomial.X * g)) v₀)) := by
        have h1 : Polynomial.aeval A (Polynomial.X ^ (m + 1) * g ^ (m + 1)) =
            Polynomial.aeval A (Polynomial.X ^ m * g ^ m) * Polynomial.aeval A (Polynomial.X * g) := by
          rw [← map_mul]
          congr 1
          ring
        have h2 : (A ^ (m + 1)) ((Polynomial.aeval A (g ^ (m + 1))) v₀) =
            (Polynomial.aeval A (Polynomial.X ^ (m + 1) * g ^ (m + 1))) v₀ := by
          simp [map_mul]
        have h3 : (A ^ m) ((Polynomial.aeval A (g ^ m)) ((Polynomial.aeval A (Polynomial.X * g)) v₀)) =
            (Polynomial.aeval A (Polynomial.X ^ m * g ^ m) * Polynomial.aeval A (Polynomial.X * g)) v₀ := by
          simp [map_mul]
        rw [h2, h1, h3]
      rw [heq, hstep, ih]
  intro m
  exact ⟨(Polynomial.aeval A (g ^ m)) v₀, hpow m⟩

section Decidable2
variable [DecidableEq K]

private theorem finish_spec {A : Vec K n →ₗ[K] Vec K n} {v₀ : Vec K n}
    {basis : List (Fin n × Vec K n × K × Vec K n)} (hb : BasisInv A v₀ basis)
    (hk1 : 1 ≤ basis.length) (hkn : basis.length ≤ n)
    (q : Polynomial K)
    (hcoeff : ∀ i, basis.length ≤ i → q.coeff i = (Polynomial.X ^ basis.length).coeff i)
    (hr0 : evalPoly A v₀ q = 0) :
    let x := if q.coeff 0 = 0 then evalPoly A v₀ q.divX else 0
    A x = 0 ∧
    x ∈ krylovSubspace A v₀ ∧
    (x ≠ 0 ↔ v₀ ∉ LinearMap.range (A ^ n)) := by
  have hdivdeg : ∀ i, basis.length ≤ i → q.divX.coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_divX, hcoeff (i + 1) (by omega), Polynomial.coeff_X_pow]
    exact if_neg (by omega)
  have hdivne : q.divX ≠ 0 := by
    intro h0
    have h1 : q.divX.coeff (basis.length - 1) = 0 := by rw [h0]; simp
    rw [Polynomial.coeff_divX, Nat.sub_add_cancel hk1, hcoeff basis.length (le_refl _),
      Polynomial.coeff_X_pow, if_pos rfl] at h1
    exact one_ne_zero h1
  have hz_ne : evalPoly A v₀ q.divX ≠ 0 := by
    intro hz0
    exact hdivne (evalPoly_eq_zero_imp hb q.divX hdivdeg hz0)
  have hz_mem : evalPoly A v₀ q.divX ∈ krylovSubspace A v₀ := by
    apply evalPoly_mem_krylovSubspace
    intro i hi
    by_contra hge
    exact hi (hdivdeg i (by omega))
  by_cases hc : q.coeff 0 = 0
  · simp only [if_pos hc]
    have hAz : A (evalPoly A v₀ q.divX) = 0 := by
      have hd := evalPoly_decomp A v₀ q
      rw [hr0, hc, zero_smul, zero_add] at hd
      exact hd.symm
    refine ⟨hAz, hz_mem, ⟨fun _ hmem => ?_, fun _ => hz_ne⟩⟩
    have hz_rng : evalPoly A v₀ q.divX ∈ LinearMap.range (A ^ n) :=
      krylovSubspace_le_range_pow_n A hmem hz_mem
    exact hz_ne (ker_inter_range_pow_n A hAz hz_rng)
  · simp only [if_neg hc]
    refine ⟨map_zero A, Submodule.zero_mem _, ⟨fun h => (h rfl).elim, fun hnot => ?_⟩⟩
    exact (hnot (poly_annihilate_range_pow A q hr0 hc n)).elim

private theorem krylovLoop_spec (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) :
    ∀ (fuel : ℕ) (prev curr : Vec K n) (basis : List (Fin n × Vec K n × K × Vec K n)),
      BasisInv A v₀ basis →
      1 ≤ basis.length →
      fuel + basis.length = n →
      prev = (A ^ (basis.length - 1)) v₀ →
      curr = (A ^ basis.length) v₀ →
      let x := krylovLoop (fun v => A v) fuel prev curr basis
      A x = 0 ∧
      x ∈ krylovSubspace A v₀ ∧
      (x ≠ 0 ↔ v₀ ∉ LinearMap.range (A ^ n)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev curr basis hb hk1 hsum hprev hcurr
    have hlen : basis.length = n := by omega
    have hq0_eval : evalPoly A v₀ (Polynomial.X ^ basis.length) = curr := by
      rw [evalPoly_X_pow, hcurr]
    have hq0_c0 : (Polynomial.X ^ basis.length : Polynomial K).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow]
      exact if_neg (by omega)
    have hq0_div : evalPoly A v₀ (Polynomial.X ^ basis.length : Polynomial K).divX = prev := by
      have heq : basis.length = (basis.length - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      rw [heq, divX_X_pow_succ, evalPoly_X_pow, hprev]
    rcases reduce_spec hb (Polynomial.X ^ basis.length) with ⟨q, hred, hpiv, hcoeff⟩
    rw [hq0_eval, hq0_c0, hq0_div] at hred
    have hr0 : evalPoly A v₀ q = 0 := by
      funext i
      rcases all_coords_are_pivots hb hlen i with ⟨e, he, rfl⟩
      exact hpiv e he
    simpa only [krylovLoop, hred] using finish_spec hb hk1 (le_of_eq hlen) q hcoeff hr0
  | succ fuel ih =>
    intro prev curr basis hb hk1 hsum hprev hcurr
    have hq0_eval : evalPoly A v₀ (Polynomial.X ^ basis.length) = curr := by
      rw [evalPoly_X_pow, hcurr]
    have hq0_c0 : (Polynomial.X ^ basis.length : Polynomial K).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow]
      exact if_neg (by omega)
    have hq0_div : evalPoly A v₀ (Polynomial.X ^ basis.length : Polynomial K).divX = prev := by
      have heq : basis.length = (basis.length - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      rw [heq, divX_X_pow_succ, evalPoly_X_pow, hprev]
    rcases reduce_spec hb (Polynomial.X ^ basis.length) with ⟨q, hred, hpiv, hcoeff⟩
    rw [hq0_eval, hq0_c0, hq0_div] at hred
    simp only [krylovLoop, hred]
    cases hfp : findPivot (evalPoly A v₀ q) (List.finRange n) with
    | none =>
      have hr0 : evalPoly A v₀ q = 0 := findPivot_finRange_eq_none hfp
      exact finish_spec hb hk1 (by omega) q hcoeff hr0
    | some p =>
      have hrp : evalPoly A v₀ q p ≠ 0 := findPivot_eq_some hfp
      let s := (evalPoly A v₀ q p)⁻¹
      have hs : s ≠ 0 := inv_ne_zero hrp
      have hb' : BasisInv A v₀
          ((p, s • evalPoly A v₀ q, s * q.coeff 0, s • evalPoly A v₀ q.divX) :: basis) := by
        refine BasisInv.cons hb ?_ ?_ ⟨s • q, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s, inv_mul_cancel₀ hrp]
        · intro e he
          simp [hpiv e he]
        · intro i hi
          rw [Polynomial.coeff_smul, smul_eq_mul, hcoeff i (by omega), Polynomial.coeff_X_pow,
            if_neg (by omega), mul_zero]
        · rw [Polynomial.coeff_smul, smul_eq_mul, hcoeff basis.length (le_refl _),
            Polynomial.coeff_X_pow, if_pos rfl, mul_one]
          exact hs
        · rw [evalPoly_smul]
        · simp
        · rw [divX_smul, evalPoly_smul]
      have hcurr' : A curr = (A ^ (basis.length + 1)) v₀ := by
        rw [hcurr, pow_succ', Module.End.mul_apply]
      exact ih curr (A curr) _ hb' (by simp) (by simp; omega)
        (by simp [hcurr]) (by simp [hcurr'])

private theorem krylovNull_spec (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) :
    let x := krylovNull (fun v => A v) v₀
    A x = 0 ∧
    x ∈ krylovSubspace A v₀ ∧
    (x ≠ 0 ↔ ∃ y ∈ krylovSubspace A v₀, y ≠ 0 ∧ A y = 0) ∧
    (x ≠ 0 ↔ v₀ ∉ LinearMap.range (A ^ n)) := by
  have hcore :
      let x := krylovNull (fun v => A v) v₀
      A x = 0 ∧
      x ∈ krylovSubspace A v₀ ∧
      (x ≠ 0 ↔ v₀ ∉ LinearMap.range (A ^ n)) := by
    simp only [krylovNull]
    cases hfp : findPivot v₀ (List.finRange n) with
    | none =>
      have hv0 : v₀ = 0 := findPivot_finRange_eq_none hfp
      refine ⟨map_zero A, Submodule.zero_mem _, ⟨fun h => (h rfl).elim, fun hnot => ?_⟩⟩
      exact (hnot (by rw [hv0]; exact Submodule.zero_mem _)).elim
    | some p =>
      have hvp : v₀ p ≠ 0 := findPivot_eq_some hfp
      have hn1 : 1 ≤ n := by
        have hp : p.val < n := p.isLt
        omega
      let s := (v₀ p)⁻¹
      have hs : s ≠ 0 := inv_ne_zero hvp
      have hb1 : BasisInv A v₀ [(p, s • v₀, s, 0)] := by
        refine BasisInv.cons BasisInv.nil ?_ (by simp) ⟨Polynomial.C s, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s, inv_mul_cancel₀ hvp]
        · intro i hi
          simp only [List.length_nil] at hi
          exact Polynomial.coeff_C_of_ne_zero (by omega)
        · simpa using hs
        · rw [evalPoly_C]
        · simp
        · rw [Polynomial.divX_C, evalPoly_zero]
      exact krylovLoop_spec A v₀ (n - 1) v₀ (A v₀) [(p, s • v₀, s, 0)]
        hb1 (by simp) (by simp; omega) (by simp) (by simp)
  rcases hcore with ⟨hAx, hxK, hxR⟩
  refine ⟨hAx, hxK, ⟨fun hne => ⟨_, hxK, hne, hAx⟩, ?_⟩, hxR⟩
  rintro ⟨y, hyK, hyne, hAy⟩
  rw [hxR]
  intro hv0
  exact hyne (ker_inter_range_pow_n A hAy (krylovSubspace_le_range_pow_n A hv0 hyK))

private theorem krylovSolveSeeds_aux (A : Vec K n →ₗ[K] Vec K n) :
    ∀ seeds : List (Vec K n),
      let x := krylovSolveSeeds (fun v => A v) seeds
      A x = 0 ∧
      (x ≠ 0 → ∃ v ∈ seeds, x ∈ krylovSubspace A v) ∧
      (x = 0 → ∀ v ∈ seeds, v ∈ LinearMap.range (A ^ n))
  | [] => ⟨map_zero A, fun h => (h rfl).elim, by simp⟩
  | v :: vs => by
    have hv := krylovNull_spec A v
    have ih := krylovSolveSeeds_aux A vs
    simp only [krylovSolveSeeds]
    split_ifs with h0
    · refine ⟨ih.1, ?_, ?_⟩
      · intro hne
        rcases ih.2.1 hne with ⟨w, hw, hx⟩
        exact ⟨w, List.mem_cons_of_mem v hw, hx⟩
      · intro hres w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · by_contra hnot
          exact (hv.2.2.2.mpr hnot) h0
        · exact ih.2.2 hres w hw
    · refine ⟨hv.1, fun _ => ⟨v, List.mem_cons_self .., hv.2.1⟩, fun h => (h0 h).elim⟩

private theorem krylovSolveSeeds_spec (A : Vec K n →ₗ[K] Vec K n) (seeds : List (Vec K n))
    (hspan : Submodule.span K {v : Vec K n | v ∈ seeds} = ⊤) :
    let x := krylovSolveSeeds (fun v => A v) seeds
    A x = 0 ∧
    (x ≠ 0 ↔ ∃ y : Vec K n, y ≠ 0 ∧ A y = 0) ∧
    (x ≠ 0 → ∃ v ∈ seeds, x ∈ krylovSubspace A v) := by
  have haux := krylovSolveSeeds_aux A seeds
  refine ⟨haux.1, ⟨fun hne => ⟨_, hne, haux.1⟩, ?_⟩, haux.2.1⟩
  intro hex h0
  have hsub : {v : Vec K n | v ∈ seeds} ⊆ (LinearMap.range (A ^ n) : Set (Vec K n)) :=
    fun v hv => haux.2.2 h0 v hv
  have htop : LinearMap.range (A ^ n) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hspan]
    exact Submodule.span_le.mpr hsub
  exact range_pow_n_ne_top_of_ker A hex htop

end Decidable2

private theorem stdBasis_span_top :
    Submodule.span K
      {v : Vec K n | v ∈ (List.finRange n).map fun i => (Pi.single i (1 : K) : Vec K n)} = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hx : x = ∑ i : Fin n, x i • (Pi.single i (1 : K) : Vec K n) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

end OMA.P_mo_410566_c3

theorem OMA.solution : type_of% @OMA.S_mo_410566_c3.main := by
  intro K inst dec n A
  refine ⟨fun v₀ => OMA.P_mo_410566_c3.krylovNull_spec A v₀,
    fun h => OMA.P_mo_410566_c3.range_pow_n_ne_top_of_ker A h,
    fun seeds hspan => OMA.P_mo_410566_c3.krylovSolveSeeds_spec A seeds hspan, ?_⟩
  have hs := OMA.P_mo_410566_c3.krylovSolveSeeds_spec A
    ((List.finRange n).map fun i => (Pi.single i (1 : K) : OMA.S_mo_410566_c3.Vec K n))
    OMA.P_mo_410566_c3.stdBasis_span_top
  exact ⟨hs.1, hs.2.1⟩
