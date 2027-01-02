import OMAStatements.S_mo_352099_c2

open OMA.S_mo_352099_c2
open scoped BigOperators

namespace OMA.P_mo_352099_c2

lemma distSq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0)^2 + (u 1 - v 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma finiteRel {n : ℕ} (o : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    (relDistances o r).Finite := by
  refine (Set.finite_range (fun p : Fin n × Fin n => dist (o p.1) (o p.2) /
    (r p.1 + r p.2))).subset ?_
  rintro t ⟨i, j, _, rfl⟩
  exact ⟨(i, j), rfl⟩

lemma minAttained (n : ℕ) : ∃ (o : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ),
    Function.Injective o ∧ (∀ i, 0 < r i) ∧ (relDistances o r).ncard = minRel n := by
  let S : Set ℕ := {k | ∃ (o : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ),
    Function.Injective o ∧ (∀ i, 0 < r i) ∧ (relDistances o r).ncard = k}
  change sInf S ∈ S
  apply Nat.sInf_mem
  let o (i : Fin n) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(i.val : ℝ), 0]
  refine ⟨_, o, fun _ => 1, ?_, fun _ => zero_lt_one, rfl⟩
  intro i j h
  apply Fin.ext
  have h' := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  exact_mod_cast (show (i.val : ℝ) = j.val from h')

lemma singletonBound {n : ℕ} (o : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) {t : ℝ} (ht : 0 < t)
    (h : ∀ i j, i ≠ j → dist (o i) (o j) = t * (r i + r j)) : n ≤ 4 := by
  classical
  let v (i : Fin n) : Fin 4 → ℝ := ![1, o i 0, o i 1, r i]
  suffices LinearIndependent ℝ v by simpa [Module.finrank_pi] using this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hv (k : Fin 4) : ∑ i, c i * v i k = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
      congrFun hc k
  have h0 : ∑ i, c i = 0 := by simpa [v] using hv 0
  have h1 : ∑ i, c i * o i 0 = 0 := by simpa [v] using hv 1
  have h2 : ∑ i, c i * o i 1 = 0 := by simpa [v] using hv 2
  have h3 : ∑ i, c i * r i = 0 := by simpa [v] using hv 3
  let q (i : Fin n) := (o i 0)^2 + (o i 1)^2 - t^2 * (r i)^2
  let B (i : Fin n) := 4 * t^2 * (r i)^2
  have hB (i : Fin n) : 0 < B i := by
    have hi := hr i
    dsimp [B]
    positivity
  have hd (i k : Fin n) :
      q i + q k - (2 * o k 0) * o i 0 - (2 * o k 1) * o i 1 -
        (2 * t^2 * r k) * r i = if i = k then -B k else 0 := by
    split_ifs with he
    · subst i
      dsimp [q, B]
      ring
    · have hh := distSq (o i) (o k)
      rw [h i k he] at hh
      dsimp [q]
      linear_combination -hh
  have hA (k : Fin n) : ∑ i, c i * q i = -(B k * c k) := calc
    _ = ∑ i, c i * (q i + q k - (2 * o k 0) * o i 0 -
        (2 * o k 1) * o i 1 - (2 * t^2 * r k) * r i) := by
      conv_rhs =>
        arg 2
        ext i
        rw [show c i * (q i + q k - (2 * o k 0) * o i 0 -
          (2 * o k 1) * o i 1 - (2 * t^2 * r k) * r i) =
          c i * q i + c i * q k - (c i * o i 0) * (2 * o k 0) -
          (c i * o i 1) * (2 * o k 1) - (c i * r i) * (2 * t^2 * r k) by ring]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        h0, h1, h2, h3, zero_mul, add_zero, sub_zero]
    _ = _ := by
      simp_rw [hd, mul_ite, mul_zero]
      simp [mul_comm]
  have hz : ∑ i, B i * (c i)^2 = 0 := calc
    _ = ∑ i, c i * -(∑ k, c k * q k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hA i, neg_neg]
      ring
    _ = 0 := by rw [← Finset.sum_mul, h0, zero_mul]
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hB i).le (sq_nonneg (c i)))).mp hz
      j (Finset.mem_univ j)
  by_contra hne
  exact (pow_ne_zero 2 hne) ((mul_eq_zero.mp hj).resolve_left (hB j).ne')

set_option maxHeartbeats 800000 in
lemma fourCircles : ∃ (o : Fin 4 → EuclideanSpace ℝ (Fin 2)) (r : Fin 4 → ℝ),
    (∀ i, 0 < r i) ∧ ∀ i j, i ≠ j → dist (o i) (o j) = r i + r j := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have h2 : s < 2 := by nlinarith
  let o (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (![![0, 2], ![s, -1], ![-s, -1], ![0, 0]] i)
  let r : Fin 4 → ℝ := ![s, s, s, 2 - s]
  have hr (i : Fin 4) : 0 < r i := by fin_cases i <;> simp [r] <;> linarith
  refine ⟨o, r, hr, fun i j hij => ?_⟩
  apply (sq_eq_sq₀ dist_nonneg (add_pos (hr i) (hr j)).le).mp
  rw [distSq]
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  all_goals
    simp only [o, r, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_zero',
      Matrix.cons_val_succ', Matrix.cons_val_one] <;> ring_nf <;> nlinarith only [hs]

lemma expCard (m : ℕ) :
    ∃ (_ : Fintype {e : Fin 3 →₀ ℕ // e.sum (fun _ a => a) ≤ m}),
      Nat.card {e : Fin 3 →₀ ℕ // e.sum (fun _ a => a) ≤ m} ≤ (m + 3).choose 3 := by
  classical
  let E := {e : Fin 3 →₀ ℕ // e.sum (fun _ a => a) ≤ m}
  let f (e : E) : {p : Option (Fin 3) → ℕ // ∑ i, p i = m} :=
    ⟨fun i => i.elim (m - e.val.sum (fun _ a => a)) e.val, by
      rw [Fintype.sum_option]
      change m - e.val.sum (fun _ a => a) + (∑ i, e.val i) = m
      rw [← Finsupp.sum_fintype e.val (fun _ a => a) (fun _ => rfl)]
      exact Nat.sub_add_cancel e.property⟩
  let g : E → Sym (Option (Fin 3)) m := (Sym.equivNatSumOfFintype _ _).symm ∘ f
  have hg : Function.Injective g := by
    intro e d h
    have h' : f e = f d := (Sym.equivNatSumOfFintype _ _).symm.injective h
    apply Subtype.ext
    ext i
    exact congrFun (congrArg Subtype.val h') (some i)
  letI : Finite E := Finite.of_injective g hg
  letI : Fintype E := Fintype.ofFinite E
  refine ⟨inferInstanceAs (Fintype E), ?_⟩
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective g hg).trans_eq ?_
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
  simpa [show 3 + 1 + m - 1 = m + 3 by omega] using
    (Nat.choose_symm_of_eq_add (n := m + 3) (a := m) (b := 3) rfl)

open MvPolynomial

set_option maxHeartbeats 800000 in
lemma generalBound {n : ℕ} (o : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ)
    (ho : Function.Injective o) (hr : ∀ i, 0 < r i) :
    n ≤ (2 * (relDistances o r).ncard + 3).choose 3 := by
  classical
  let S := (finiteRel o r).toFinset
  let m := 2 * (relDistances o r).ncard
  let E : Set (Fin 3 →₀ ℕ) := {e | e.sum (fun _ a => a) ≤ m}
  obtain ⟨inst, hcard⟩ := expCard m
  letI : Fintype E := inst
  let b := basisRestrictSupport (R := ℝ) E
  haveI : Module.Finite ℝ (restrictSupport ℝ E) := Module.Finite.of_basis b
  let F (i : Fin n) (t : ℝ) : MvPolynomial (Fin 3) ℝ :=
    (X 0 - C (o i 0))^2 + (X 1 - C (o i 1))^2 - C (t^2) * (X 2 + C (r i))^2
  let P (i : Fin n) := ∏ t ∈ S, F i t
  have hdeg (i : Fin n) (t : ℝ) : (F i t).totalDegree ≤ 2 := by
    have hs (j : Fin 3) (a : ℝ) : ((X j - C a)^2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
      (totalDegree_pow ..).trans (by
        have h := totalDegree_sub_C_le (X j : MvPolynomial (Fin 3) ℝ) a
        rw [totalDegree_X] at h
        omega)
    have ha : ((X 2 + C (r i))^2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
      (totalDegree_pow ..).trans (by
        have h := totalDegree_add (X 2 : MvPolynomial (Fin 3) ℝ) (C (r i))
        simp only [totalDegree_X, totalDegree_C, Nat.max_zero] at h
        omega)
    exact (totalDegree_sub ..).trans (max_le
      ((totalDegree_add ..).trans (max_le (hs 0 _) (hs 1 _)))
      ((totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using ha)))
  have hS : S.card = (relDistances o r).ncard := by
    exact (Set.ncard_eq_toFinset_card _ (finiteRel o r)).symm
  let p (i : Fin n) : restrictSupport ℝ E := ⟨P i, by
    rw [mem_restrictSupport_iff]
    intro e he
    exact (le_totalDegree he).trans ((totalDegree_finsetProd S _).trans (by
      simpa [hS, m, Nat.mul_comm] using Finset.sum_le_sum (fun t (_ : t ∈ S) => hdeg i t)))⟩
  let A (j : Fin n) : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ := aeval ![o j 0, o j 1, r j]
  have heval (i j : Fin n) (t : ℝ) :
      A j (F i t) = dist (o j) (o i)^2 - t^2 * (r j + r i)^2 := by
    simp [A, F, distSq]
  have hne (i : Fin n) : A i (P i) ≠ 0 := by
    rw [show P i = ∏ t ∈ S, F i t from rfl, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    obtain ⟨j, k, hjk, rfl⟩ := (Set.Finite.mem_toFinset _).mp ht
    have hpos : 0 < dist (o j) (o k) / (r j + r k) :=
      div_pos (dist_pos.mpr (fun e => hjk (ho e))) (add_pos (hr j) (hr k))
    rw [heval, dist_self, zero_pow (by decide : 2 ≠ 0), zero_sub, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hpos.ne') (pow_ne_zero _ (add_pos (hr i) (hr i)).ne')
  have hoff (i j : Fin n) (hij : i ≠ j) : A j (P i) = 0 := by
    rw [show P i = ∏ t ∈ S, F i t from rfl, map_prod]
    let t := dist (o j) (o i) / (r j + r i)
    have ht : t ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨j, i, hij.symm, rfl⟩
    apply Finset.prod_eq_zero ht
    have hd : dist (o j) (o i) = t * (r j + r i) :=
      ((div_eq_iff (add_pos (hr j) (hr i)).ne').mp (show _ = t from rfl))
    rw [heval, hd]
    ring
  have hli : LinearIndependent ℝ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg ((A j).toLinearMap.comp (restrictSupport ℝ E).subtype) hc
    simp only [map_sum, map_smul, map_zero, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Submodule.subtype_apply, smul_eq_mul] at h
    change (∑ i, c i * A j (P i)) = 0 at h
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [hoff i j hij, mul_zero])
      (fun hj => (hj (Finset.mem_univ j)).elim)] at h
    exact (mul_eq_zero.mp h).resolve_right (hne j)
  rw [Nat.card_eq_fintype_card] at hcard
  have hn := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hn
  exact hn.trans hcard

end OMA.P_mo_352099_c2

open OMA.P_mo_352099_c2

theorem OMA.solution : type_of% @OMA.S_mo_352099_c2.main := by
  classical
  constructor
  · intro n
    obtain ⟨o, r, ho, hr, hc⟩ := minAttained n
    constructor
    · intro hn
      obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp (hc.trans hn)
      obtain ⟨i, j, hij, he⟩ := show t ∈ relDistances o r by rw [ht]; simp
      have hn2 : 2 ≤ n := by
        have := i.isLt
        have := j.isLt
        by_contra hh
        apply hij
        exact Fin.ext (by omega)
      have hp : 0 < t := he.symm ▸
        div_pos (dist_pos.mpr (fun e => hij (ho e))) (add_pos (hr i) (hr j))
      refine ⟨hn2, singletonBound o r hr hp (fun a b hab => ?_)⟩
      apply (div_eq_iff (add_pos (hr a) (hr b)).ne').mp
      exact Set.mem_singleton_iff.mp (ht ▸
        (show dist (o a) (o b) / (r a + r b) ∈ relDistances o r from ⟨a,b,hab,rfl⟩))
    · rintro ⟨hn2, hn4⟩
      let a : Fin n := ⟨0, by omega⟩
      let d : Fin n := ⟨1, by omega⟩
      have had : a ≠ d := by intro e; have := congrArg Fin.val e; contradiction
      have hlo : 0 < minRel n := hc ▸ (Set.ncard_pos (finiteRel o r)).mpr ⟨_, a, d, had, rfl⟩
      obtain ⟨O, R, hR, hD⟩ := fourCircles
      let O' := O ∘ Fin.castLE hn4
      let R' := R ∘ Fin.castLE hn4
      have hD' (i j : Fin n) (hij : i ≠ j) : dist (O' i) (O' j) = R' i + R' j :=
        hD _ _ (fun e => hij (Fin.castLE_injective _ e))
      have hR' (i : Fin n) : 0 < R' i := hR _
      have hO' : Function.Injective O' := by
        intro i j e
        by_contra h
        have hh := hD' i j h
        rw [e, dist_self] at hh
        exact (add_pos (hR' i) (hR' j)).ne' hh.symm
      have hval (i j : Fin n) (hij : i ≠ j) : dist (O' i) (O' j) / (R' i + R' j) = 1 := by
        rw [hD' i j hij, div_self (add_pos (hR' i) (hR' j)).ne']
      have hs : relDistances O' R' = {1} := by
        ext t
        change (∃ i j, i ≠ j ∧ t = _) ↔ t ∈ ({1} : Set ℝ)
        simp only [Set.mem_singleton_iff]
        exact ⟨fun ⟨i,j,hij,e⟩ => e.trans (hval i j hij),
          fun e => ⟨a, d, had, e.trans (hval a d had).symm⟩⟩
      have hhi : minRel n ≤ 1 :=
        Nat.sInf_le (show 1 ∈ _ from ⟨O', R', hO', hR', by simp [hs]⟩)
      omega
  · intro n
    obtain ⟨o, r, ho, hr, hc⟩ := minAttained n
    simpa only [hc] using generalBound o r ho hr
