import OMAStatements.S_mo_507483_c2

open Finset Filter
open scoped BigOperators Topology Polynomial
namespace OMA.P_mo_507483_c2

noncomputable section

/- Descartes’ rule gives nonvanishing of determinants with distinct positive bases.
   Deform the bases to a geometric progression to determine the sign. -/
private theorem variations_lt_support {P : ℝ[X]} (h : P ≠ 0) :
    P.signVariations < P.support.card := by
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases he : P.eraseLead = 0
    · have hm := P.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [he, zero_add] at hm
      have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h
      rw [← hm]
      simpa using Nat.pos_of_ne_zero (fun hz => h (Polynomial.card_support_eq_zero.mp (hn.trans hz)))
    · have hc := P.card_support_eraseLead_add_one h
      have hv := ih P.eraseLead.support.card (by omega) he rfl
      have hb := P.signVariations_le_eraseLead_succ
      omega

private theorem power_det_ne_zero {n : ℕ} {z : Fin n → ℝ} {k : Fin n → ℕ}
    (hz : Function.Injective z) (hp : ∀ i, 0 < z i) (hk : Function.Injective k) :
    (Matrix.of (fun i j => z i ^ k j)).det ≠ 0 := by
  classical
  intro hd
  obtain ⟨c, hc, hzC⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let P : ℝ[X] := ∑ j : Fin n, Polynomial.monomial (k j) (c j)
  have hcoeff (j : Fin n) : P.coeff (k j) = c j := by
    simp [P, Polynomial.coeff_monomial, hk.eq_iff, eq_comm]
  have hPn : P ≠ 0 := by
    intro h
    apply hc
    ext j
    simpa [h] using (hcoeff j).symm
  have hcard : P.support.card ≤ n := by
    calc
      _ ≤ ((univ : Finset (Fin n)).image k).card := by
        apply card_le_card
        intro s hs
        by_contra hn
        simp only [mem_image, mem_univ, true_and, not_exists] at hn
        rw [Polynomial.mem_support_iff] at hs
        exact hs (by simp [P, Polynomial.coeff_monomial, hn])
      _ ≤ _ := by simpa using card_image_le (s := (univ : Finset (Fin n))) (f := k)
  have hroot (i : Fin n) : z i ∈ P.roots := by
    rw [Polynomial.mem_roots hPn]
    change P.eval (z i) = 0
    have hi := congrFun hzC i
    simpa [P, Polynomial.eval_finsetSum, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hcount : n ≤ P.roots.countP (0 < ·) := by
    have hsub : univ.image z ⊆ (P.roots.filter (0 < ·)).toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨hroot i, hp i⟩
    calc
      n = (univ.image z).card := by simp [card_image_of_injective _ hz]
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := by rw [Multiset.countP_eq_card_filter]; exact Multiset.toFinset_card_le _
  have hD := P.roots_countP_pos_le_signVariations
  have hV := variations_lt_support hPn
  omega

private theorem power_det_nonneg_of_ref {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (hp : ∀ i, 0 < z i) (k : Fin n → ℕ)
    (href : 0 ≤ (Matrix.vandermonde (fun j : Fin n => (2 : ℝ) ^ k j)).det) :
    0 ≤ (Matrix.of (fun i j => z i ^ k j)).det := by
  classical
  by_cases hk : Function.Injective k
  · let path (u : ℝ) (i : Fin n) := (1-u) * z i + u * (2 : ℝ) ^ (i : ℕ)
    let d (u : ℝ) := (Matrix.of (fun i j => path u i ^ k j)).det
    have hpos (u) (hu : u ∈ Set.Icc (0 : ℝ) 1) (i) : 0 < path u i := by
      rcases eq_or_lt_of_le hu.1 with he | hh
      · subst u
        simpa [path] using hp i
      · unfold path
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) (hp i).le)
          (mul_pos hh (by positivity))
    have hmono (u) (hu : u ∈ Set.Icc (0 : ℝ) 1) : StrictMono (path u) := by
      intro i j hij
      have hz' := hz hij
      have ht : (2 : ℝ) ^ (i : ℕ) < (2 : ℝ) ^ (j : ℕ) :=
        pow_lt_pow_right₀ (by norm_num) hij
      rcases eq_or_lt_of_le hu.1 with he | hh
      · subst u
        simpa [path] using hz'
      · exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hz'.le (sub_nonneg.mpr hu.2))
          (mul_lt_mul_of_pos_left ht hh)
    have hne (u) (hu : u ∈ Set.Icc (0 : ℝ) 1) : d u ≠ 0 :=
      power_det_ne_zero (hmono u hu).injective (hpos u hu) hk
    have h0 : d 0 = (Matrix.of (fun i j => z i ^ k j)).det := by simp [d, path]
    have h1 : d 1 = (Matrix.vandermonde (fun j : Fin n => (2 : ℝ) ^ k j)).det := by
      rw [← Matrix.det_transpose]
      unfold d
      apply congrArg Matrix.det
      ext i j
      simp [path, Matrix.vandermonde_apply, ← pow_mul, Nat.mul_comm]
    rw [← h0]
    by_contra! hh
    have hcont : Continuous d := by unfold d path; fun_prop
    obtain ⟨u, hu, hdu⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (d 0) (d 1) from ⟨hh.le, h1 ▸ href⟩)
    exact hne u hu hdu
  · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hk
    have hdet := Matrix.det_zero_of_column_eq (M := Matrix.of (fun i j => z i ^ k j))
      hij (fun a => by simp [he])
    rw [hdet]


/- The first column has time t. Every other column belongs to a consecutive pair. -/
private abbrev PairIndex (m : ℕ) := Option (Fin m × Fin 2)

private def indexEquiv (m : ℕ) : PairIndex m ≃ Fin (2*m+1) :=
  Equiv.ofBijective
    (fun o => match o with
      | none => 0
      | some (i,j) => ⟨2*i.val+j.val+1, by omega⟩)
    (by
      constructor
      · intro a b h
        rcases a with _ | ⟨i,j⟩ <;> rcases b with _ | ⟨k,l⟩
        · rfl
        · have hh := congrArg Fin.val h
          simp at hh
        · have hh := congrArg Fin.val h
          simp at hh
        · have hh : 2*i.val+j.val+1 = 2*k.val+l.val+1 := congrArg Fin.val h
          have hi : i = k := Fin.ext (by omega)
          have hj : j = l := Fin.ext (by omega)
          simp [hi, hj]
      · intro a
        by_cases h : a.val = 0
        · exact ⟨none, Fin.ext h.symm⟩
        · let i : Fin m := ⟨(a.val-1)/2, by omega⟩
          let j : Fin 2 := ⟨(a.val-1)%2, by omega⟩
          exact ⟨some (i,j), Fin.ext (by change 2*((a.val-1)/2)+(a.val-1)%2+1 = a.val; omega)⟩)

private def colTime {m : ℕ} (t : ℕ) (s : Fin m → ℕ) : PairIndex m → ℕ
  | none => t
  | some (k, b) => s k + b.val

private theorem index_none_val (m : ℕ) : (indexEquiv m none).val = 0 := rfl
private theorem index_some_val {m : ℕ} (i : Fin m) (j : Fin 2) :
    (indexEquiv m (some (i,j))).val = 2*i.val+j.val+1 := rfl

private theorem pair_vander_nonneg {m : ℕ} (t : ℕ) (s : Fin m → ℕ) :
    0 ≤ (Matrix.vandermonde
      (fun j => (2 : ℝ) ^ colTime t s ((indexEquiv m).symm j))).det := by
  classical
  let w (j : Fin (2*m+1)) := (2 : ℝ) ^ colTime t s ((indexEquiv m).symm j)
  change 0 ≤ (Matrix.vandermonde w).det
  rw [Matrix.det_vandermonde]
  apply prod_nonneg
  intro i _
  let term (j : Fin (2*m+1)) := if i < j then w j - w i else 1
  have hprod : ∏ j ∈ Ioi i, (w j - w i) = ∏ j, term j := by
    rw [← prod_filter]
    congr 1
    ext j
    simp [mem_Ioi]
  rw [hprod, ← Equiv.prod_comp (indexEquiv m) term, Fintype.prod_option]
  have hz : term (indexEquiv m none) = 1 := by
    have hn : ¬ i < indexEquiv m none := by
      change ¬ i.val < _
      simp [index_none_val]
    simp [term, hn]
  rw [hz]
  simp only [one_mul, Fintype.prod_prod_type]
  apply prod_nonneg
  intro j _
  rw [Fin.prod_univ_two]
  let j₀ := indexEquiv m (some (j, 0))
  let j₁ := indexEquiv m (some (j, 1))
  change 0 ≤ term j₀ * term j₁
  have hj₀ : j₀.val = 2*j.val+1 := by simp [j₀, index_some_val]
  have hj₁ : j₁.val = 2*j.val+2 := by simp [j₁, index_some_val]
  have hw₀ : w j₀ = (2 : ℝ) ^ s j := by simp [j₀, w, colTime]
  have hw₁ : w j₁ = (2 : ℝ) ^ (s j+1) := by simp [j₁, w, colTime]
  have hmono : Monotone (fun n : ℕ => (2 : ℝ)^n) :=
    fun _ _ h => pow_le_pow_right₀ (by norm_num) h
  by_cases h₀ : i < j₀
  · have h₁ : i < j₁ := by change i.val < j₁.val; change i.val < j₀.val at h₀; omega
    simp only [term, if_pos h₀, if_pos h₁, hw₀, hw₁]
    by_cases ht : colTime t s ((indexEquiv m).symm i) ≤ s j
    · exact mul_nonneg (sub_nonneg.mpr (hmono ht)) (sub_nonneg.mpr (hmono (by omega)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hmono (by omega))) (sub_nonpos.mpr (hmono (by omega)))
  · by_cases h₁ : i < j₁
    · have hji : i = j₀ := by
        apply Fin.ext
        change ¬ i.val < j₀.val at h₀
        change i.val < j₁.val at h₁
        omega
      have ht' : term j₀ = 1 := if_neg h₀
      have ht₁ : term j₁ = w j₁ - w i := if_pos h₁
      rw [ht', ht₁, one_mul, hw₁, hji, hw₀]
      exact sub_nonneg.mpr (hmono (Nat.le_succ _))
    · simp [term, h₀, h₁]

private def powerMatrix {m : ℕ} (z : PairIndex m → ℝ) (t : ℕ) (s : Fin m → ℕ) :
    Matrix (PairIndex m) (PairIndex m) ℝ :=
  Matrix.of fun i j => z i ^ colTime t s j

private theorem powerMatrix_nonneg {m : ℕ} (z : PairIndex m → ℝ)
    (hz : StrictMono (z ∘ (indexEquiv m).symm)) (hp : ∀ i, 0 < z i) (t) (s) :
    0 ≤ (powerMatrix z t s).det := by
  rw [← Matrix.det_submatrix_equiv_self (indexEquiv m).symm]
  exact power_det_nonneg_of_ref hz (fun i => hp _) _ (pair_vander_nonneg t s)

private theorem powerMatrix_pos_special {m : ℕ} (z : PairIndex m → ℝ)
    (hz : StrictMono (z ∘ (indexEquiv m).symm)) (hp : ∀ i, 0 < z i) :
    0 < (powerMatrix z 0 (fun i => 2*i.val+1)).det := by
  apply lt_of_le_of_ne' (powerMatrix_nonneg z hz hp _ _)
  rw [← Matrix.det_submatrix_equiv_self (indexEquiv m).symm]
  refine power_det_ne_zero hz.injective (fun i => hp _) ?_
  intro i j h
  rcases hi : (indexEquiv m).symm i with _ | ⟨a,b⟩ <;>
    rcases hj : (indexEquiv m).symm j with _ | ⟨c,d⟩ <;>
    simp only [hi, hj, colTime] at h
  · exact (indexEquiv m).symm.injective (hi.trans hj.symm)
  · omega
  · omega
  · have hac : a = c := Fin.ext (by omega)
    have hbd : b = d := Fin.ext (by omega)
    exact (indexEquiv m).symm.injective (hi.trans (by simpa [hac, hbd] using hj.symm))


private abbrev leftCol {m : ℕ} (i : Fin m) : PairIndex m := some (i, 0)
private abbrev rightCol {m : ℕ} (i : Fin m) : PairIndex m := some (i, 1)

private def permSign {m : ℕ} (σ : Equiv.Perm (PairIndex m)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ)

private def detMoment {m : ℕ} (v : PairIndex m → ℝ) (M : PairIndex m → PairIndex m → ℝ) :=
  ∑ σ : Equiv.Perm (PairIndex m), permSign σ * v (σ none) *
    ∏ i, M (σ (leftCol i)) (σ (rightCol i))

private def rowMoment {m : ℕ} (v : PairIndex m → ℕ → ℝ) (N : ℕ)
    (i j : PairIndex m) := ∑ k ∈ range N, v i k * v j (k+1)

private theorem detMoment_finite {m : ℕ} (v : PairIndex m → ℕ → ℝ) (t N : ℕ) :
    detMoment (fun i => v i t) (rowMoment v N) =
    ∑ s ∈ Fintype.piFinset (fun _ : Fin m => range N),
      (Matrix.of (fun i j => v i (colTime t s j))).det := by
  classical
  simp only [detMoment, Matrix.det_apply', rowMoment]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [prod_univ_sum, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, colTime, permSign, mul_assoc]

/- If the distinguished row has symmetric moments, swapping its pair cancels
   every term in which that row is assigned to one of the paired columns. -/
private theorem detMoment_eq_head {m : ℕ} (v : PairIndex m → ℝ)
    (M : PairIndex m → PairIndex m → ℝ) (hm : ∀ i, M none i = M i none) :
    detMoment v M = v none *
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (PairIndex m) => σ none = none),
        permSign σ * ∏ i, M (σ (leftCol i)) (σ (rightCol i)) := by
  classical
  let F (σ : Equiv.Perm (PairIndex m)) := permSign σ * v (σ none) *
    ∏ i, M (σ (leftCol i)) (σ (rightCol i))
  let group (σ : Equiv.Perm (PairIndex m)) := (σ.symm none).map Prod.fst
  have hg0 (σ) : group σ = none ↔ σ none = none := by
    change (σ.symm none).map Prod.fst = none ↔ _
    rw [Option.map_eq_none_iff, σ.symm_apply_eq]
    exact eq_comm
  have hg1 (σ) (i : Fin m) :
      group σ = some i ↔ σ (leftCol i) = none ∨ σ (rightCol i) = none := by
    constructor
    · intro h
      cases he : σ.symm none with
      | none => simp [group, he] at h
      | some p =>
        rcases p with ⟨j,b⟩
        have hj : j = i := by simpa [group, he] using h
        subst j
        fin_cases b
        · exact Or.inl ((σ.symm_apply_eq).mp he).symm
        · exact Or.inr ((σ.symm_apply_eq).mp he).symm
    · rintro (h|h)
      · have he : σ.symm none = leftCol i := (σ.symm_apply_eq).mpr h.symm
        simp [group, he]
      · have he : σ.symm none = rightCol i := (σ.symm_apply_eq).mpr h.symm
        simp [group, he]
  have hcancel (k : Fin m) : ∑ σ, (if group σ = some k then F σ else 0) = 0 := by
    let τ := Equiv.swap (leftCol k) (rightCol k)
    have hne : leftCol k ≠ rightCol k := by simp
    have hτ0 : τ none = none := by simp [τ, Equiv.swap_apply_of_ne_of_ne]
    have hτl : τ (leftCol k) = rightCol k := by simp [τ]
    have hτr : τ (rightCol k) = leftCol k := by simp [τ]
    let G (σ : Equiv.Perm (PairIndex m)) := if group σ = some k then F σ else 0
    have hG (σ : Equiv.Perm (PairIndex m)) : G (σ * τ) = - G σ := by
      have hf : group (σ * τ) = some k ↔ group σ = some k := by
        rw [hg1, hg1]
        simp [Equiv.Perm.mul_apply, hτl, hτr, or_comm]
      by_cases hh : group σ = some k
      · have hs : permSign (σ * τ) = -permSign σ := by
          simp [permSign, τ, Equiv.Perm.sign_swap hne]
        have hp :
            (∏ i, M ((σ * τ) (leftCol i)) ((σ * τ) (rightCol i))) =
            ∏ i, M (σ (leftCol i)) (σ (rightCol i)) := by
          apply prod_congr rfl
          intro i _
          by_cases hi : i = k
          · subst i
            simp only [Equiv.Perm.mul_apply, hτl, hτr]
            rcases (hg1 _ _).mp hh with h|h <;> simp [h, hm]
          · have hl : τ (leftCol i) = leftCol i :=
              Equiv.swap_apply_of_ne_of_ne (by simpa using hi) (by simp)
            have hr : τ (rightCol i) = rightCol i :=
              Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hi)
            simp [Equiv.Perm.mul_apply, hl, hr]
        simp only [G, if_pos hh, if_pos (hf.mpr hh), F, hs, hp]
        rw [Equiv.Perm.mul_apply, hτ0]
        ring
      · simp [G, hh, mt hf.mp hh]
    have he := Equiv.sum_comp (Equiv.mulRight τ) G
    change (∑ σ, G (σ * τ)) = ∑ σ, G σ at he
    simp only [hG, sum_neg_distrib] at he
    change ∑ σ, G σ = 0
    linarith
  have hsplit : ∑ σ, F σ = ∑ i : Option (Fin m), ∑ σ,
      if group σ = i then F σ else 0 := by
    rw [sum_comm]
    simp
  rw [detMoment, show (∑ σ : Equiv.Perm (PairIndex m), _) = ∑ σ, F σ from rfl,
    hsplit, Fintype.sum_option]
  simp_rw [hcancel, sum_const_zero, add_zero, hg0]
  rw [← sum_filter, mul_sum]
  apply sum_congr rfl
  intro σ hσ
  have hσ' := (mem_filter.mp hσ).2
  simp only [F, hσ']
  ring

private def moment {m : ℕ} (z : PairIndex m → ℝ) (i j : PairIndex m) :=
  z j / (1 - z i * z j)

private theorem tendsto_rowMoment {m : ℕ} (z : PairIndex m → ℝ)
    (hp : ∀ i, 0 < z i) (hl : ∀ i, z i < 1) (i j : PairIndex m) :
    Tendsto (fun N => rowMoment (fun i k => z i ^ k) N i j) atTop (𝓝 (moment z i j)) := by
  have hh := hasSum_geometric_of_lt_one (mul_nonneg (hp i).le (hp j).le)
    (by nlinarith [mul_pos (hp j) (sub_pos.mpr (hl i)), hl j])
  have ht := (hh.mul_left (z j)).tendsto_sum_nat
  simpa [rowMoment, moment, pow_succ, mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using ht

/- Replace the distinguished row by the weighted sum of the original rows.
   The determinant changes by its coefficient in that row. Compare the limit
   with its value at time zero to determine the sign of the weighted sum. -/
private theorem discrete_odd_nonneg {m : ℕ} (z : PairIndex m → ℝ)
    (hz : StrictMono (z ∘ (indexEquiv m).symm)) (hp : ∀ i, 0 < z i)
    (hl : ∀ i, z i < 1) (c : PairIndex m → ℝ)
    (hcn : c none ≠ 0) (hcs : 0 < ∑ i, c i) (hc : ∀ j, ∑ i, c i * (moment z i j - moment z j i) = 0)
    (t : ℕ) :
    0 ≤ ∑ i, c i * z i ^ t := by
  classical
  let v (i : PairIndex m) (k : ℕ) := z i ^ k
  let L (i j : PairIndex m) : ℝ := if i = none then c j else if i = j then 1 else 0
  let r (i : PairIndex m) (k : ℕ) := ∑ a, L i a * v a k
  let M (i j : PairIndex m) := ∑ a, ∑ b, (L i a * L j b) * moment z a b
  have hr (i : PairIndex m) (k : ℕ) :
      r i k = if i = none then (∑ a, c a * v a k) else v i k := by
    by_cases hi : i = none
    · simp [r, L, hi]
    · simp [r, L, hi, ite_mul]
  have htM (i j : PairIndex m) :
      Tendsto (fun N => rowMoment r N i j) atTop (𝓝 (M i j)) := by
    have ht := tendsto_rowMoment z hp hl
    have HH := tendsto_finsetSum (univ : Finset (PairIndex m)) fun a _ =>
      tendsto_finsetSum (univ : Finset (PairIndex m)) fun b _ =>
        (ht a b).const_mul (L i a * L j b)
    convert HH using 1
    ext N
    simp only [rowMoment, r, sum_mul, mul_sum]
    rw [sum_comm (s := range N)]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    conv_lhs => rw [sum_comm (s := range N)]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro k _
    simp only [v, pow_succ]
    ring
  have hM (i : PairIndex m) : M none i = M i none := by
    by_cases hi : i = none
    · simp [hi]
    · have hh := hc i
      simp only [mul_sub, sum_sub_distrib] at hh
      have hMl : M none i = ∑ a, c a * moment z a i := by
        simp [M, L, hi, mul_ite, ite_mul]
      have hMr : M i none = ∑ a, c a * moment z i a := by
        unfold M
        rw [sum_comm]
        simp [L, hi, ite_mul]
      rw [hMl, hMr]
      exact sub_eq_zero.mp hh
  have hlim (k : ℕ) : Tendsto (fun N => detMoment (fun i => r i k) (rowMoment r N))
      atTop (𝓝 (detMoment (fun i => r i k) M)) := by
    unfold detMoment
    exact tendsto_finsetSum _ fun σ _ => (tendsto_finsetProd _ fun i _ => htM _ _).const_mul _
  have hlin (k N : ℕ) :
      detMoment (fun i => r i k) (rowMoment r N) =
        c none * detMoment (fun i => v i k) (rowMoment v N) := by
    rw [detMoment_finite, detMoment_finite, mul_sum]
    apply sum_congr rfl
    intro s _
    let A := powerMatrix z k s
    have hupdate : (Matrix.of (fun i j => r i (colTime k s j))) =
        A.updateRow none (∑ b, c b • A b) := by
      ext i j
      by_cases h : i = none <;> simp [A, powerMatrix, hr, v, h, Matrix.updateRow_apply]
    rw [hupdate, Matrix.det_updateRow_sum]
    rfl
  let H := ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (PairIndex m) => σ none = none),
      permSign σ * ∏ i, M (σ (leftCol i)) (σ (rightCol i))
  have hvalue (k : ℕ) : detMoment (fun i => r i k) M = (∑ j, c j * v j k) * H := by
    rw [detMoment_eq_head _ _ hM]
    simp [hr, H]
  have hn (k N : ℕ) : 0 ≤ detMoment (fun i => v i k) (rowMoment v N) := by
    rw [detMoment_finite]
    exact sum_nonneg fun s _ => powerMatrix_nonneg z hz hp _ _
  let B := (powerMatrix z 0 (fun i => 2*i.val+1)).det
  have hB : 0 < B := powerMatrix_pos_special z hz hp
  have hLB : ∀ᶠ N in atTop, B ≤ detMoment (fun i => v i 0) (rowMoment v N) := by
    filter_upwards [eventually_ge_atTop (2*m+1)] with N hN
    rw [detMoment_finite]
    change (powerMatrix z 0 (fun i => 2*i.val+1)).det ≤
      ∑ s ∈ Fintype.piFinset (fun _ : Fin m => range N), (powerMatrix z 0 s).det
    refine single_le_sum (f := fun s : Fin m → ℕ => (powerMatrix z 0 s).det)
      (fun s _ => powerMatrix_nonneg z hz hp _ _) (a := fun i => 2*i.val+1) ?_
    simp only [Fintype.mem_piFinset, mem_range]
    intro i
    have hi := i.isLt
    omega
  have hlim' (k : ℕ) : Tendsto (fun N => detMoment (fun i => v i k) (rowMoment v N))
      atTop (𝓝 ((∑ j, c j * v j k) * (H/c none))) := by
    have hh := (hlim k).div_const (c none)
    rw [hvalue] at hh
    simpa only [hlin, mul_div_cancel_left₀ _ hcn, mul_div_assoc] using hh
  have hH : 0 < H/c none := by
    have hB' := ge_of_tendsto (hlim' 0) hLB
    simp only [v, pow_zero, mul_one] at hB'
    by_contra! hh
    exact hB.not_ge (hB'.trans (mul_nonpos_of_nonneg_of_nonpos hcs.le hh))
  have hcpos := ge_of_tendsto (hlim' t) (Eventually.of_forall fun N => hn t N)
  exact nonneg_of_mul_nonneg_left hcpos hH


private def weight {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (i : ι) :=
  ∏ j ∈ univ.erase i, (a i + a j) / (a i - a j)

private theorem weight_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (hp : ∀ i, 0 < a i) (ha : Function.Injective a) (i : ι) :
    weight a i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact div_ne_zero (add_pos (hp i) (hp j)).ne' (sub_ne_zero.mpr (ha.ne (mem_erase.mp hj).1.symm))

/- Interpolate the difference of the two monic products at the rates.
   Evaluations at zero and at the negated rates give the moment identities. -/
private theorem fraction_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : Function.Injective a) (x : ℝ) (hx : ∀ i, x ≠ a i) :
    (∏ i, (x + a i)/(x - a i)) =
      1 + ∑ i, 2 * a i * weight a i / (x - a i) := by
  classical
  let U : ℝ[X] := ∏ i, (Polynomial.X + Polynomial.C (a i))
  let V : ℝ[X] := ∏ i, (Polynomial.X - Polynomial.C (a i))
  let V' (i : ι) : ℝ[X] := ∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (a j))
  let W : ℝ[X] := ∑ i, Polynomial.C (2 * a i * weight a i) * V' i
  have hU : U.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
  have hV : V.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdU : U.degree = (Fintype.card ι : WithBot ℕ) := by
    simp [U, Polynomial.degree_prod_of_monic, Polynomial.monic_X_add_C]
  have hdV : V.degree = (Fintype.card ι : WithBot ℕ) := by
    simp [V, Polynomial.degree_prod_of_monic, Polynomial.monic_X_sub_C]
  have hW : U - V = W := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ ha.injOn
    · rw [card_univ, ← hdU]
      exact Polynomial.degree_sub_lt_left (hdU.trans hdV.symm) hU.ne_zero
        (hU.leadingCoeff.trans hV.leadingCoeff.symm)
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by simp)]
      intro i hi
      have hne : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      have hd' : (V' i).degree = ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := by
        simp [V', Polynomial.degree_prod_of_monic, Polynomial.monic_X_sub_C,
          card_erase_of_mem hi]
      rw [card_univ]
      have hdeg : (Polynomial.C (2 * a i * weight a i) * V' i).degree ≤ (V' i).degree :=
        calc
          _ ≤ (Polynomial.C (2 * a i * weight a i)).degree + (V' i).degree :=
            Polynomial.degree_mul_le _ _
          _ ≤ 0 + (V' i).degree := add_le_add Polynomial.degree_C_le le_rfl
          _ = _ := zero_add _
      exact hdeg.trans_lt (by
        rw [hd', Nat.cast_withBot]
        exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hne Nat.zero_lt_one))
    · intro i hi
      unfold U V W V'
      simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul]
      have hv : ∏ j, (a i - a j) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
      have hrow (j : ι) (hj : j ≠ i) : ∏ k ∈ univ.erase j, (a i - a k) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨hj.symm, mem_univ i⟩) (sub_self _)
      rw [hv, sub_zero, sum_eq_single i]
      · have hne : ∏ j ∈ univ.erase i, (a i - a j) ≠ 0 :=
          prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ha.ne (mem_erase.mp hj).1.symm)
        rw [weight, prod_div_distrib, mul_assoc, div_mul_cancel₀ _ hne]
        rw [← mul_prod_erase _ _ (mem_univ i)]
        ring
      · intro j _ hj
        rw [hrow j hj, mul_zero]
      · simp
  have hv (i : ι) : ∏ j, (x-a j) = (x-a i) * ∏ j ∈ univ.erase i, (x-a j) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have hne : ∏ j, (x-a j) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hx j))
  have he := congrArg (Polynomial.eval x) hW
  simp only [U, V, W, V', Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul] at he
  rw [prod_div_distrib, div_eq_iff hne, add_mul, one_mul, sum_mul]
  have hs (i : ι) : (2*a i*weight a i/(x-a i))*(∏ j, (x-a j)) =
      2*a i*weight a i * (∏ j ∈ univ.erase i, (x-a j)) := by
    rw [hv i]
    field_simp [sub_ne_zero.mpr (hx i)]
  simp_rw [hs]
  linarith

private theorem weight_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : Function.Injective a) (hp : ∀ i, 0 < a i) :
    ∑ i, weight a i = (1 - (-1 : ℝ) ^ Fintype.card ι)/2 := by
  have h := fraction_identity ha 0 fun i => ne_of_lt (hp i)
  have h₁ (i : ι) : (0 + a i)/(0-a i) = (-1 : ℝ) := by
    field_simp [ne_of_gt (hp i)]
    ring
  have h₂ (i : ι) : 2*a i*weight a i/(0-a i) = -2*weight a i := by
    field_simp [ne_of_gt (hp i)]
    ring
  simp_rw [h₁, h₂, prod_const, card_univ, ← mul_sum] at h
  linarith

private theorem weight_pair_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : Function.Injective a) (hp : ∀ i, 0 < a i) (j : ι) :
    ∑ i, weight a i * ((a i - a j)/(a i + a j)) = 1 - ∑ i, weight a i := by
  have hx (i : ι) : -a j ≠ a i := by linarith [hp j, hp i]
  have h := fraction_identity ha (-a j) hx
  have h₀ : ∏ i, (-a j + a i)/(-a j-a i) = 0 := by
    apply prod_eq_zero (mem_univ j)
    simp
  rw [h₀] at h
  have hpoint (i : ι) :
      weight a i * ((a i-a j)/(a i+a j)) + weight a i =
        -(2*a i*weight a i/(-a j-a i)) := by
    have hpos : 0 < a i + a j := add_pos (hp i) (hp j)
    have hneg : -a j-a i ≠ 0 := by linarith
    field_simp
    ring
  have hsum := sum_congr (show (univ : Finset ι) = univ from rfl) (fun i _ => hpoint i)
  rw [sum_add_distrib, sum_neg_distrib] at hsum
  linarith

private theorem weight_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (a : κ → ℝ) (i : ι) :
    weight (a ∘ e) i = weight a (e i) := by
  unfold weight
  exact prod_equiv e (by simp) (by simp)

private theorem weight_tendsto {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {a : α → ι → ℝ} {b : ι → ℝ}
    (ha : ∀ i, Tendsto (fun x => a x i) l (𝓝 (b i))) (hb : Function.Injective b) (i : ι) :
    Tendsto (fun x => weight (a x) i) l (𝓝 (weight b i)) := by
  unfold weight
  exact tendsto_finsetProd _ fun j hj => ((ha i).add (ha j)).div ((ha i).sub (ha j))
    (sub_ne_zero.mpr (hb.ne (mem_erase.mp hj).1.symm))

private theorem rate_discrete_nonneg {m : ℕ} (z : PairIndex m → ℝ)
    (hz : StrictMono (z ∘ (indexEquiv m).symm))
    (hp : ∀ i, 0 < z i) (hl : ∀ i, z i < 1) (t : ℕ)
    (a : PairIndex m → ℝ) (ha : Function.Injective a) (ha₀ : ∀ i, 0 < a i)
    (hK : ∀ i j, moment z i j - moment z j i = (a i-a j)/(a i+a j)) :
    0 ≤ ∑ i, weight a i * z i ^ t := by
  have hc : ∑ i, weight a i = 1 := by
    rw [weight_sum ha ha₀]
    have hcard : Fintype.card (PairIndex m) = 2*m+1 := by simp [PairIndex, Nat.mul_comm]
    rw [hcard, pow_add, pow_mul]
    norm_num
  apply discrete_odd_nonneg z hz hp hl _ (weight_ne_zero ha₀ ha _) (by simp [hc])
  intro j
  simp only [hK, weight_pair_sum ha ha₀, hc, sub_self]

private def weightedExp {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) :=
  ∑ i, weight a i * Real.exp (-a i * t)

/- Exponential samples on finer grids recover the continuous rate and weight. -/
private theorem exp_rate_tendsto (a : ℝ) :
    Tendsto (fun h : ℝ => 2 * (1 - Real.exp (-a*h)) / (h * (1 + Real.exp (-a*h))))
      (𝓝[≠] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun h : ℝ => 1 - Real.exp (-a*h)) a 0 := by
    have ht : HasDerivAt (fun h : ℝ => -a*h) (-a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
    simpa using ht.exp.const_sub 1
  have hs := hd.tendsto_slope
  simp only [slope_fun_def_field, sub_zero, mul_zero, Real.exp_zero] at hs
  have he : Tendsto (fun h : ℝ => Real.exp (-a*h)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun h : ℝ => Real.exp (-a*h)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hh := (hs.const_mul (2 : ℝ)).div (he.const_add 1) (by norm_num)
  convert hh using 1
  · ext h
    simp [div_eq_mul_inv]
    ring
  · ring

private theorem odd_sorted_nonneg {m : ℕ} (a : PairIndex m → ℝ)
    (ha : StrictAnti (a ∘ (indexEquiv m).symm)) (hp : ∀ i, 0 < a i) {t : ℝ}
    (ht : 0 < t) : 0 ≤ weightedExp a t := by
  classical
  let h (N : ℕ) : ℝ := t / (↑(N+1) : ℝ)
  let z (N : ℕ) (i : PairIndex m) := Real.exp (-a i * h N)
  let b (N : ℕ) (i : PairIndex m) := (2 : ℝ)*(1-z N i)/(h N*(1+z N i))
  have hpos (N) : 0 < h N := by unfold h; positivity
  have hz₀ (N i) : 0 < z N i := Real.exp_pos _
  have hz₁ (N i) : z N i < 1 := by
    unfold z
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hp i)) (hpos N)
  have hzM (N) : StrictMono (z N ∘ (indexEquiv m).symm) := by
    intro i j hij
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg (ha hij)) (hpos N))
  have hb₀ (N i) : 0 < b N i := by
    unfold b
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (hz₁ N i)))
      (mul_pos (hpos N) (by positivity [hz₀ N i]))
  have hbA (N) : StrictAnti (b N ∘ (indexEquiv m).symm) := by
    intro i j hij
    have hi : 0 < h N * (1+z N ((indexEquiv m).symm i)) :=
      mul_pos (hpos N) (by positivity [hz₀ N ((indexEquiv m).symm i)])
    have hj : 0 < h N * (1+z N ((indexEquiv m).symm j)) :=
      mul_pos (hpos N) (by positivity [hz₀ N ((indexEquiv m).symm j)])
    have hm := hzM N hij
    change z N ((indexEquiv m).symm i) < z N ((indexEquiv m).symm j) at hm
    change b N ((indexEquiv m).symm j) < b N ((indexEquiv m).symm i)
    unfold b
    rw [div_lt_div_iff₀ hj hi]
    nlinarith [mul_pos (hpos N) (sub_pos.mpr hm)]
  have hK (N i j) : moment (z N) i j - moment (z N) j i =
      (b N i-b N j)/(b N i+b N j) := by
    have hm₁ : 0 < 1-z N i*z N j :=
      sub_pos.mpr (by nlinarith [mul_pos (hz₀ N j) (sub_pos.mpr (hz₁ N i)), hz₁ N j])
    have hm₂ : 0 < 1-z N j*z N i := by rwa [mul_comm]
    have hb₂ : 0 < b N i+b N j := add_pos (hb₀ N i) (hb₀ N j)
    unfold moment
    field_simp [hm₁.ne', hm₂.ne', hb₂.ne']
    unfold b
    field_simp [ne_of_gt (hpos N), show 1+z N i ≠ 0 by positivity [hz₀ N i],
      show 1+z N j ≠ 0 by positivity [hz₀ N j]]
    ring
  have hinj {v : PairIndex m → ℝ} (hv : Function.Injective (v ∘ (indexEquiv m).symm)) :
      Function.Injective v := by
    intro i j h
    have hh : (indexEquiv m) i = (indexEquiv m) j := hv (by simpa [Function.comp_def])
    exact (indexEquiv m).injective hh
  have hb (N) : Function.Injective (b N) := hinj (hbA N).injective
  have hax : Function.Injective a := hinj ha.injective
  have hpow (N i) : z N i ^ (N+1) = Real.exp (-a i*t) := by
    unfold z
    rw [← Real.exp_nat_mul]
    congr 1
    unfold h
    field_simp
  have h0 : Tendsto h atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  have h0' : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall (fun N => by
      simpa using ne_of_gt (hpos N))⟩
  have hl (i) : Tendsto (fun N => b N i) atTop (𝓝 (a i)) :=
    (exp_rate_tendsto (a i)).comp h0'
  refine ge_of_tendsto (tendsto_finsetSum univ fun i _ =>
    (weight_tendsto hl hax i).mul_const (Real.exp (-a i*t))) ?_
  exact Eventually.of_forall fun N => by
    simpa only [hpow] using
      rate_discrete_nonneg (z N) (hzM N) (hz₀ N) (hz₁ N) (N+1) (b N) (hb N) (hb₀ N) (hK N)

private theorem odd_weighted_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) (hp : ∀ i, 0 < a i)
    (ho : Odd (Fintype.card ι)) {t : ℝ} (ht : 0 < t) : 0 ≤ weightedExp a t := by
  classical
  obtain ⟨m, hm⟩ := ho
  let s := (univ : Finset ι).image a
  have hs : s.card = 2*m+1 := by simp [s, card_image_of_injective _ ha, hm, two_mul]
  let ea : ι ≃ s := Equiv.ofBijective (fun i => ⟨a i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
    (by
      constructor
      · intro i j h
        exact ha (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        obtain ⟨i, _, hi⟩ := mem_image.mp hx
        exact ⟨i, Subtype.ext hi⟩)
  let e := (indexEquiv m).trans (Fin.revPerm.trans ((s.orderIsoOfFin hs).toEquiv.trans ea.symm))
  have he (i : PairIndex m) :
      a (e i) = (s.orderIsoOfFin hs (Fin.revPerm (indexEquiv m i)) : ℝ) := by
    exact congrArg Subtype.val (ea.apply_symm_apply _)
  have haa : StrictAnti ((a ∘ e) ∘ (indexEquiv m).symm) := by
    intro i j hij
    change a (e ((indexEquiv m).symm j)) < a (e ((indexEquiv m).symm i))
    simp only [he, Equiv.apply_symm_apply]
    exact (s.orderIsoOfFin hs).strictMono (Fin.rev_lt_rev.mpr hij)
  have h := odd_sorted_nonneg (a ∘ e) haa (fun i => hp _) ht
  unfold weightedExp at h ⊢
  simp_rw [weight_reindex e, Function.comp_apply] at h
  rwa [Equiv.sum_comp e (fun j => weight a j * Real.exp (-a j*t))] at h

private def extendRates {ι : Type*} (a : ι → ℝ) (b : ℝ) : Option ι → ℝ
  | none => b
  | some i => a i

private theorem weight_extend_some {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (b : ℝ) (i : ι) :
    weight (extendRates a b) (some i) = ((a i+b)/(a i-b))*weight a i := by
  classical
  unfold weight
  have he : ((univ : Finset (Option ι)).erase (some i)) =
      insert none ((univ.erase i).map (⟨Option.some, Option.some_injective ι⟩ : ι ↪ Option ι)) := by
    ext j
    cases j <;> simp
  rw [he, prod_insert (by simp), prod_map]
  rfl

private theorem weight_extend_none {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (b : ℝ) :
    weight (extendRates a b) none = ∏ j, (b+a j)/(b-a j) := by
  classical
  unfold weight
  have he : ((univ : Finset (Option ι)).erase none) = univ.map (⟨Option.some, Option.some_injective ι⟩ : ι ↪ Option ι) := by
    ext j
    cases j <;> simp
  rw [he, prod_map]
  rfl

private theorem weighted_extend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (b t : ℝ) :
    weightedExp (extendRates a b) t =
      (∏ j, (b+a j)/(b-a j)) * Real.exp (-b*t) +
      ∑ i, ((a i+b)/(a i-b))*(weight a i * Real.exp (-a i*t)) := by
  simp only [weightedExp, Fintype.sum_option, weight_extend_none, weight_extend_some,
    extendRates, mul_assoc]

private theorem extend_injective {ι : Type*} {a : ι → ℝ} (ha : Function.Injective a)
    {b : ℝ} (hb : ∀ i, a i ≠ b) : Function.Injective (extendRates a b) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (hb _ h.symm).elim
  · exact (hb _ h).elim
  · exact congrArg some (ha h)

/- A rate tending to infinity changes the sign of the old weights. A rate
   tending to zero leaves them fixed and adds the endpoint parity term. -/
private theorem extend_fast_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun b => weightedExp (extendRates a b) t) atTop (𝓝 (-weightedExp a t)) := by
  have hn : ∀ᶠ b : ℝ in atTop, b ≠ 0 := (eventually_gt_atTop 0).mono fun _ h => h.ne'
  have hg (y : ℝ) : Tendsto (fun b : ℝ => (b+y)/(b-y)) atTop (𝓝 1) := by
    have hh := (tendsto_inv_atTop_zero.const_mul y)
    have hl := (hh.const_add 1).div (hh.const_sub 1) (by norm_num)
    have hl' : Tendsto (fun b : ℝ => (1+y*b⁻¹)/(1-y*b⁻¹)) atTop (𝓝 1) := by
      change Tendsto (fun b : ℝ => (1+y*b⁻¹)/(1-y*b⁻¹)) atTop
        (𝓝 ((1+y*0)/(1-y*0))) at hl
      simpa only [mul_zero, add_zero, sub_zero, div_one] using hl
    refine hl'.congr' ?_
    filter_upwards [hn] with b hb
    field_simp
  have hf (y : ℝ) : Tendsto (fun b : ℝ => (y+b)/(y-b)) atTop (𝓝 (-1)) := by
    refine (hg y).neg.congr (fun b => ?_)
    rw [← div_neg, show -(b-y) = y-b by ring, add_comm b y]
  have hE : Tendsto (fun b : ℝ => Real.exp (-b*t)) atTop (𝓝 0) := by
    have he : Tendsto (fun b : ℝ => b*t) atTop atTop := tendsto_id.atTop_mul_const' ht
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)
  simp_rw [weighted_extend]
  have h₁ := (tendsto_finsetProd (univ : Finset ι) (fun j _ => hg (a j))).mul hE
  have h₂ := tendsto_finsetSum (univ : Finset ι) fun i _ =>
    (hf (a i)).mul_const (weight a i * Real.exp (-a i*t))
  simpa [weightedExp, sum_neg_distrib] using h₁.add h₂

private theorem extend_slow_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (hp : ∀ i, 0 < a i) (t : ℝ) :
    Tendsto (fun b => weightedExp (extendRates a b) t) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ)^Fintype.card ι + weightedExp a t)) := by
  have hg (i : ι) : Tendsto (fun b : ℝ => (b+a i)/(b-a i)) (𝓝[>] 0) (𝓝 (-1)) := by
    have hl : ContinuousAt (fun b : ℝ => (b+a i)/(b-a i)) 0 := by
      apply ContinuousAt.div <;> first | fun_prop | simpa using (hp i).ne'
    simpa [(hp i).ne', div_neg] using hl.tendsto.mono_left nhdsWithin_le_nhds
  have hf (i : ι) : Tendsto (fun b : ℝ => (a i+b)/(a i-b)) (𝓝[>] 0) (𝓝 1) := by
    have hl : ContinuousAt (fun b : ℝ => (a i+b)/(a i-b)) 0 := by
      apply ContinuousAt.div <;> first | fun_prop | simpa using (hp i).ne'
    simpa [(hp i).ne'] using hl.tendsto.mono_left nhdsWithin_le_nhds
  have hE : Tendsto (fun b : ℝ => Real.exp (-b*t)) (𝓝[>] 0) (𝓝 1) := by
    have hl : ContinuousAt (fun b : ℝ => Real.exp (-b*t)) 0 := by fun_prop
    simpa using hl.tendsto.mono_left nhdsWithin_le_nhds
  simp_rw [weighted_extend]
  have h₁ := (tendsto_finsetProd (univ : Finset ι) (fun j _ => hg j)).mul hE
  have h₂ := tendsto_finsetSum (univ : Finset ι) fun i _ =>
    (hf i).mul_const (weight a i * Real.exp (-a i*t))
  simpa [weightedExp] using h₁.add h₂

private theorem even_weighted_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) (hp : ∀ i, 0 < a i)
    (he : Even (Fintype.card ι)) {t : ℝ} (ht : 0 < t) : weightedExp a t ≤ 0 := by
  have hodd : Odd (Fintype.card (Option ι)) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k, by simp [hk, two_mul]⟩
  have hh : ∀ᶠ b : ℝ in atTop, 0 ≤ weightedExp (extendRates a b) t := by
    filter_upwards [eventually_gt_atTop 0, eventually_all.mpr (fun i : ι =>
      eventually_gt_atTop (a i))] with b hb hba
    exact odd_weighted_nonneg _ (extend_injective ha (fun i => (hba i).ne))
      (fun i => by cases i <;> simp [extendRates, hb, hp]) hodd ht
  have h := ge_of_tendsto (extend_fast_limit a ht) hh
  linarith

private theorem signed_weighted_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) (hp : ∀ i, 0 < a i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ -((-1 : ℝ)^Fintype.card ι) * weightedExp a t ∧
    -((-1 : ℝ)^Fintype.card ι) * weightedExp a t ≤ 1 := by
  have hslow : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ ∀ i, b < a i := by
    have hs : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
    refine hs.and ?_
    exact eventually_all.mpr fun i =>
      (eventually_lt_nhds (hp i)).filter_mono nhdsWithin_le_nhds
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [weightedExp, mul_zero, Real.exp_zero, mul_one, weight_sum ha hp]
    rcases Nat.even_or_odd (Fintype.card ι) with he | ho
    · norm_num [he.neg_one_pow]
    · norm_num [ho.neg_one_pow]
  · rcases Nat.even_or_odd (Fintype.card ι) with he | ho
    · have hz := even_weighted_nonpos a ha hp he ht'
      have hodd : Odd (Fintype.card (Option ι)) := by
        obtain ⟨k, hk⟩ := he
        exact ⟨k, by simp [hk, two_mul]⟩
      have hh : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 ≤ weightedExp (extendRates a b) t := by
        filter_upwards [hslow] with b hb
        exact odd_weighted_nonneg _ (extend_injective ha (fun i => (hb.2 i).ne'))
          (fun i => by cases i <;> simp [extendRates, hb.1, hp]) hodd ht'
      have hl := ge_of_tendsto (extend_slow_limit a hp t) hh
      rw [he.neg_one_pow] at hl ⊢
      constructor <;> linarith
    · have hz := odd_weighted_nonneg a ha hp ho ht'
      have he : Even (Fintype.card (Option ι)) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨k+1, by simp [hk, two_mul]; omega⟩
      have hh : ∀ᶠ b : ℝ in 𝓝[>] 0, weightedExp (extendRates a b) t ≤ 0 := by
        filter_upwards [hslow] with b hb
        exact even_weighted_nonpos _ (extend_injective ha (fun i => (hb.2 i).ne'))
          (fun i => by cases i <;> simp [extendRates, hb.1, hp]) he ht'
      have hl := le_of_tendsto (extend_slow_limit a hp t) hh
      rw [ho.neg_one_pow] at hl ⊢
      constructor <;> linarith

private theorem shifted_factorial (a n : ℕ) :
    (∏ j ∈ range n, ((a : ℝ) + j + 1)) * (a.factorial : ℝ) =
      ((a+n).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_right_comm, ih, Nat.add_succ, Nat.factorial_succ]
    push_cast
    ring

private theorem power_factorial (n : ℕ) : ∏ j ∈ range n, ((j : ℝ) + 1) = n.factorial := by
  exact_mod_cast prod_range_add_one_eq_factorial n

private theorem erased_difference_factorial (n i : ℕ) (hi : i < n) :
    ∏ j ∈ (range n).erase i, ((j : ℝ) - i) =
      (-1 : ℝ)^i * (i.factorial : ℝ) * ((n-i-1).factorial : ℝ) := by
  let f (j : ℕ) : ℝ := if j = i then 1 else (j : ℝ) - i
  have hn : n = i+1+(n-i-1) := by omega
  have hprod : ∏ j ∈ (range n).erase i, ((j : ℝ) - i) = ∏ j ∈ range n, f j := by
    rw [← mul_prod_erase _ _ (mem_range.mpr hi)]
    simp only [f, if_pos rfl, one_mul]
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [hprod]
  conv_lhs => rw [hn]
  rw [prod_range_add, prod_range_succ]
  have hfirst : ∏ j ∈ range i, f j = (-1 : ℝ)^i * (i.factorial : ℝ) := by
    calc
      _ = ∏ j ∈ range i, (-1 : ℝ)*((i : ℝ)-j) := by
        apply prod_congr rfl
        intro j hj
        simp only [f, if_neg (mem_range.mp hj).ne]
        ring
      _ = (-1 : ℝ)^i * ∏ j ∈ range i, ((i : ℝ)-j) := by
        rw [prod_mul_distrib, prod_const, card_range]
      _ = _ := by
        congr 1
        rw [← power_factorial]
        apply prod_bij (fun j _ => i-1-j)
        · intro j hj
          simp only [mem_range] at *
          omega
        · intro j hj k hk he
          simp only [mem_range] at *
          omega
        · intro j hj
          simp only [mem_range] at *
          exact ⟨i-1-j, by omega, by omega⟩
        · intro j hj
          have hj' : j < i := mem_range.mp hj
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
          ring
  rw [hfirst]
  simp only [f, if_pos rfl, mul_one]
  congr 1
  rw [← power_factorial]
  apply prod_congr rfl
  intro j hj
  have hne : i+1+j ≠ i := by omega
  simp only [hne, if_false, Nat.cast_add, Nat.cast_one]
  ring

private def baseRates {n : ℕ} (i : Fin n) : ℝ := ((i.val+1 : ℕ) : ℝ)⁻¹

private theorem baseRates_pos {n : ℕ} (i : Fin n) : 0 < baseRates i := by
  unfold baseRates
  positivity

private theorem baseRates_inj (n : ℕ) : Function.Injective (@baseRates n) := by
  intro i j h
  apply Fin.ext
  have hh := inv_injective h
  exact_mod_cast Nat.add_right_cancel (show i.val+1 = j.val+1 by exact_mod_cast hh)

private theorem base_weight {n : ℕ} (i : Fin n) :
    2 * weight baseRates i =
      (-1 : ℝ)^i.val * (n.choose (i.val+1) : ℝ) *
        ((n+i.val+1).choose (i.val+1) : ℝ) := by
  let l := i.val
  have hi : l < n := i.isLt
  have hratio (j : Fin n) (hj : j ≠ i) :
      (baseRates i + baseRates j)/(baseRates i-baseRates j) =
        ((l : ℝ)+(j.val : ℝ)+2)/((j.val : ℝ)-l) := by
    have hne : (j.val : ℝ) - l ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast fun h => hj (Fin.ext h))
    unfold baseRates
    push_cast
    change (_ + _) / (_ - _) = _
    have h₁ : (i.val : ℝ)+1 ≠ 0 := by positivity
    have h₂ : (j.val : ℝ)+1 ≠ 0 := by positivity
    have h₃ : ((i.val : ℝ)+1)⁻¹ - ((j.val : ℝ)+1)⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (by simpa [baseRates, Nat.cast_add] using (baseRates_inj n).ne hj.symm)
    dsimp [l] at *
    field_simp [hne, h₁, h₂, h₃]
    ring
  have he :
      weight baseRates i =
      ∏ j ∈ (range n).erase l, (((l : ℝ)+j+2)/((j : ℝ)-l)) := by
    unfold weight
    apply prod_bij (fun j _ => j.val)
    · intro j hj
      refine mem_erase.mpr ⟨?_, mem_range.mpr j.isLt⟩
      exact fun h => (mem_erase.mp hj).1 (Fin.ext h)
    · intro j _ k _ h
      exact Fin.ext h
    · intro j hj
      exact ⟨⟨j, mem_range.mp (mem_erase.mp hj).2⟩,
        mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (congrArg Fin.val h), mem_univ _⟩, rfl⟩
    · exact fun j hj => hratio j (mem_erase.mp hj).1
  rw [he, prod_div_distrib, erased_difference_factorial n l hi]
  let A := ∏ j ∈ (range n).erase l, ((l : ℝ)+j+2)
  have hA : (2*((l : ℝ)+1))*A*((l+1).factorial : ℝ) = ((n+l+1).factorial : ℝ) := by
    have ha := shifted_factorial (l+1) n
    have he' :
        (2*((l : ℝ)+1))*A = ∏ j ∈ range n, ((l : ℝ)+j+2) := by
      unfold A
      rw [← mul_prod_erase _ _ (mem_range.mpr hi)]
      ring
    rw [he']
    rw [show n+l+1 = l+1+n by omega]
    rw [← ha]
    congr 1
    apply prod_congr rfl
    intro j hj
    push_cast
    ring
  have hc₁ : (n.choose (l+1) : ℝ) * ((l+1).factorial : ℝ) *
        ((n-l-1).factorial : ℝ) = (n.factorial : ℝ) := by
    rw [show n-l-1 = n-(l+1) by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show l+1 ≤ n by omega)
  have hc₂ : ((n+l+1).choose (l+1) : ℝ) * ((l+1).factorial : ℝ) *
        (n.factorial : ℝ) = ((n+l+1).factorial : ℝ) := by
    have hn : n+l+1-(l+1) = n := by omega
    exact_mod_cast hn ▸ Nat.choose_mul_factorial_mul_factorial
      (show l+1 ≤ n+l+1 by omega)
  have hfact : ((l+1).factorial : ℝ) = ((l : ℝ)+1)*(l.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hs : (-1 : ℝ)^l * (-1 : ℝ)^l = 1 := by
    rw [← mul_pow]
    norm_num
  have hAf : 2*A*((l+1).factorial : ℝ)^2 =
      ((n+l+1).factorial : ℝ)* (l.factorial : ℝ) := by
    rw [pow_two]
    linear_combination (↑((l+1).factorial) : ℝ) * (2*A) * hfact +
      (l.factorial : ℝ) * hA
  have hchoose :
      (n.choose (l+1) : ℝ)*((n+l+1).choose (l+1) : ℝ) *
        ((l+1).factorial : ℝ)^2 * ((n-l-1).factorial : ℝ) =
      ((n+l+1).factorial : ℝ) := by
    linear_combination ((n+l+1).choose (l+1) : ℝ)*((l+1).factorial : ℝ)*hc₁ + hc₂
  have hn₀ : (0 : ℝ) < ((l+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  change 2*(A/((-1 : ℝ)^l * (l.factorial : ℝ) * ((n-l-1).factorial : ℝ))) = _
  have hne : (-1 : ℝ)^l * (l.factorial : ℝ) * ((n-l-1).factorial : ℝ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast Nat.factorial_ne_zero _)) (by exact_mod_cast Nat.factorial_ne_zero _)
  rw [← mul_div_assoc, div_eq_iff hne]
  apply mul_left_cancel₀ (pow_ne_zero 2 hn₀.ne')
  rw [show i.val = l by rfl]
  linear_combination hAf - (l.factorial : ℝ) * hchoose -
    ((n.choose (l+1) : ℝ)*((n+l+1).choose (l+1) : ℝ)*((l+1).factorial : ℝ)^2*
      (l.factorial : ℝ)*((n-l-1).factorial : ℝ)) * hs


private theorem f_representation (n : ℕ) {x : ℝ} (hx : 0 < x) :
    S_mo_507483_c2.f n x =
      1 - 2 * (-((-1 : ℝ)^n) * weightedExp (@baseRates n) (-Real.log x)) := by
  have hsum :
      (∑ j ∈ Icc 1 n, (S_mo_507483_c2.k n j : ℝ) * x ^ ((1 : ℝ)/(j : ℝ))) =
      ∑ i : Fin n, (-1 : ℝ)^n * 2 *
        (weight baseRates i * Real.exp (-baseRates i * (-Real.log x))) := by
    symm
    apply sum_bij (fun i _ => i.val+1)
    · intro i _
      exact mem_Icc.mpr ⟨by omega, i.isLt⟩
    · intro i _ j _ h
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
      exact ⟨⟨j-1, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro i _
      have hw := base_weight i
      have hk : (S_mo_507483_c2.k n (i.val+1) : ℝ) = (-1 : ℝ)^n * (2*weight baseRates i) := by
        rw [hw]
        unfold S_mo_507483_c2.k
        push_cast
        rw [show n + (i.val+1)+1 = n+i.val+2 by omega, pow_add _ (n+i.val), pow_add _ n]
        norm_num
        rw [show n+(i.val+1) = n+i.val+1 by omega]
        ring
      rw [hk, Real.rpow_def_of_pos hx]
      have he : -baseRates i * (-Real.log x) = Real.log x * (1 / ((i.val+1 : ℕ) : ℝ)) := by
        simp [baseRates, div_eq_mul_inv, mul_comm]
      rw [he]
      ring
  rw [S_mo_507483_c2.f, hsum, ← mul_sum, weightedExp]
  ring

private theorem complete : type_of% @S_mo_507483_c2.main := by
  intro n x hx hx1
  by_cases hzero : x = 0
  · subst x
    have hz : (∑ j ∈ Icc 1 n, (S_mo_507483_c2.k n j : ℝ) *
        (0 : ℝ) ^ ((1 : ℝ)/(j : ℝ))) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      rw [Real.zero_rpow (ne_of_gt (div_pos one_pos hj')), mul_zero]
    simp only [S_mo_507483_c2.f, hz, add_zero, abs_one, le_refl]
  · rw [f_representation n (lt_of_le_of_ne hx (Ne.symm hzero))]
    have ht : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx hx1)
    have hb := signed_weighted_bounds (@baseRates n) (baseRates_inj n) baseRates_pos ht
    simp only [Fintype.card_fin] at hb
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]

end

end OMA.P_mo_507483_c2

theorem OMA.solution : type_of% @OMA.S_mo_507483_c2.main :=
  OMA.P_mo_507483_c2.complete
