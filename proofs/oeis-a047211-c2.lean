import OMAStatements.S_oeis_a047211_c2

open OMA.S_oeis_a047211_c2
open scoped BigOperators Matrix

private def tab (r k : ℕ) : ℚ :=
  if r = 0 then (![0,0,-1,0,0,-2,-2,-1,-2,-2] : Fin 10 → ℚ) ⟨k % 10, by omega⟩
  else if r = 1 then (![0,1,1,1,1,0,-1,-1,-1,-1] : Fin 10 → ℚ) ⟨k % 10, by omega⟩
  else (![0,1,2,1,1,2,1,0,1,1] : Fin 10 → ℚ) ⟨k % 10, by omega⟩

private def adj (r : ℕ) : ℚ := if r = 0 then 1 else if r = 1 then 0 else -1
private def pref (r k : ℕ) : ℚ := tab r k + if k = 0 then 0 else adj r
private def ent (r k : ℕ) : ℚ := pref r (k+1) - pref r k
private def eig (n : ℕ) : ℚ := if n % 10 < 5 then 1 else -1

private theorem pref_sum (r k : ℕ) : ∑ j ∈ Finset.range k, ent r j = pref r k := by
  induction k with
  | zero => simp [pref, tab]
  | succ k ih => rw [Finset.sum_range_succ, ih]; unfold ent; ring

private theorem row_id (n i : ℕ) (hi : i < n)
    (hn : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 3 ∨
          n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 8) :
    pref (n % 5) (i+1) + (if i+2 < n then ent (n % 5) (i+2) else 0) =
      eig n * ent (n % 5) (n-1-i) := by
  have hpos : i+1 ≠ 0 := by omega
  have h2 : i+2 ≠ 0 := by omega
  have h3 : i+2+1 ≠ 0 := by omega
  have h4 : n-1-i+1 ≠ 0 := by omega
  simp only [ent, pref, hpos, h2, h3, h4, if_false]
  have hs : i+2 < n ∨ i+2 = n ∨ i+1 = n := by omega
  have ha : (i+1)%10 = (i%10+1)%10 := by omega
  have hb : (i+2)%10 = (i%10+2)%10 := by omega
  have hc : (i+2+1)%10 = (i%10+3)%10 := by omega
  have hd : (n-1-i)%10 = (n%10+19-i%10)%10 := by omega
  have he : (n-1-i+1)%10 = (n%10+20-i%10)%10 := by omega
  have hf : n%5 = n%10%5 := by omega
  simp only [tab, eig, adj, ha, hb, hc, hd, he, hf]
  generalize hr : i%10 = t at *
  have ht : t < 10 := by omega
  rcases hs with hs | hs | hs
  · have hz : n-1-i ≠ 0 := by omega
    rw [if_pos hs, if_neg hz]
    rcases hn with hn | hn | hn | hn | hn | hn <;>
      interval_cases t <;> norm_num [hn, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · have hz : n-1-i ≠ 0 := by omega
    have hh : ¬ i+2 < n := by omega
    have ht' : t = (n%10+8)%10 := by omega
    simp only [if_neg hh, if_neg hz, ht']
    rcases hn with hn | hn | hn | hn | hn | hn <;> norm_num [hn, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · have hz : n-1-i = 0 := by omega
    have hh : ¬ i+2 < n := by omega
    have ht' : t = (n%10+9)%10 := by omega
    simp only [if_neg hh, if_pos hz, ht']
    rcases hn with hn | hn | hn | hn | hn | hn <;> norm_num [hn, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem row_sum (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, M n i j * ent (n%5) (n-1-j.val) =
      pref (n%5) (i.val+1) +
        (if i.val+2 < n then ent (n%5) (i.val+2) else 0) := by
  rw [← (Fin.revPerm : Equiv.Perm (Fin n)).sum_comp]
  case hs =>
    intro j _
    simp
  simp only [Fin.revPerm_apply, Fin.val_rev, M]
  trans ∑ j : Fin n, ((if j.val < i.val+1 then ent (n%5) j.val else 0) +
                      (if j.val = i.val+2 then ent (n%5) j.val else 0))
  · apply Finset.sum_congr rfl
    intro j _
    have hj : j.val < n := j.isLt
    have h : n-1-(n-(j.val+1)) = j.val := by omega
    have h₁ : n ≤ i.val+(n-(j.val+1))+1 ↔ j.val < i.val+1 := by omega
    have h₂ : i.val+(n-(j.val+1))+3 = n ↔ j.val = i.val+2 := by omega
    simp only [h, h₁, h₂]
    by_cases a : j.val < i.val+1 <;> by_cases b : j.val = i.val+2 <;>
      simp_all <;> omega
  · rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j =>
      if j < i.val+1 then ent (n%5) j else 0)]
    congr 1
    · rw [← pref_sum]
      trans ∑ j ∈ Finset.range (i.val+1), (if j < i.val+1 then ent (n%5) j else 0)
      · symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        simpa using (if_neg (show ¬ j < i.val+1 by simpa using hj) :
          (if j < i.val+1 then ent (n%5) j else 0) = 0)
      · exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
    · rw [Fin.sum_univ_eq_sum_range (fun j =>
        if j = i.val+2 then ent (n%5) j else 0)]
      simp_rw [← Finset.sum_filter]
      by_cases h : i.val+2 < n
      · have hh : (Finset.range n).filter (fun j => j = i.val+2) = {i.val+2} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Finset.notMem_empty]; omega
        simp [hh, h]
      · have hh : (Finset.range n).filter (fun j => j = i.val+2) = ∅ := by
          ext j
          constructor
          · intro hj
            obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
            have hj' := Finset.mem_range.mp hj
            have he' : j = i.val+2 := he
            omega
          · intro hj
            exact (Finset.notMem_empty j hj).elim
        simp [hh, h]

private theorem has_root (n : ℕ) (hp : 1 ≤ n)
    (hn : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 3 ∨
          n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 8) :
    (M n).charpoly.IsRoot (eig n) := by
  let v : Fin n → ℚ := fun j => ent (n%5) (n-1-j.val)
  have hv : v ≠ 0 := by
    intro h
    have hz (j : Fin n) := congrFun h j
    have hr : n%5 = n%10%5 := by omega
    rcases hn with hn | hn | hn | hn | hn | hn
    all_goals
      first
      | have hh := hz ⟨n-1, by omega⟩
        have h₀ : n-1-(n-1) = 0 := by omega
        norm_num [v, h₀, hr, hn, ent, pref, tab, adj, Matrix.cons_val_zero, Matrix.cons_val_succ] at hh <;> contradiction
      | have hh := hz ⟨n-2, by omega⟩
        have h₀ : n-1-(n-2) = 1 := by omega
        norm_num [v, h₀, hr, hn, ent, pref, tab, adj, Matrix.cons_val_zero, Matrix.cons_val_succ] at hh
  have hmv : M n *ᵥ v = eig n • v := by
    funext i
    exact (row_sum n i).trans (row_id n i i.isLt hn)
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa only [Matrix.toLin'_apply] using hmv), hv⟩

private theorem two_irred : Irreducible (M 2).charpoly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    decide
  have ht : (M 2).trace = 1 := by
    have h₀ : M 2 0 0 = 0 := by norm_num [M]
    have h₁ : M 2 1 1 = 1 := by norm_num [M, Fin.val_one]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, h₀, h₁, zero_add]
  have hd : (M 2).det = -1 := by
    norm_num [Matrix.det_fin_two, M, Fin.val_one]
  intro x hx
  rw [Matrix.charpoly_fin_two, ht, hd, Polynomial.IsRoot.def] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hx
  have hs : IsSquare (5 : ℚ) := ⟨2*x-1, by nlinarith⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_natCast_iff.mp hs
  by_cases hk₂ : k ≤ 2
  · interval_cases k <;> norm_num at hk
  · have hk₃ : 3 ≤ k := by omega
    have hk₉ : 9 ≤ k*k := Nat.mul_le_mul hk₃ hk₃
    change 5 = k*k at hk
    rw [← hk] at hk₉
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a047211_c2.main := by
  refine ⟨?_, ?_, by change 2 % 5 = 2 ∨ 2 % 5 = 4; decide, two_irred⟩
  · intro n hn hi
    change n % 5 = 2 ∨ n % 5 = 4
    by_contra h
    have hr := has_root n (by omega) (by omega)
    apply hi.not_isRoot_of_natDegree_ne_one _ hr
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  · intro n hn
    constructor <;> intro h
    · simpa [eig, show n % 10 < 5 by omega] using has_root n hn (by omega)
    · simpa [eig, show ¬ n % 10 < 5 by omega] using has_root n hn (by omega)
