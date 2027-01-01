import OMAStatements.S_oeis_a123725_c2

open OMA.S_oeis_a123725_c2

private theorem pivot (s x : ℝ) (n k : ℕ) :
    q s x k (2^n) = base s x (k+n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, q]; simp
  | succ n ih =>
    rw [pow_succ, q, if_neg (by positivity), if_pos (by omega),
      show 2^n*2/2 = 2^n by omega, ih, show k+1+n = k+n.succ by omega]

private theorem mirror (s x : ℝ) (n k i : ℕ) (hi : 0 < i) (hl : i < 2^n) :
    q s x k (2^n+i) = -q s x k (2^n-i) := by
  induction n generalizing i k with
  | zero => simp at hl; omega
  | succ n ih =>
    rw [pow_succ] at hl ⊢
    conv => rhs; arg 1; rw [q]
    rw [q, if_neg (by omega), if_neg (show 2^n*2-i ≠ 0 by omega)]
    by_cases he : i % 2 = 0
    · rw [if_pos (by omega), if_pos (by omega),
        show (2^n*2+i)/2 = 2^n+i/2 by omega,
        show (2^n*2-i)/2 = 2^n-i/2 by omega]
      exact ih _ _ (by omega) (by omega)
    · rw [if_neg (show (2^n*2+i)%2 ≠ 0 by omega), if_neg (show (2^n*2-i)%2 ≠ 0 by omega)]
      split_ifs <;> first | omega | ring

private theorem folding (s x : ℝ) (n : ℕ) :
    block s x (n+1) = block s x n ++ [base s x n] ++ (block s x n).reverse.map Neg.neg := by
  have hp : 0 < 2^n := by positivity
  unfold block
  rw [show 2^(n+1)-1 = (2^n-1+1)+(2^n-1) by rw [pow_succ]; omega,
    ← List.range'_append, List.range'_concat, List.map_append, List.map_append,
    List.map_singleton, show 1 + 1*(2^n-1) = 2^n by omega, pivot, zero_add]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_map, List.length_range'] at hi
  simp only [List.getElem_map, List.getElem_range', List.getElem_reverse,
    List.length_map, List.length_range']
  rw [show 1+1*(2^n-1+1)+1*i = 2^n+(i+1) by omega,
    show 1+1*(2^n-1-1-i) = 2^n-(i+1) by omega]
  exact mirror s x n 0 _ (by omega) (by omega)

private theorem rev (l : List ℝ) :
    let M := tailMatrix l
    tailMatrix (l.reverse.map Neg.neg) =
      !![M.det * M 0 0, -M.det * M 1 0; -M.det * M 0 1, M.det * M 1 1] := by
  induction l with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [tailMatrix]
  | cons z l ih =>
    dsimp only at ih ⊢
    rw [List.reverse_cons, List.map_append, List.map_singleton,
      show ∀ a b, tailMatrix (a ++ b) = tailMatrix a * tailMatrix b from
        fun a b => by simp [tailMatrix], ih,
      show tailMatrix [-z] = !![-z, (1:ℝ); 1, 0] by simp [tailMatrix],
      show tailMatrix (z::l) = !![z, 1; 1, 0] * tailMatrix l by simp [tailMatrix],
      Matrix.det_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private theorem update (l : List ℝ) (z : ℝ) (h : (tailMatrix l).det ^ 2 = 1) :
    let M := tailMatrix l
    let B := tailMatrix (l ++ [z] ++ l.reverse.map Neg.neg)
    B.det = -1 ∧ B 0 0 = M.det*z*(M 0 0)^2 ∧ B 1 0 = M.det*z*M 0 0*M 1 0 + 1 := by
  dsimp only
  have app (a b) : tailMatrix (a ++ b) = tailMatrix a * tailMatrix b := by simp [tailMatrix]
  rw [app, app, show tailMatrix [z] = !![z, (1:ℝ); 1, 0] by simp [tailMatrix]]
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, rev]
    simp only [Matrix.det_fin_two] at h ⊢
    simp
    have h4 := congrArg (fun u : ℝ => u^2) h
    linear_combination -h4
  rw [rev]
  simp only [Matrix.det_fin_two] at h ⊢
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · ring
  · linear_combination h

private noncomputable def d (s x : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)^s / x^(2^n-1 : ℕ)

private theorem stepD (s x : ℝ) (hx : x ≠ 0) (n : ℕ) :
    (if n = 0 then (1:ℝ) else -1) * base s x n * d s x n ^ 2 = d s x (n+1) := by
  unfold d base
  rw [show 2^(n+1)-1 = (2^n-1)*2+1 by
        have : 0 < 2^n := by positivity
        rw [pow_succ]; omega, pow_succ x, pow_mul x, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
  push_cast
  rw [mul_comm (2:ℝ) s, Real.rpow_mul (by positivity), Real.rpow_two,
    show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
  have h : ((n:ℝ)+1)^s ≠ 0 := by positivity
  split <;> field_simp

private theorem computeBlock (s x : ℝ) (hx : x ≠ 0) (n : ℕ) :
    let M := tailMatrix (block s x n)
    M.det = (if n = 0 then 1 else -1) ∧ M 0 0 = d s x n ∧
      1 + M 1 0 / M 0 0 = ∑ k ∈ Finset.range (n+1), x^(2^k-1 : ℕ) / ((k:ℝ)+1)^s := by
  induction n with
  | zero => simp [block, tailMatrix, d]
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨hd, ha, hc⟩ := ih
    have h2 : (tailMatrix (block s x n)).det ^ 2 = 1 := by rw [hd]; split <;> norm_num
    obtain ⟨hd', ha', hc'⟩ := update (block s x n) (base s x n) h2
    rw [hd, ha, stepD s x hx] at ha'
    rw [folding, ha', hc', hd, ha, Finset.sum_range_succ, ← hc, ha]
    refine ⟨by simpa using hd', rfl, ?_⟩
    have nz (m : ℕ) : d s x m ≠ 0 := by unfold d; positivity
    rw [show x^(2^(n+1)-1 : ℕ) / (((n+1:ℕ):ℝ)+1)^s = 1 / d s x (n+1) by
      unfold d; rw [one_div, inv_div]]
    have e := stepD s x hx n
    have h0 := nz n
    have h1 := nz (n+1)
    field_simp
    linear_combination (tailMatrix (block s x n) 1 0) * e

theorem OMA.solution : type_of% @OMA.S_oeis_a123725_c2.main := by
  intro s x hx n
  obtain ⟨_, ha, hc⟩ := computeBlock s x hx n
  exact ⟨by rw [ha]; unfold d; positivity, hc⟩
