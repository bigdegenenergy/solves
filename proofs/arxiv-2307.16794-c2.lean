import OMAStatements.S_arxiv_2307_16794_c2

open OMA.S_arxiv_2307_16794_c2

namespace OMA.P_arxiv_2307_16794_c2

open scoped BigOperators Polynomial

/-- the path `t + k`, with `k` extended by zero -/
def vv {r : ℕ} (t : Fin (r + 1) → ℤ) (k : Fin r →₀ ℕ) : Fin (r + 1) → ℤ := fun j =>
  t j + (Fin.snoc (fun l : Fin r => (k l : ℤ)) 0 : Fin (r + 1) → ℤ) j

/-- product of the h over the runs -/
def hh {A : Type} [CommRing A] (h : ℤ → A) {r : ℕ} (t : Fin (r + 1) → ℤ) (k : Fin r →₀ ℕ) : A :=
  ∏ i, h (run (vv t k) i)

lemma run_nonneg {A : Type} [CommRing A] {h : ℤ → A} (hneg : ∀ a : ℤ, a < 0 → h a = 0) {r : ℕ}
    {t : Fin (r + 1) → ℤ} {k : Fin r →₀ ℕ} (H : hh h t k ≠ 0) (i) : 0 ≤ run (vv t k) i := by
  by_contra hc
  exact H (Finset.prod_eq_zero (Finset.mem_univ i) (hneg _ (not_le.1 hc)))

lemma mono_of_run {r : ℕ} {y : Fin (r + 1) → ℤ} (H : ∀ i, 0 ≤ run y i) : Monotone y := by
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  have := H i.succ
  simp only [run, Fin.cases_succ] at this
  linarith

/-- Jacobi-Trudi determinant for a general sequence. -/
def JT {A : Type} [CommRing A] (h : ℤ → A) {n : ℕ} (γ : Fin n → ℤ) : A :=
  Matrix.det (Matrix.of fun i j : Fin n => h (γ i - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)))

/-- coefficient of a determinant of power series given by rows -/
lemma coeff_det_mk {A : Type} [CommRing A] {n : ℕ} (f : Fin n → Fin n → ℕ → A) (d : ℕ) :
    PowerSeries.coeff d (Matrix.det (Matrix.of fun i j => PowerSeries.mk (f i j))) =
      ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d,
        Matrix.det (Matrix.of fun i j => f i j (l i)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply', map_sum]
  simp_rw [← Matrix.det_transpose (Matrix.of fun i j => f i j _), Matrix.det_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ((Equiv.Perm.sign σ : ℤ) : PowerSeries A) =
      PowerSeries.C ((Equiv.Perm.sign σ : ℤ) : A) := by simp
  rw [h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_prod, Finset.mul_sum]
  simp [Matrix.transpose_apply]

/-- extension of mu by a zero part -/
def ext0 {n : ℕ} (μ : Fin n → ℕ) : Fin (n + 1) → ℕ := Fin.snoc μ 0

/-- the horizontal strip condition -/
def Inter {n : ℕ} (μ : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) : Prop :=
  (∀ i, ext0 μ i ≤ lam i) ∧ ∀ i : Fin n, lam i.succ ≤ μ i

lemma ext0_castSucc {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) : ext0 μ i.castSucc = μ i := by
  simp [ext0]
lemma ext0_last {n : ℕ} (μ : Fin n → ℕ) : ext0 μ (Fin.last n) = 0 := by
  simp [ext0]


lemma ext0_succ_le {n : ℕ} (μ : Fin n → ℕ) (hμ : Antitone μ) (i : Fin n) :
    ext0 μ i.succ ≤ μ i := by
  by_cases h : (i : ℕ) + 1 < n
  · have : i.succ = (⟨i + 1, h⟩ : Fin n).castSucc := by ext; simp
    rw [this, ext0_castSucc]
    exact hμ (by simp [Fin.le_def])
  · have : i.succ = Fin.last n := by ext; simp; omega
    rw [this, ext0_last]; exact Nat.zero_le _

section Pieri
variable {A : Type} [CommRing A] (h : ℤ → A)

noncomputable def Hm {n : ℕ} (μ : Fin n → ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries A) :=
  Matrix.of fun i j => PowerSeries.mk fun l =>
    if ext0 μ i ≤ l then h ((l : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) else 0

open Classical in
noncomputable def Bm {n : ℕ} (μ : Fin n → ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries A) :=
  Matrix.of fun i j => PowerSeries.mk fun l =>
    if ext0 μ i ≤ l ∧ (∀ k : Fin n, i = k.succ → l ≤ μ k) then
      h ((l : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) else 0

noncomputable def Km {n : ℕ} (μ : Fin n → ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries A) :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => PowerSeries A) (Hm h μ i (Fin.last n))
    (fun j' : Fin n => PowerSeries.X ^ (ext0 μ i) *
      PowerSeries.C (h ((ext0 μ i : ℤ) - ((i : ℕ) : ℤ) + ((j' : ℕ) : ℤ)))) j

lemma det_Hm_eq_Bm {n : ℕ} (μ : Fin n → ℕ) (hμ : Antitone μ) :
    (Hm h μ).det = (Bm h μ).det := by
  refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => PowerSeries.X) ?_ ?_
  · intro j
    ext l
    simp [Hm, Bm, Fin.succ_ne_zero, eq_comm]
  · intro i j
    have hi := ext0_succ_le μ hμ i
    ext l
    rcases l with _ | l
    · simp [Hm, Bm]
    · rw [map_add, PowerSeries.coeff_succ_X_mul]
      simp only [Hm, Bm, Matrix.of_apply, PowerSeries.coeff_mk, ext0_castSucc, Fin.succ_inj,
        forall_eq', Fin.val_succ, Fin.val_castSucc]
      have e : ((l + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) + ((j : ℕ) : ℤ) = (l : ℤ) - (i : ℕ) + (j : ℕ) := by
        push_cast; ring
      rw [e]
      by_cases h1 : μ i ≤ l
      · rw [if_pos (by omega), if_neg (by omega), if_pos h1, zero_add]
      · by_cases h2 : ext0 μ i.succ ≤ l + 1
        · rw [if_pos h2, if_pos ⟨h2, by omega⟩, if_neg h1, add_zero]
        · rw [if_neg h2, if_neg (by tauto), if_neg h1, add_zero]

lemma Hm_col {n : ℕ} (μ : Fin n → ℕ) (i : Fin (n + 1)) (j : Fin n) :
    Hm h μ i j.castSucc = Km h μ i j.castSucc + PowerSeries.X * Hm h μ i j.succ := by
  ext l
  rw [map_add]
  simp only [Km, Matrix.of_apply, Fin.lastCases_castSucc, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_X_pow]
  rcases l with _ | l
  · simp only [Hm, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, add_zero]
    by_cases h1 : ext0 μ i = 0
    · simp [h1]
    · rw [if_neg (by omega), if_neg (by omega), zero_mul]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [Hm, Matrix.of_apply, PowerSeries.coeff_mk, Fin.val_succ, Fin.val_castSucc]
    have e : ((l + 1 : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) = (l : ℤ) - (i : ℕ) + ((j + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e]
    by_cases h1 : ext0 μ i ≤ l
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1, zero_mul, zero_add]
    · by_cases h2 : l + 1 = ext0 μ i
      · rw [if_pos (by omega), if_pos h2, if_neg h1, ← h2, ← e]; simp
      · rw [if_neg (by omega), if_neg h2, if_neg h1]; simp

lemma det_Hm_eq_Km {n : ℕ} (μ : Fin n → ℕ) : (Hm h μ).det = (Km h μ).det := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (Hm h μ),
    ← Matrix.det_submatrix_equiv_self Fin.revPerm (Km h μ)]
  refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => PowerSeries.X) ?_ ?_
  · intro i
    simp [Km]
  · intro i j
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc]
    exact Hm_col h μ _ _

lemma det_Km (hneg : ∀ a : ℤ, a < 0 → h a = 0) {n : ℕ} (μ : Fin n → ℕ) :
    (Km h μ).det = PowerSeries.X ^ (∑ i, μ i) *
      (PowerSeries.C (JT h fun i => (μ i : ℤ)) * PowerSeries.mk fun l => h l) := by
  rw [Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  have h0 : ∀ j : Fin n, Km h μ (Fin.last n) j.castSucc = 0 := by
    intro j
    simp only [Km, Matrix.of_apply, Fin.lastCases_castSucc, ext0_last, Fin.val_last]
    rw [hneg _ (by have := j.2; push_cast; omega)]; simp
  have h1 : Km h μ (Fin.last n) (Fin.last n) = PowerSeries.mk fun l => h l := by
    simp [Km, Hm, ext0_last]
  have h2 : ((Km h μ).submatrix (Fin.last n).succAbove (Fin.last n).succAbove) =
      Matrix.of fun i j => PowerSeries.X ^ (μ i) *
        ((PowerSeries.C : A →+* PowerSeries A).mapMatrix
          (Matrix.of fun i j : Fin n => h ((μ i : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)))) i j := by
    ext1 i j
    simp [Km, ext0_castSucc]
  rw [h2, Matrix.det_mul_column, h1, ← RingHom.map_det, Finset.prod_pow_eq_pow_sum]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul, JT, Fin.val_last]
  ring

open Classical in
theorem pieri (hneg : ∀ a : ℤ, a < 0 → h a = 0) {n : ℕ} (μ : Fin n → ℕ) (hμ : Antitone μ) (a : ℕ) :
    JT h (fun i => (μ i : ℤ)) * h a =
      ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) (∑ i, μ i + a),
        if Inter μ l then JT h (fun i => (l i : ℤ)) else 0 := by
  have H := congrArg (PowerSeries.coeff (∑ i, μ i + a))
    ((det_Km h hneg μ).symm.trans ((det_Hm_eq_Km h μ).symm.trans (det_Hm_eq_Bm h μ hμ)))
  rw [add_comm, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at H
  rw [H, Bm, coeff_det_mk, add_comm a]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hI
  · unfold JT
    congr 1
    ext1 i j
    simp only [Matrix.of_apply]
    rw [if_pos ⟨hI.1 i, by rintro k rfl; exact hI.2 k⟩]
  · have : ∃ i, ¬ (ext0 μ i ≤ l i ∧ (∀ k : Fin n, i = k.succ → l i ≤ μ k)) := by
      by_contra hc
      push Not at hc
      exact hI ⟨fun i => (hc i).1, fun i => (hc i.succ).2 i rfl⟩
    obtain ⟨i, hi⟩ := this
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.of_apply]
    rw [if_neg hi]

open Classical in
noncomputable def parts (m n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter fun lam =>
    Antitone lam ∧ ∑ i, lam i = m

lemma mem_parts {m n : ℕ} (l : Fin n → ℕ) : l ∈ parts m n ↔ Antitone l ∧ ∑ i, l i = m := by
  classical
  simp only [parts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨_, h2⟩ i
  have := Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma Inter.antitone {n : ℕ} {μ : Fin n → ℕ} {l : Fin (n + 1) → ℕ} (hI : Inter μ l) : Antitone l := by
  refine Fin.antitone_iff_succ_le.2 fun i => (hI.2 i).trans ?_
  have := hI.1 i.castSucc
  rwa [ext0_castSucc] at this

open Classical in
theorem pieri' (hneg : ∀ a : ℤ, a < 0 → h a = 0) {n m : ℕ} (μ : Fin n → ℕ) (hμ : μ ∈ parts m n) (a : ℕ) :
    JT h (fun i => (μ i : ℤ)) * h a =
      ∑ l ∈ parts (m + a) (n + 1), if Inter μ l then JT h (fun i => (l i : ℤ)) else 0 := by
  obtain ⟨h1, h2⟩ := (mem_parts _).1 hμ
  rw [pieri h hneg μ h1 a, h2]
  symm
  refine Finset.sum_of_injOn (fun l => Finsupp.equivFunOnFinite.symm l)
    (Finsupp.equivFunOnFinite.symm.injective.injOn) ?_ ?_ ?_
  · intro l hl
    have := ((mem_parts _).1 hl).2
    simp [Finset.mem_finsuppAntidiag, this]
  · intro l hl hn
    refine if_neg fun hI => hn ⟨l, ?_, by ext; simp⟩
    rw [Finset.mem_coe, mem_parts]
    exact ⟨hI.antitone, (Finset.mem_finsuppAntidiag.1 hl).1⟩
  · intro l _; simp

end Pieri

theorem kostka {n : ℕ} (γ : Fin n → ℕ) : ∃ K : (Fin n → ℕ) → ℕ,
    ∀ (A : Type) [CommRing A] (h : ℤ → A), (∀ a : ℤ, a < 0 → h a = 0) →
      ∏ i, h (γ i) = ∑ l ∈ parts (∑ i, γ i) n, (K l : A) * JT h (fun i => (l i : ℤ)) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun A _ h _ => ?_⟩
    have : parts (∑ i, γ i) 0 = {![]} := by
      ext l; simp [mem_parts, Subsingleton.elim l ![], Antitone]
    rw [this]; simp [JT]
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih (fun i => γ i.castSucc)
    refine ⟨fun l => ∑ μ ∈ parts (∑ i : Fin n, γ i.castSucc) n, if Inter μ l then K μ else 0, ?_⟩
    intro A _ h hneg
    rw [Fin.prod_univ_castSucc, hK A h hneg, Finset.sum_mul, Fin.sum_univ_castSucc]
    simp_rw [Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [mul_assoc, pieri' h hneg μ hμ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp


lemma partial_le {r : ℕ} (σ : Equiv.Perm (Fin (r + 1))) (l : Fin (r + 1)) :
    ∑ i ∈ Finset.univ.filter (· ≤ l), (i : ℕ) ≤ ∑ i ∈ Finset.univ.filter (· ≤ l), (σ i : ℕ) := by
  have h : Antivary (fun i : Fin (r + 1) => if i ≤ l then 1 else 0) (fun i : Fin (r + 1) => (i : ℕ)) := by
    intro i j hij
    have hij' : i < j := hij
    dsimp only
    split_ifs with h1 h2 <;> simp
    exact h2 (hij'.le.trans h1)
  have := h.sum_smul_le_sum_smul_comp_perm (σ := σ)
  simpa [Finset.sum_filter] using this

noncomputable def ee {r : ℕ} (σ : Equiv.Perm (Fin (r + 1))) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l =>
    ∑ i ∈ Finset.univ.filter (· ≤ l.castSucc), (σ i : ℕ) -
      ∑ i ∈ Finset.univ.filter (· ≤ l.castSucc), (i : ℕ)

lemma snoc_ee {r : ℕ} (σ : Equiv.Perm (Fin (r + 1))) (k : Fin r →₀ ℕ) (j : Fin (r + 1)) :
    (Fin.snoc (fun l : Fin r => ((k + ee σ) l : ℤ)) 0 : Fin (r + 1) → ℤ) j =
      (Fin.snoc (fun l : Fin r => (k l : ℤ)) 0 : Fin (r + 1) → ℤ) j +
        ∑ i ∈ Finset.univ.filter (· ≤ j), ((σ i : ℕ) - (i : ℕ) : ℤ) := by
  rw [Finset.sum_sub_distrib]
  induction j using Fin.lastCases with
  | last =>
    have : Finset.univ.filter (· ≤ Fin.last r) = Finset.univ := by ext; simp [Fin.le_last]
    rw [this, Equiv.sum_comp σ (fun i : Fin (r + 1) => ((i : ℕ) : ℤ))]
    simp
  | cast l =>
    have h := partial_le σ l.castSucc
    simp only [Fin.snoc_castSucc, Finsupp.add_apply, ee, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Nat.cast_add, Nat.cast_sub h]
    push_cast; ring

lemma run_ee {r : ℕ} (t : Fin (r + 1) → ℤ) (σ : Equiv.Perm (Fin (r + 1))) (k : Fin r →₀ ℕ)
    (i : Fin (r + 1)) :
    run (vv t (k + ee σ)) i = run (vv t k) i - ((i : ℕ) : ℤ) + ((σ i : ℕ) : ℤ) := by
  induction i using Fin.cases with
  | zero =>
    have : Finset.univ.filter (· ≤ (0 : Fin (r + 1))) = {0} := by ext; simp
    simp only [run, Fin.cases_zero, vv, snoc_ee, this, Finset.sum_singleton]
    ring
  | succ i =>
    have : Finset.univ.filter (· ≤ i.succ) = insert i.succ (Finset.univ.filter (· ≤ i.castSucc)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
    simp only [run, Fin.cases_succ, vv, snoc_ee, this]
    rw [Finset.sum_insert (by simp [Fin.le_def])]
    ring

lemma JT_expand {A : Type} [CommRing A] (h : ℤ → A) {r : ℕ} (t : Fin (r + 1) → ℤ) (k : Fin r →₀ ℕ) :
    JT h (run (vv t k)) = ∑ σ : Equiv.Perm (Fin (r + 1)),
      ((Equiv.Perm.sign σ : ℤ) : A) * hh h t (k + ee σ) := by
  rw [JT, ← Matrix.det_transpose, Matrix.det_apply']
  simp [hh, run_ee, Matrix.transpose_apply]

section Vander
variable {R : Type} [CommRing R]

noncomputable def ww (R : Type) [CommRing R] {r : ℕ} (i : Fin (r + 1)) : MvPowerSeries (Fin r) R :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin r => i ≤ l.castSucc), MvPowerSeries.X l

lemma ratio_mul_ww {r : ℕ} {i j : Fin (r + 1)} (hij : i < j) : ww R j * ratio R i j = ww R i := by
  rw [ww, ww, ratio, ← Finset.prod_union]
  · congr 1
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at *
    omega
  · rw [Finset.disjoint_filter]
    intro l _ h1 h2
    exact absurd h2.2 (not_lt.2 h1)

lemma prod_ww {r : ℕ} (f : Fin (r + 1) → ℕ) :
    ∏ i, ww R i ^ f i = ∏ l : Fin r, MvPowerSeries.X l ^ ∑ i ∈ Finset.univ.filter (· ≤ l.castSucc), f i := by
  simp_rw [ww, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_comm' ?_
  simp

lemma prod_X_pow {r : ℕ} (e : Fin r →₀ ℕ) :
    ∏ l, (MvPowerSeries.X l : MvPowerSeries (Fin r) R) ^ e l = MvPowerSeries.monomial e 1 := by
  rw [MvPowerSeries.monomial_eq', Finsupp.prod_fintype _ _ (by simp)]
  simp

lemma vander [IsDomain R] (r : ℕ) :
    ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (1 - ratio R i j) =
      ∑ σ : Equiv.Perm (Fin (r + 1)), ((Equiv.Perm.sign σ : ℤ) : MvPowerSeries (Fin r) R) *
        MvPowerSeries.monomial (ee σ) 1 := by
  have h1 := Matrix.det_vandermonde (fun i => ww R (r := r) i)
  have h2 : ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (ww R j - ww R i) =
      (∏ i : Fin (r + 1), ww R i ^ (i : ℕ)) * ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (1 - ratio R i j) := by
    have h3 : ∏ i : Fin (r + 1), ww R i ^ (i : ℕ) = ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, ww R j := by
      rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j) (by simp)]
      simp
    rw [h3, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [mul_sub, mul_one, ratio_mul_ww (Finset.mem_Ioi.1 hj)]
  have h0 : (∏ i : Fin (r + 1), ww R i ^ (i : ℕ)) ≠ 0 := by
    rw [prod_ww]
    refine Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ ?_
    intro hx
    have := congrArg (MvPowerSeries.coeff (Finsupp.single l 1)) hx
    simp at this
  refine mul_left_cancel₀ h0 ?_
  rw [← h2, ← h1, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [prod_ww, prod_ww, ← prod_X_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_add]
  congr 1
  have := partial_le σ l.castSucc
  simp only [ee, Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

end Vander

theorem cancel {R A : Type} [CommRing R] [IsDomain R] [CommRing A] (φ : R →+* A) (h : ℤ → A) {r : ℕ}
    (t : Fin (r + 1) → ℤ) (B : Fin r →₀ ℕ) (hB : ∀ k, ¬ k ≤ B → hh h t k = 0)
    (S G : MvPowerSeries (Fin r) R)
    (hS : S * ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (1 - ratio R i j) = G) :
    ∑ b ∈ Finset.Iic B, φ (MvPowerSeries.coeff b S) * JT h (run (vv t b)) =
      ∑ k ∈ Finset.Iic B, φ (MvPowerSeries.coeff k G) * hh h t k := by
  classical
  subst hS
  set P := ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (1 - ratio R i j) with hP
  have h1 : ∀ b, JT h (run (vv t b)) =
      ∑ a ∈ Finset.Iic B, φ (MvPowerSeries.coeff a P) * hh h t (b + a) := by
    intro b
    rw [JT_expand, hP, vander]
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 : ((Equiv.Perm.sign σ : ℤ) : MvPowerSeries (Fin r) R) =
      MvPowerSeries.C ((Equiv.Perm.sign σ : ℤ) : R) := by simp
    simp_rw [h2, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    by_cases hm : ee σ ≤ B
    · rw [Finset.sum_eq_single_of_mem (ee σ) (Finset.mem_Iic.2 hm)]
      · simp
      · intro a _ ha; simp [ha]
    · rw [hB _ (fun hc => hm (le_trans le_add_self hc)), mul_zero]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have : a ≠ ee σ := by rintro rfl; exact hm (Finset.mem_Iic.1 ha)
      simp [this]
  simp_rw [h1, Finset.mul_sum, MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  rw [← Finset.sum_product', Finset.sum_sigma']
  symm
  refine Finset.sum_of_injOn (fun x => x.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, x⟩ ha ⟨b, y⟩ hb hxy
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
    simp only at hxy
    subst hxy
    have : a = b := ha.2.symm.trans hb.2
    subst this; rfl
  · rintro ⟨a, x⟩ ha
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_Iic] at ha
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
    exact ⟨le_trans (ha.2 ▸ le_self_add) ha.1, le_trans (ha.2 ▸ le_add_self) ha.1⟩
  · intro x _ hx
    have : ¬ (x.1 + x.2 ≤ B) := fun hc => hx ⟨⟨x.1 + x.2, x⟩, by simp [hc], rfl⟩
    rw [hB _ this]; simp
  · rintro ⟨a, x⟩ ha
    have h2 := (Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_sigma.1 ha).2)
    simp only at h2
    simp only [map_mul, h2, mul_assoc]

section Geom
variable {R : Type} [CommRing R] {r : ℕ}

lemma geom_mul {f : MvPowerSeries (Fin r) R} (hf : MvPowerSeries.constantCoeff f = 0) :
    (1 - f) * geom f = 1 :=
  MvPowerSeries.mul_invOfUnit _ _ (by simp [hf])

lemma coeff_geom (c : R) (l : Fin r) (v : Fin r →₀ ℕ) :
    MvPowerSeries.coeff v (geom (MvPowerSeries.C c * MvPowerSeries.X l)) =
      if v = Finsupp.single l (v l) then c ^ (v l) else 0 := by
  classical
  let D : MvPowerSeries (Fin r) R := fun v => if v = Finsupp.single l (v l) then c ^ (v l) else 0
  have hDc : ∀ v, MvPowerSeries.coeff v D = if v = Finsupp.single l (v l) then c ^ (v l) else 0 :=
    fun v => rfl
  have hm : (MvPowerSeries.C c * MvPowerSeries.X l : MvPowerSeries (Fin r) R) =
      MvPowerSeries.monomial (Finsupp.single l 1) c := by
    rw [MvPowerSeries.X_def, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial]; simp
  have hD : D * (1 - MvPowerSeries.C c * MvPowerSeries.X l) = 1 := by
    ext v
    rw [mul_sub, mul_one, map_sub, hm, MvPowerSeries.coeff_mul_monomial, hDc, MvPowerSeries.coeff_one]
    by_cases hv : v = Finsupp.single l (v l)
    · obtain ⟨n, hn⟩ : ∃ n, v = Finsupp.single l n := ⟨_, hv⟩
      subst hn
      rcases n with _ | n
      · simp
      · have h1 : Finsupp.single l (n + 1) - Finsupp.single l 1 = Finsupp.single l n := by
          ext a; by_cases ha : a = l <;> simp [ha, Finsupp.single_apply]
        have h2 : Finsupp.single l 1 ≤ Finsupp.single l (n + 1) := by simp
        rw [if_pos h2, h1, hDc]
        simp [pow_succ]
    · have h0 : v ≠ 0 := by rintro rfl; simp at hv
      rw [if_neg hv, if_neg h0]
      split_ifs with h1
      · rw [hDc, if_neg, zero_mul, sub_zero]
        intro hc
        apply hv
        have h3 : v = (v - Finsupp.single l 1) + Finsupp.single l 1 := (tsub_add_cancel_of_le h1).symm
        rw [hc, ← Finsupp.single_add] at h3
        have h4 := congrArg (fun w => w l) h3
        simp only [Finsupp.single_eq_same] at h4
        rw [h4]; exact h3
      · simp
  have hg := geom_mul (f := (MvPowerSeries.C c * MvPowerSeries.X l : MvPowerSeries (Fin r) R)) (by simp)
  have : geom (MvPowerSeries.C c * MvPowerSeries.X l) = D := by
    calc _ = D * (1 - MvPowerSeries.C c * MvPowerSeries.X l) * geom (MvPowerSeries.C c * MvPowerSeries.X l) := by
          rw [hD, one_mul]
      _ = D := by rw [mul_assoc, hg, mul_one]
  rw [this, hDc]

lemma coeff_prod_geom (c : Fin r → R) (k : Fin r →₀ ℕ) :
    MvPowerSeries.coeff k (∏ l, geom (MvPowerSeries.C (c l) * MvPowerSeries.X l)) = ∏ l, c l ^ k l := by
  classical
  rw [MvPowerSeries.coeff_prod]
  let L : Fin r →₀ (Fin r →₀ ℕ) := Finsupp.equivFunOnFinite.symm fun i => Finsupp.single i (k i)
  have hL : ∀ i, L i = Finsupp.single i (k i) := fun i => rfl
  rw [Finset.sum_eq_single L]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [coeff_geom, hL]; simp
  · intro x hx hne
    by_contra hc
    apply hne
    have h1 : ∀ i, x i = Finsupp.single i (x i i) := by
      intro i
      by_contra hi
      exact hc (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [coeff_geom, if_neg hi]))
    have h2 := (Finset.mem_finsuppAntidiag.1 hx).1
    ext1 i
    rw [hL, h1 i]
    congr 1
    rw [← h2, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · intro b _ hb
      rw [h1 b]; simp [hb]
    · simp
  · intro hn
    exfalso; apply hn
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    ext i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [hL]
    · intro b _ hb; simp [hL, hb]
    · simp

lemma const_ratio {i j : Fin (r + 1)} (hij : i < j) :
    MvPowerSeries.constantCoeff (ratio R i j) = 0 := by
  rw [ratio, map_prod]
  have hi : (i : ℕ) < r := by have := j.2; have : (i : ℕ) < j := hij; omega
  refine Finset.prod_eq_zero (i := ⟨i, hi⟩) ?_ (by simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, Fin.val_castSucc]
  exact ⟨le_rfl, hij⟩

end Geom

lemma map_geom_mul {R R' : Type} [CommRing R] [CommRing R'] (ev : R →+* R') {r : ℕ}
    {f : MvPowerSeries (Fin r) R} (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.map ev (geom f) * (1 - MvPowerSeries.map ev f) = 1 := by
  have := congrArg (MvPowerSeries.map ev) (geom_mul hf)
  rw [map_mul, map_sub, map_one] at this
  rw [mul_comm]; exact this

lemma map_geom {R R' : Type} [CommRing R] [CommRing R'] (ev : R →+* R') {r : ℕ}
    {f : MvPowerSeries (Fin r) R} (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.map ev (geom f) = geom (MvPowerSeries.map ev f) := by
  have h1 := map_geom_mul ev hf
  have h2 := geom_mul (f := MvPowerSeries.map ev f) (by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_zero])
  calc _ = MvPowerSeries.map ev (geom f) * ((1 - MvPowerSeries.map ev f) * geom (MvPowerSeries.map ev f)) := by
        rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

lemma map_ratio {R R' : Type} [CommRing R] [CommRing R'] (ev : R →+* R') {r : ℕ} (i j : Fin (r + 1)) :
    MvPowerSeries.map ev (ratio R i j) = ratio R' i j := by
  simp [ratio, map_prod, MvPowerSeries.map_X]

open Classical in
lemma series_mul {m r : ℕ} (C : MonotoneCurve m (r + 1)) :
    MvPowerSeries.map (Polynomial.evalRingHom (1 : ℤ[X]))
        (series (Polynomial.C Polynomial.X : ℤ[X][X]) (Polynomial.X : ℤ[X][X]) C) *
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (1 - ratio ℤ[X] i j) =
    ∏ l : Fin r, geom (MvPowerSeries.C (if MeetsHeight C ((l : ℕ) + 1) then (0 : ℤ[X]) else Polynomial.X) *
      MvPowerSeries.X l) := by
  rw [series, map_mul, map_prod, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : ∀ i : Fin (r + 1), (MvPowerSeries.map (Polynomial.evalRingHom (1 : ℤ[X]))
      (∏ j ∈ Finset.Ioi i,
      ((1 - MvPowerSeries.C ((Polynomial.C Polynomial.X : ℤ[X][X]) * (Polynomial.X : ℤ[X][X])) * ratio ℤ[X][X] i j) *
        geom (MvPowerSeries.C (Polynomial.C Polynomial.X : ℤ[X][X]) * ratio ℤ[X][X] i j) *
          geom (MvPowerSeries.C (Polynomial.X : ℤ[X][X]) * ratio ℤ[X][X] i j)))) *
      ∏ j ∈ Finset.Ioi i, (1 - ratio ℤ[X] i j) = 1 := by
    intro i
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j hj => ?_
    have hr := const_ratio (R := ℤ[X][X]) (Finset.mem_Ioi.1 hj)
    have a1 := map_geom_mul (Polynomial.evalRingHom (1 : ℤ[X]))
      (f := MvPowerSeries.C (Polynomial.C Polynomial.X : ℤ[X][X]) * ratio ℤ[X][X] i j) (by simp [hr])
    have a2 := map_geom_mul (Polynomial.evalRingHom (1 : ℤ[X]))
      (f := MvPowerSeries.C (Polynomial.X : ℤ[X][X]) * ratio ℤ[X][X] i j) (by simp [hr])
    simp only [map_mul, map_sub, map_one, MvPowerSeries.map_C, map_ratio, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul, mul_one, one_mul] at a1 a2 ⊢
    linear_combination (MvPowerSeries.map (Polynomial.evalRingHom (1 : ℤ[X]))
      (geom (MvPowerSeries.C (Polynomial.X : ℤ[X][X]) * ratio ℤ[X][X] i j)) * (1 - ratio ℤ[X] i j)) * a1 + a2
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hM
  · have := geom_mul (R := ℤ[X]) (r := r) (f := 0) (by simp)
    simp only [sub_zero, one_mul] at this
    simp [this]
  · rw [map_geom _ (by simp)]
    simp [MvPowerSeries.map_X]

section Curve
variable {m r : ℕ} (C : MonotoneCurve m (r + 1))

lemma top_spec (j : Fin (r + 1)) : topPath C j ≤ m ∧ ((j : ℕ) : ℝ) + 1 ≤ C.toFun (topPath C j) := by
  have : (topPath C j) ∈ {x : ℕ | x ≤ m ∧ ((j : ℕ) : ℝ) + 1 ≤ C.toFun x} := by
    refine Nat.sInf_mem ⟨m, le_rfl, ?_⟩
    rw [C.map_end]
    have := j.2
    exact_mod_cast this
  exact this

lemma top_le {j : Fin (r + 1)} {x : ℕ} (hx : x ≤ m) (h : ((j : ℕ) : ℝ) + 1 ≤ C.toFun x) :
    topPath C j ≤ x := Nat.sInf_le ⟨hx, h⟩

lemma C_le {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) : C.toFun x ≤ C.toFun y ↔ x ≤ y := by
  rw [C.strictMonoOn.le_iff_le ⟨by positivity, by exact_mod_cast hx⟩ ⟨by positivity, by exact_mod_cast hy⟩]
  exact Nat.cast_le

lemma top_last : topPath C (Fin.last r) = m := by
  have h := top_spec C (Fin.last r)
  refine le_antisymm h.1 ((C_le C le_rfl h.1).1 ?_)
  rw [C.map_end]
  simpa using h.2

lemma top_meets {j : Fin (r + 1)} {p : ℕ} (hp : p ≤ m) (h : C.toFun p = ((j : ℕ) + 1 : ℕ)) :
    topPath C j = p := by
  have hs := top_spec C j
  refine le_antisymm (top_le C hp (by rw [h]; push_cast; exact le_rfl)) ((C_le C hp hs.1).1 ?_)
  rw [h]; push_cast; exact hs.2

lemma vv_last (k : Fin r →₀ ℕ) : vv (fun j => (topPath C j : ℤ)) k (Fin.last r) = m := by
  simp [vv, top_last]

noncomputable def BB (m r : ℕ) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => m

lemma hh_zero {A : Type} [CommRing A] {h : ℤ → A} (hneg : ∀ a : ℤ, a < 0 → h a = 0)
    (k : Fin r →₀ ℕ) (hk : ¬ k ≤ BB m r) : hh h (fun j => (topPath C j : ℤ)) k = 0 := by
  by_contra H
  apply hk
  intro l
  have h1 := mono_of_run (run_nonneg hneg H) (Fin.le_last l.castSucc)
  rw [vv_last] at h1
  simp only [vv, Fin.snoc_castSucc] at h1
  simp only [BB, Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

lemma mem_below {y : Fin (r + 1) → ℕ} : y ∈ pathsBelow C ↔ (∀ j, y j ≤ m) ∧
    Monotone y ∧ (∀ j : Fin (r + 1), ((j : ℕ) : ℝ) + 1 ≤ C.toFun (y j)) ∧
      ∀ p j : ℕ, p ≤ m → C.toFun p = j → PassesThrough y p j := by
  simp [pathsBelow, Fintype.mem_piFinset, Nat.lt_succ_iff]

lemma below_last {y : Fin (r + 1) → ℕ} (hy : y ∈ pathsBelow C) : y (Fin.last r) = m := by
  obtain ⟨h1, _, h3, _⟩ := (mem_below C).1 hy
  refine le_antisymm (h1 _) ?_
  have := top_le C (h1 (Fin.last r)) (h3 (Fin.last r))
  rwa [top_last] at this

noncomputable def kk (y : Fin (r + 1) → ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => y l.castSucc - topPath C l.castSucc

lemma vv_kk {y : Fin (r + 1) → ℕ} (hy : y ∈ pathsBelow C) :
    vv (fun j => (topPath C j : ℤ)) (kk C y) = fun j => (y j : ℤ) := by
  obtain ⟨h1, _, h3, _⟩ := (mem_below C).1 hy
  funext j
  induction j using Fin.lastCases with
  | last => rw [vv_last, below_last C hy]
  | cast l =>
    have := top_le C (h1 l.castSucc) (h3 l.castSucc)
    simp only [vv, Fin.snoc_castSucc, kk, Finsupp.equivFunOnFinite_symm_apply_apply]
    omega

lemma area_kk {y : Fin (r + 1) → ℕ} (hy : y ∈ pathsBelow C) :
    area m (topPath C) - area m y = ∑ l, kk C y l := by
  obtain ⟨h1, _, h3, _⟩ := (mem_below C).1 hy
  have h : area m (topPath C) = area m y + ∑ j, (y j - topPath C j) := by
    rw [area, area, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := top_le C (h1 j) (h3 j)
    have := h1 j
    omega
  rw [h, Nat.add_sub_cancel_left, Fin.sum_univ_castSucc, below_last C hy, top_last]
  simp [kk]

open Classical in
theorem final {A : Type} [CommRing A] (φ : ℤ[X] →+* A) {h : ℤ → A} (h0 : h 0 = 1)
    (hneg : ∀ a : ℤ, a < 0 → h a = 0) :
    ∑ k ∈ Finset.Iic (BB m r), φ (∏ l : Fin r,
        (if MeetsHeight C ((l : ℕ) + 1) then (0 : ℤ[X]) else Polynomial.X) ^ k l) *
        hh h (fun j => (topPath C j : ℤ)) k =
      ∑ y ∈ pathsBelow C, φ (Polynomial.X ^ (area m (topPath C) - area m y)) *
        ((∏ j, h (run (fun i => (y i : ℤ)) j)) * h ((m : ℤ) - (y (Fin.last r) : ℤ))) := by
  symm
  refine Finset.sum_of_injOn (kk C) ?_ ?_ ?_ ?_
  · intro y hy z hz hyz
    have h1 := vv_kk C hy
    rw [hyz, vv_kk C hz] at h1
    funext j
    have h2 : (z j : ℤ) = (y j : ℤ) := congrFun h1 j
    exact_mod_cast h2.symm
  · intro y hy
    obtain ⟨h1, _⟩ := (mem_below C).1 hy
    rw [Finset.mem_coe, Finset.mem_Iic]
    intro l
    simp only [kk, BB, Finsupp.equivFunOnFinite_symm_apply_apply]
    have := h1 l.castSucc
    omega
  · intro k _ hk
    by_contra H
    apply hk
    have H2 := right_ne_zero_of_mul H
    have H1 : ∀ l : Fin r, MeetsHeight C ((l : ℕ) + 1) → k l = 0 := by
      intro l hl
      by_contra hne
      refine left_ne_zero_of_mul H ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ l), map_zero]
      rw [if_pos hl, zero_pow hne]
    have hmono := mono_of_run (run_nonneg hneg H2)
    let y : Fin (r + 1) → ℕ := fun j => topPath C j + (Fin.snoc (fun l : Fin r => k l) 0 : Fin (r + 1) → ℕ) j
    have hyc : ∀ l : Fin r, y l.castSucc = topPath C l.castSucc + k l := by intro l; simp [y]
    have hyl : y (Fin.last r) = m := by simp [y, top_last]
    have hyv : ∀ j, vv (fun j => (topPath C j : ℤ)) k j = y j := by
      intro j
      induction j using Fin.lastCases with
      | last => rw [vv_last, hyl]
      | cast l => rw [hyc]; simp [vv]
    have ym : Monotone y := by
      intro i j hij
      have := hmono hij
      rw [hyv, hyv] at this
      exact_mod_cast this
    have yle : ∀ j, y j ≤ m := fun j => hyl ▸ ym (Fin.le_last j)
    have tle : ∀ j, topPath C j ≤ y j := fun j => Nat.le_add_right _ _
    have hy : y ∈ pathsBelow C := by
      refine (mem_below C).2 ⟨yle, ym, fun j => ?_, fun p j hp hj => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
      · exact (top_spec C j).2.trans ((C_le C (top_spec C j).1 (yle j)).2 (tle j))
      · have hjr : j ≤ r + 1 := by
          have h5 := (C_le C hp le_rfl).2 hp
          rw [hj, C.map_end] at h5
          exact_mod_cast h5
        rcases Nat.lt_or_ge j (r + 1) with hlt | hge
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have hl : j' < r := by omega
          have h6 := top_meets C (j := (⟨j', hl⟩ : Fin r).castSucc) hp (by simpa using hj)
          have h7 := H1 ⟨j', hl⟩ ⟨p, hp, by simpa using hj⟩
          have h8 := hyc ⟨j', hl⟩
          rw [h6, h7, add_zero] at h8
          rw [← h8]
          exact ym (by simp only [Fin.le_def, Fin.val_castSucc]; omega)
        · have h9 : m ≤ p := by
            refine (C_le C le_rfl hp).1 ?_
            rw [hj, C.map_end]; exact_mod_cast hge
          exact (yle i).trans h9
      · refine le_trans ?_ (tle i)
        refine (C_le C hp (top_spec C i).1).1 ?_
        rw [hj]
        have : (j : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
        linarith [(top_spec C i).2]
    refine ⟨y, hy, ?_⟩
    ext l
    simp only [kk, Finsupp.equivFunOnFinite_symm_apply_apply, hyc]
    omega
  · intro y hy
    obtain ⟨h1, _, _, h4⟩ := (mem_below C).1 hy
    rw [hh, vv_kk C hy, below_last C hy, sub_self, h0, mul_one, area_kk C hy,
      ← Finset.prod_pow_eq_pow_sum]
    congr 2
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with hM
    · obtain ⟨p, hp, hp2⟩ := hM
      have h6 := top_meets C (j := l.castSucc) hp (by simpa using hp2)
      have h7 := (h4 p (l + 1) hp (by simpa using hp2)).1 l.castSucc (by simp)
      have : kk C y l = 0 := by
        simp only [kk, Finsupp.equivFunOnFinite_symm_apply_apply]; omega
      simp [this]
    · rfl

end Curve

lemma hInt_neg (N : ℕ) (R : Type) [CommRing R] (a : ℤ) (ha : a < 0) : hInt N R a = 0 :=
  if_neg (not_le.2 ha)

lemma hInt_zero (N : ℕ) (R : Type) [CommRing R] : hInt N R 0 = 1 := by simp [hInt]

lemma schur_eq (N : ℕ) (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℤ) :
    schur N R γ = JT (hInt N R) γ := rfl

lemma map_hInt (N : ℕ) {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : ℤ) :
    MvPolynomial.map f (hInt N R a) = hInt N R' a := by
  unfold hInt; split_ifs <;> simp [MvPolynomial.map_hsymm]

lemma map_schur (N : ℕ) {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (γ : Fin n → ℤ) :
    MvPolynomial.map f (schur N R γ) = schur N R' γ := by
  unfold schur
  rw [RingHom.map_det]
  congr 1
  ext1 i j
  simp [map_hInt]

theorem part1 (N : ℕ) {m r : ℕ} (C : MonotoneCurve m (r + 1)) : FAtOne N C =
      ∑ y ∈ pathsBelow C,
        MvPolynomial.C (Polynomial.X ^ (area m (topPath C) - area m y)) * hPath N ℤ[X] m y := by
  classical
  have hs : ∀ k : Fin r →₀ ℕ, ¬ k ≤ BB m r →
      schur N ℤ[X][X] (run (vv (fun j => (topPath C j : ℤ)) k)) = 0 := by
    intro k hk
    rw [schur_eq, JT_expand]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [hh_zero C (hInt_neg N _) _ fun hc => hk (le_trans le_self_add hc), mul_zero]
  have hF : F N (Polynomial.C Polynomial.X : ℤ[X][X]) (Polynomial.X : ℤ[X][X]) C =
      ∑ k ∈ Finset.Iic (BB m r), MvPolynomial.C (MvPowerSeries.coeff k
        (series (Polynomial.C Polynomial.X : ℤ[X][X]) (Polynomial.X : ℤ[X][X]) C)) *
        schur N ℤ[X][X] (run (vv (fun j => (topPath C j : ℤ)) k)) := by
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Finset.mem_coe, Finset.mem_Iic]
    by_contra hc
    exact right_ne_zero_of_mul hk (hs k hc)
  rw [FAtOne, hF, map_sum]
  have hco : ∀ (k : Fin r →₀ ℕ) (S : MvPowerSeries (Fin r) ℤ[X][X]),
      (Polynomial.evalRingHom (1 : ℤ[X])) (MvPowerSeries.coeff k S) =
        MvPowerSeries.coeff k (MvPowerSeries.map (Polynomial.evalRingHom (1 : ℤ[X])) S) :=
    fun k S => (MvPowerSeries.coeff_map _ k S).symm
  simp_rw [map_mul, MvPolynomial.map_C, map_schur, hco, schur_eq]
  rw [cancel MvPolynomial.C (hInt N ℤ[X]) _ (BB m r) (fun k hk => hh_zero C (hInt_neg N _) k hk) _ _
    (series_mul C)]
  simp_rw [coeff_prod_geom]
  exact final C MvPolynomial.C (hInt_zero N _) (hInt_neg N _)

theorem part2 {m r : ℕ} (C : MonotoneCurve m (r + 1)) :
    ∃ c : (Fin (r + 1) → ℕ) → Polynomial ℕ, ∀ N : ℕ, FAtOne N C =
      ∑ lam ∈ partitions m (r + 1),
        MvPolynomial.C ((c lam).map (Nat.castRingHom ℤ)) * schur N ℤ[X] fun i => (lam i : ℤ) := by
  classical
  choose K hK using fun y : Fin (r + 1) → ℕ => kostka fun j => (run (fun i => (y i : ℤ)) j).toNat
  refine ⟨fun l => ∑ y ∈ pathsBelow C,
    Polynomial.X ^ (area m (topPath C) - area m y) * (K y l : Polynomial ℕ), fun N => ?_⟩
  rw [part1]
  have hp : partitions m (r + 1) = parts m (r + 1) := rfl
  simp_rw [Polynomial.map_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨_, h2, _, _⟩ := (mem_below C).1 hy
  have hn : ∀ j, 0 ≤ run (fun i => (y i : ℤ)) j := by
    intro j
    induction j using Fin.cases with
    | zero => simp [run]
    | succ i =>
      have := h2 (Fin.castSucc_le_succ i)
      simp only [run, Fin.cases_succ]; omega
  have hc : ∀ j, ((run (fun i => (y i : ℤ)) j).toNat : ℤ) = run (fun i => (y i : ℤ)) j :=
    fun j => Int.toNat_of_nonneg (hn j)
  have hsum : ∑ j, (run (fun i => (y i : ℤ)) j).toNat = m := by
    have : ((∑ j, (run (fun i => (y i : ℤ)) j).toNat : ℕ) : ℤ) = m := by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun j _ => hc j, ← below_last C hy, Fin.sum_univ_succ]
      simp only [run, Fin.cases_zero, Fin.cases_succ]
      have := Fin.sum_univ_succ (fun i => (y i : ℤ))
      have h3 := Fin.sum_univ_castSucc (fun i => (y i : ℤ))
      rw [Finset.sum_sub_distrib]
      linarith
    exact_mod_cast this
  have hk := hK y (MvPolynomial (Fin N) ℤ[X]) (hInt N ℤ[X]) (hInt_neg N _)
  rw [hsum] at hk
  simp_rw [hc] at hk
  rw [hPath, hk, below_last C hy, sub_self, hInt_zero, mul_one, Finset.mul_sum, hp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [schur_eq]
  simp [mul_assoc]

end OMA.P_arxiv_2307_16794_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16794_c2.main := by
  intro m r _ C
  exact ⟨fun N => OMA.P_arxiv_2307_16794_c2.part1 N C, OMA.P_arxiv_2307_16794_c2.part2 C⟩
