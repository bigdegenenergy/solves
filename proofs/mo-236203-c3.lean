import OMAStatements.S_mo_236203_c3

/-!
Proof of `OMA.S_mo_236203_c3.main` for MathOverflow 236203.

Structure of the proof:
- Section 1 establishes the deterministic identities linking `Pos (Pos f)`, `branch`, `upperEnv`,
  and the count of distinct values, along with the 1-Lipschitz bounded-differences property of
  `branch (word r) m k`.
- Section 2 verifies smoothness (`ContDiff`) of every Poisson tail curve `limitCurve m` and
  proves `1 - Real.exp (-1) ≠ 2 / Real.pi`.
- Section 3 proves McDiarmid bounded-differences concentration on `Fin d → α` by elementary
  induction on `d`.
- Section 4 computes exact Binomial fiber counts and proves uniform Poisson approximation bounds.
- Section 5 derives uniform almost-sure convergence of all branches and the upper envelope
  (hence `Z(n) / n → 1 - exp(-1)` a.s.), the scaling-regime Poisson distributional limit,
  non-convergence in probability to a single value, and unscaled convergence in probability.
- Section 6 proves failure of unscaled almost-sure convergence for independent rows at `k = 2`
  via the second Borel-Cantelli lemma, adapting the Borel-Cantelli argument from `mo-236203-c2`.
-/

namespace OMA.P_mo_236203_c3

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_236203_c3
open scoped ContDiff

/-! Section 1: Deterministic combinatorics of Pos, branch, and upperEnv -/

lemma pos_pos_eq_branch (f : ℕ → ℕ) (k : ℕ) :
    Pos (Pos f) k = branch f (Pos f k) k := rfl

private lemma pos_ge_one (f : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Pos f k := by
  unfold Pos
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, rfl⟩⟩

private lemma pos_lt_of_eq_lt (f : ℕ → ℕ) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hlt : j₁ < j₂)
    (heq : f j₁ = f j₂) : Pos f j₁ < Pos f j₂ := by
  unfold Pos
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
    intro h
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2.trans heq⟩

private lemma injOn_branch (f : ℕ → ℕ) (m k : ℕ) :
    Set.InjOn f ↑((Finset.Icc 1 k).filter fun j => Pos f j = m) := by
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso
    have := pos_lt_of_eq_lt f hj₁.1.1 hlt heq
    omega
  · rfl
  · exfalso
    have := pos_lt_of_eq_lt f hj₂.1.1 hgt heq.symm
    omega

private lemma branch_eq_card_values (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    branch f m k =
      (((Finset.Icc 1 k).image f).filter fun v =>
        m ≤ ((Finset.Icc 1 k).filter fun x => f x = v).card).card := by
  unfold branch
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hj ⊢
    refine ⟨⟨j, ⟨hj.1.1, hj.1.2⟩, rfl⟩, ?_⟩
    rw [← hj.2]
    unfold Pos
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, le_trans hx.1.2 hj.1.2⟩, hx.2⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    exact injOn_branch f m k hj₁ hj₂ heq
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hv
    set T := (Finset.Icc 1 k).filter (fun x => f x = v)
    have hcard : m ≤ T.card := hv.2
    let iso := T.orderIsoOfFin rfl
    let idx : Fin T.card := ⟨m - 1, by omega⟩
    let j := (iso idx).val
    have hjT : j ∈ T := (iso idx).property
    have hj_mem : j ∈ Finset.Icc 1 k := (Finset.mem_filter.mp hjT).1
    have hfj : f j = v := (Finset.mem_filter.mp hjT).2
    refine ⟨j, Finset.mem_filter.mpr ⟨hj_mem, ?_⟩, hfj⟩
    have hfilt : ((Finset.Icc 1 j).filter fun x => f x = f j) = T.filter (fun x => x ≤ j) := by
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_Icc, hfj]
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj_mem).2
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨h1, le_trans h2 hjk⟩, h3⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    unfold Pos
    rw [hfilt]
    have hbij : (T.filter fun x => x ≤ j).card = (Finset.univ.filter fun i : Fin T.card => i ≤ idx).card := by
      refine Finset.card_bij (fun x hx => iso.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hle : (⟨x, hx.1⟩ : {a // a ∈ T}) ≤ iso idx := hx.2
        have hmon := iso.symm.monotone hle
        rw [OrderIso.symm_apply_apply] at hmon
        exact hmon
      · intro x₁ hx₁ x₂ hx₂ h
        have := congrArg iso h
        simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at this
        exact this
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(iso i).val, Finset.mem_filter.mpr ⟨(iso i).property, iso.monotone hi⟩, ?_⟩
        exact OrderIso.symm_apply_apply iso i
    rw [hbij]
    have hfin : (Finset.univ.filter fun i : Fin T.card => i ≤ idx).card = m := by
      have hsub : (Finset.univ.filter fun i : Fin T.card => i ≤ idx) = Finset.Iic idx := by
        ext i; simp
      rw [hsub, Fin.card_Iic]
      change (m - 1) + 1 = m
      omega
    exact hfin

private lemma branch_antitone (f : ℕ → ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) (k : ℕ) :
    branch f m₂ k ≤ branch f m₁ k := by
  rw [branch_eq_card_values f (le_trans hm₁ hle) k, branch_eq_card_values f hm₁ k]
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, le_trans hle hv.2⟩

lemma branch_one_eq_card_image (f : ℕ → ℕ) (k : ℕ) :
    branch f 1 k = ((Finset.Icc 1 k).image f).card := by
  rw [branch_eq_card_values f le_rfl k]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_image, and_iff_left_iff_imp]
  rintro ⟨x, hx, rfl⟩
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

private lemma branch_mono_k (f : ℕ → ℕ) (m : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    branch f m k₁ ≤ branch f m k₂ := by
  unfold branch
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  exact ⟨⟨hj.1.1, le_trans hj.1.2 h⟩, hj.2⟩

lemma upperEnv_eq_branch_one (f : ℕ → ℕ) (k : ℕ) :
    upperEnv f k = branch f 1 k := by
  unfold upperEnv
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [branch]
  · apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      simp only [id_eq]
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      calc
        Pos (Pos f) j = branch f (Pos f j) j := rfl
        _ ≤ branch f 1 j := branch_antitone f le_rfl (pos_ge_one f hj1) j
        _ ≤ branch f 1 k := branch_mono_k f 1 hjk
    · set S := (Finset.Icc 1 k).filter (fun j => Pos f j = 1)
      have h1S : 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc, le_refl, true_and, show 1 ≤ k by omega]
        unfold Pos
        rw [show Finset.Icc (1 : ℕ) 1 = insert 1 ∅ by decide, Finset.filter_insert]
        simp
      have hSne : S.Nonempty := ⟨1, h1S⟩
      set jmax := S.max' hSne
      have hjmax_mem : jmax ∈ S := Finset.max'_mem S hSne
      have hjmax_Icc : jmax ∈ Finset.Icc 1 k := (Finset.mem_filter.mp hjmax_mem).1
      have hjmax_pos : Pos f jmax = 1 := (Finset.mem_filter.mp hjmax_mem).2
      have hsub : S ⊆ (Finset.Icc 1 jmax).filter (fun j => Pos f j = 1) := by
        intro j hj
        have hle : j ≤ jmax := Finset.le_max' S j hj
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        exact ⟨⟨hj.1.1, hle⟩, hj.2⟩
      calc
        branch f 1 k = S.card := rfl
        _ ≤ branch f 1 jmax := Finset.card_le_card hsub
        _ = Pos (Pos f) jmax := by rw [pos_pos_eq_branch, hjmax_pos]
        _ ≤ ((Finset.Icc 1 k).image (Pos (Pos f))).sup id := by
            exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hjmax_Icc)

private def binCount {n : ℕ} (r : MapN n) (k : ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val < k ∧ r i = v).card

private lemma branch_word_eq_card_bins {n : ℕ} (r : MapN n) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk : k ≤ n) :
    branch (word r) m k =
      (Finset.univ.filter fun v : Fin n => m ≤ binCount r k v).card := by
  rw [branch_eq_card_values (word r) hm k]
  refine Finset.card_bij (fun v hv => ⟨v - 1, ?_⟩) ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hv
    rcases hv.1 with ⟨x, ⟨hx1, hxk⟩, rfl⟩
    have hxn : x ≤ n := le_trans hxk hk
    simp only [word, hx1, hxn, and_self, ↓reduceDIte]
    have := (r ⟨x - 1, by omega⟩).isLt
    omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, true_and] at hv ⊢
    rcases hv.1 with ⟨x0, ⟨hx1, hxk⟩, rfl⟩
    have hxn : x0 ≤ n := le_trans hxk hk
    set vfin : Fin n := r ⟨x0 - 1, by omega⟩
    have hvval : word r x0 = vfin.val + 1 := by simp [word, hx1, hxn, vfin]
    have hfin_eq : (⟨word r x0 - 1, by omega⟩ : Fin n) = vfin := by
      ext; simp [hvval]
    rw [hfin_eq]
    have hcard_eq : ((Finset.Icc 1 k).filter fun x => word r x = word r x0).card = binCount r k vfin := by
      unfold binCount
      refine Finset.card_bij (fun x hx => ⟨x - 1, by
        have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1; omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and] at hx ⊢
        have hxle : x ≤ n := le_trans hx.1.2 hk
        refine ⟨by omega, ?_⟩
        have hwx : word r x = (r ⟨x - 1, by omega⟩).val + 1 := by simp [word, hx.1.1, hxle]
        rw [hwx, hvval] at hx
        exact Fin.ext (by omega)
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
        have := congrArg Fin.val heq
        dsimp at this
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨i.val + 1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by ext; simp
          rw [hvval, word, dif_pos ⟨by omega, by omega⟩, hfin, hi.2]
        · ext; simp
    rw [← hcard_eq]
    exact hv.2
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hv₁ hv₂
    rcases hv₁.1 with ⟨x₁, ⟨hx₁1, hx₁k⟩, rfl⟩
    rcases hv₂.1 with ⟨x₂, ⟨hx₂1, hx₂k⟩, rfl⟩
    have h1 : 1 ≤ word r x₁ := by
      have : x₁ ≤ n := le_trans hx₁k hk
      simp [word, hx₁1, this]
    have h2 : 1 ≤ word r x₂ := by
      have : x₂ ≤ n := le_trans hx₂k hk
      simp [word, hx₂1, this]
    have := congrArg Fin.val heq
    dsimp at this
    omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨v.val + 1, ?_, by ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    have hcard_eq : ((Finset.Icc 1 k).filter fun x => word r x = v.val + 1).card = binCount r k v := by
      unfold binCount
      refine Finset.card_bij (fun x hx => ⟨x - 1, by
        have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1; omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and] at hx ⊢
        have hxle : x ≤ n := le_trans hx.1.2 hk
        refine ⟨by omega, ?_⟩
        have hwx : word r x = (r ⟨x - 1, by omega⟩).val + 1 := by simp [word, hx.1.1, hxle]
        rw [hwx] at hx
        exact Fin.ext (by omega)
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
        have := congrArg Fin.val heq
        dsimp at this
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨i.val + 1, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle : i.val + 1 ≤ n := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp [word, hle, hi.2]
    have hpos : 0 < ((Finset.Icc 1 k).filter fun x => word r x = v.val + 1).card := by
      rw [hcard_eq]; omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    exact ⟨⟨x, hx.1, hx.2⟩, by rw [hcard_eq]; exact hv⟩

private lemma branch_word_bounded_diff {n : ℕ} {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ n)
    (r : MapN n) (i₀ a : Fin n) :
    |(branch (word (Function.update r i₀ a)) m k : ℝ) - (branch (word r) m k : ℝ)| ≤ 1 := by
  rw [branch_word_eq_card_bins _ hm hk, branch_word_eq_card_bins _ hm hk]
  set r' := Function.update r i₀ a
  set A := Finset.univ.filter (fun v : Fin n => m ≤ binCount r k v)
  set B := Finset.univ.filter (fun v : Fin n => m ≤ binCount r' k v)
  have hdiff1 : ∀ v : Fin n, v ≠ r i₀ → binCount r k v ≤ binCount r' k v := by
    intro v hv
    unfold binCount
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hne : i ≠ i₀ := by
      intro heq; subst heq; exact hv hi.2.symm
    simp [r', Function.update_of_ne hne, hi.2]
  have hdiff2 : ∀ v : Fin n, v ≠ a → binCount r' k v ≤ binCount r k v := by
    intro v hv
    unfold binCount
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hne : i ≠ i₀ := by
      intro heq; subst heq
      simp [r'] at hi
      exact hv hi.2.symm
    simpa [r', Function.update_of_ne hne] using hi.2
  have hAB : A ⊆ insert (r i₀) B := by
    intro v hv
    by_cases h : v = r i₀
    · simp [h]
    · simp only [Finset.mem_insert, B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact Or.inr (le_trans hv (hdiff1 v h))
  have hBA : B ⊆ insert a A := by
    intro v hv
    by_cases h : v = a
    · simp [h]
    · simp only [Finset.mem_insert, B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact Or.inr (le_trans hv (hdiff2 v h))
  have h1 : A.card ≤ B.card + 1 :=
    le_trans (Finset.card_le_card hAB) (Finset.card_insert_le _ _)
  have h2 : B.card ≤ A.card + 1 :=
    le_trans (Finset.card_le_card hBA) (Finset.card_insert_le _ _)
  have h1' : (A.card : ℝ) ≤ (B.card : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (B.card : ℝ) ≤ (A.card : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-! Section 2: Smoothness of limit curves and 1 - exp(-1) ≠ 2 / π -/

lemma contDiff_limitCurve (m : ℕ) : ContDiff ℝ ∞ (limitCurve m) := by
  unfold limitCurve
  fun_prop

lemma one_sub_exp_neg_one_ne_two_div_pi :
    1 - Real.exp (-1) ≠ 2 / Real.pi := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : 1 - Real.exp (-1) < 0.633 := by
    rw [Real.exp_neg]
    have hinv : (2.7182818286 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ he_pos he
    linarith
  have h2 : 0.636 < 2 / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]
    linarith
  linarith

/-! Section 3: Elementary McDiarmid inequality on Fin d → α -/

private lemma cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [Real.cosh_neg] using h (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hq : ∀ z : ℝ, 0 ≤ z → Real.sinh z ≤ z * Real.cosh z := by
    intro z hz
    let q : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hderiv : ∀ u, HasDerivAt q (u * Real.sinh u) u := by
      intro u
      have h2 := ((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
      exact h2.congr_deriv (by ring)
    have hmono : MonotoneOn q (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact Differentiable.continuous (fun u => (hderiv u).differentiableAt) |>.continuousOn
      · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hderiv u).deriv]
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0)
    have h0 : q 0 ≤ q z := hmono (le_rfl : (0 : ℝ) ≤ 0) hz hz
    simp only [q, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let hfun : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hderiv : ∀ u, HasDerivAt hfun (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-u) u := by
      have h1' := ((hasDerivAt_pow 2 u).div_const 2).neg
      exact h1'.congr_deriv (by norm_num)
    have h2 := (h1.exp).mul (Real.hasDerivAt_cosh u)
    exact h2.congr_deriv (by ring)
  have hanti : AntitoneOn hfun (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact Differentiable.continuous (fun u => (hderiv u).differentiableAt) |>.continuousOn
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u).deriv]
      have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr (hq u hu0))
  have hy1 : hfun y ≤ hfun 0 := hanti (le_rfl : (0 : ℝ) ≤ 0) hy hy
  simp only [hfun, sq, mul_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hy1
  rw [← sq, Real.exp_neg] at hy1
  have hexp : 0 < Real.exp (y ^ 2 / 2) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_left hy1 (le_of_lt hexp)
  simpa [mul_assoc, mul_inv_cancel_left₀ (ne_of_gt hexp)] using this

private lemma exp_le_cosh_add_mul_sinh {t z : ℝ} (hz : |z| ≤ 1) :
    Real.exp (t * z) ≤ Real.cosh t + z * Real.sinh t := by
  rw [abs_le] at hz
  have ha : 0 ≤ (1 - z) / 2 := by linarith
  have hb : 0 ≤ (1 + z) / 2 := by linarith
  have hab : (1 - z) / 2 + (1 + z) / 2 = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ t) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hlhs : (1 - z) / 2 * -t + (1 + z) / 2 * t = t * z := by ring
  have hrhs : (1 - z) / 2 * Real.exp (-t) + (1 + z) / 2 * Real.exp t =
      Real.cosh t + z * Real.sinh t := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [hlhs, hrhs] at hconv
  exact hconv

private noncomputable def finMean {β : Type*} [Fintype β] (f : β → ℝ) : ℝ :=
  (Fintype.card β : ℝ)⁻¹ * ∑ x : β, f x

private lemma mcdiarmid_mgf {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (d : ℕ) (Φ : (Fin d → α) → ℝ),
      (∀ x (i : Fin d) (a : α), |Φ (Function.update x i a) - Φ x| ≤ 1) →
      ∀ t : ℝ,
        (Fintype.card (Fin d → α) : ℝ)⁻¹ *
          ∑ x : Fin d → α, Real.exp (t * (Φ x - finMean Φ)) ≤
        Real.exp (t ^ 2 * (d : ℝ) / 2)
  | 0, Φ, _, t => by
    simp [finMean]
  | d + 1, Φ, hbd, t => by
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hcard_d_pos : (0 : ℝ) < (Fintype.card (Fin d → α) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.cast_pos.mpr (pow_pos Fintype.card_pos d)
    let e : (Fin d → α) × α ≃ (Fin (d + 1) → α) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun x => (Fin.init x, x (Fin.last d))
        left_inv := fun ⟨y, a⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun x => Fin.snoc_init_self x }
    let Ψ : (Fin d → α) → ℝ := fun y => (Fintype.card α : ℝ)⁻¹ * ∑ a : α, Φ (Fin.snoc y a)
    have hcard_mul : (Fintype.card (Fin (d + 1) → α) : ℝ) =
        (Fintype.card (Fin d → α) : ℝ) * (Fintype.card α : ℝ) := by
      have hnat : Fintype.card (Fin (d + 1) → α) = Fintype.card (Fin d → α) * Fintype.card α := by
        rw [← Fintype.card_prod]
        exact Fintype.card_congr e.symm
      exact_mod_cast hnat
    have hmean : finMean Φ = finMean Ψ := by
      unfold finMean
      rw [← Fintype.sum_equiv e (fun p => Φ (Fin.snoc p.1 p.2)) Φ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, hcard_mul, mul_inv_rev, mul_comm (Fintype.card α : ℝ)⁻¹]
      simp only [Ψ, ← Finset.mul_sum, mul_assoc]
    have hbdΨ : ∀ y (i : Fin d) (b : α), |Ψ (Function.update y i b) - Ψ y| ≤ 1 := by
      intro y i b
      have hsub : Ψ (Function.update y i b) - Ψ y =
          (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (Φ (Fin.snoc (Function.update y i b) a) - Φ (Fin.snoc y a)) := by
        simp only [Ψ, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
      calc
        (Fintype.card α : ℝ)⁻¹ * |∑ a : α, (Φ (Fin.snoc (Function.update y i b) a) - Φ (Fin.snoc y a))|
            ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a : α, |Φ (Fin.snoc (Function.update y i b) a) - Φ (Fin.snoc y a)| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ _a : α, (1 : ℝ) := by
              gcongr with a
              have hupd : (Fin.snoc (Function.update y i b) a : Fin (d + 1) → α) =
                  Function.update (Fin.snoc y a : Fin (d + 1) → α) i.castSucc b := by
                ext j
                refine Fin.lastCases ?_ ?_ j
                · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                · intro k
                  by_cases hk : k = i
                  · subst hk; simp [Fin.snoc_castSucc]
                  · have hne : k.castSucc ≠ i.castSucc := fun h => hk (Fin.castSucc_injective d h)
                    simp [Fin.snoc_castSucc, Function.update_of_ne hk, Function.update_of_ne hne]
              rw [hupd]
              exact hbd (Fin.snoc y a) i.castSucc b
        _ = 1 := by simp
    have hstep : ∀ y : Fin d → α,
        (Fintype.card α : ℝ)⁻¹ * ∑ a : α, Real.exp (t * (Φ (Fin.snoc y a) - Ψ y)) ≤
          Real.exp (t ^ 2 / 2) := by
      intro y
      have hdiff_le : ∀ a : α, |Φ (Fin.snoc y a) - Ψ y| ≤ 1 := by
        intro a
        have hrepr : Φ (Fin.snoc y a) - Ψ y =
            (Fintype.card α : ℝ)⁻¹ * ∑ a' : α, (Φ (Fin.snoc y a) - Φ (Fin.snoc y a')) := by
          simp only [Ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard_ne]
        rw [hrepr, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc
          (Fintype.card α : ℝ)⁻¹ * |∑ a' : α, (Φ (Fin.snoc y a) - Φ (Fin.snoc y a'))|
              ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a' : α, |Φ (Fin.snoc y a) - Φ (Fin.snoc y a')| := by
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ _a' : α, (1 : ℝ) := by
                gcongr with a'
                have hupd : (Fin.snoc y a : Fin (d + 1) → α) =
                    Function.update (Fin.snoc y a' : Fin (d + 1) → α) (Fin.last d) a := by
                  ext j
                  refine Fin.lastCases ?_ ?_ j
                  · simp [Fin.snoc_last]
                  · intro k
                    simp [Fin.snoc_castSucc]
                rw [hupd]
                exact hbd (Fin.snoc y a') (Fin.last d) a
          _ = 1 := by simp
      have hzero : ∑ a : α, (Φ (Fin.snoc y a) - Ψ y) = 0 := by
        simp only [Ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hcard_ne]
        ring
      calc
        (Fintype.card α : ℝ)⁻¹ * ∑ a : α, Real.exp (t * (Φ (Fin.snoc y a) - Ψ y))
            ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (Real.cosh t + (Φ (Fin.snoc y a) - Ψ y) * Real.sinh t) := by
              gcongr with a
              exact exp_le_cosh_add_mul_sinh (hdiff_le a)
        _ = Real.cosh t := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [hcard_ne]
        _ ≤ Real.exp (t ^ 2 / 2) := cosh_le_exp_sq_div_two t
    have hIH := mcdiarmid_mgf d Ψ hbdΨ t
    rw [← Fintype.sum_equiv e (fun p => Real.exp (t * (Φ (Fin.snoc p.1 p.2) - finMean Φ)))
      (fun x => Real.exp (t * (Φ x - finMean Φ))) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, hcard_mul, mul_inv_rev, mul_comm (Fintype.card α : ℝ)⁻¹, hmean]
    have hsplit : ∀ y : Fin d → α,
        ∑ a : α, Real.exp (t * (Φ (Fin.snoc y a) - finMean Ψ)) =
          Real.exp (t * (Ψ y - finMean Ψ)) * ∑ a : α, Real.exp (t * (Φ (Fin.snoc y a) - Ψ y)) := by
      intro y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hsplit]
    calc
      (Fintype.card (Fin d → α) : ℝ)⁻¹ * (Fintype.card α : ℝ)⁻¹ *
          ∑ y : Fin d → α, Real.exp (t * (Ψ y - finMean Ψ)) *
            ∑ a : α, Real.exp (t * (Φ (Fin.snoc y a) - Ψ y))
          = (Fintype.card (Fin d → α) : ℝ)⁻¹ *
              ∑ y : Fin d → α, Real.exp (t * (Ψ y - finMean Ψ)) *
                ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, Real.exp (t * (Φ (Fin.snoc y a) - Ψ y))) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (Fintype.card (Fin d → α) : ℝ)⁻¹ *
              ∑ y : Fin d → α, Real.exp (t * (Ψ y - finMean Ψ)) * Real.exp (t ^ 2 / 2) := by
            gcongr with y
            exact hstep y
      _ = ((Fintype.card (Fin d → α) : ℝ)⁻¹ *
              ∑ y : Fin d → α, Real.exp (t * (Ψ y - finMean Ψ))) * Real.exp (t ^ 2 / 2) := by
            rw [← Finset.sum_mul, mul_assoc]
      _ ≤ Real.exp (t ^ 2 * (d : ℝ) / 2) * Real.exp (t ^ 2 / 2) := by
            gcongr
      _ = Real.exp (t ^ 2 * ((d + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

private lemma uniformMapN_real_apply {n : ℕ} (S : Set (MapN n)) [DecidablePred (· ∈ S)] :
    (uniformMapN n).real S =
      ((Finset.univ.filter fun r : MapN n => r ∈ S).card : ℝ) / (Fintype.card (MapN n) : ℝ) := by
  let : Nonempty (MapN n) := ⟨id⟩
  unfold uniformMapN Measure.real
  rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.to_countable S).measurableSet]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Fintype.card_subtype]

private lemma mcdiarmid_tail {n : ℕ} (hn : 1 ≤ n) (Φ : MapN n → ℝ)
    (hbd : ∀ x (i : Fin n) (a : Fin n), |Φ (Function.update x i a) - Φ x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (uniformMapN n).real {r : MapN n | ε * (n : ℝ) ≤ |Φ r - finMean Φ|} ≤
      2 * Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (MapN n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h_one_side : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ s * (Φ r - finMean Φ)).card : ℝ) /
        (Fintype.card (MapN n) : ℝ) ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) := by
    intro s hs
    have hs2 : (s * ε) ^ 2 = ε ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hmgf := mcdiarmid_mgf n Φ hbd (s * ε)
    have hsum_le :
        ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ s * (Φ r - finMean Φ)).card : ℝ) *
          Real.exp (ε ^ 2 * (n : ℝ)) ≤
        ∑ r : MapN n, Real.exp (s * ε * (Φ r - finMean Φ)) := by
      calc
        ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ s * (Φ r - finMean Φ)).card : ℝ) *
            Real.exp (ε ^ 2 * (n : ℝ))
            = ∑ _r ∈ Finset.univ.filter (fun r : MapN n => ε * (n : ℝ) ≤ s * (Φ r - finMean Φ)),
                Real.exp (ε ^ 2 * (n : ℝ)) := by simp
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r : MapN n => ε * (n : ℝ) ≤ s * (Φ r - finMean Φ)),
                Real.exp (s * ε * (Φ r - finMean Φ)) := by
              refine Finset.sum_le_sum fun r hr => Real.exp_le_exp.mpr ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              have hmul : ε * (ε * (n : ℝ)) ≤ ε * (s * (Φ r - finMean Φ)) :=
                mul_le_mul_of_nonneg_left hr (le_of_lt hε)
              have hL : ε ^ 2 * (n : ℝ) = ε * (ε * (n : ℝ)) := by ring
              have hR : s * ε * (Φ r - finMean Φ) = ε * (s * (Φ r - finMean Φ)) := by ring
              linarith
        _ ≤ ∑ r : MapN n, Real.exp (s * ε * (Φ r - finMean Φ)) := by
              apply Finset.sum_le_univ_sum_of_nonneg
              intro r
              exact le_of_lt (Real.exp_pos _)
    have hdiv :
        ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ s * (Φ r - finMean Φ)).card : ℝ) /
          (Fintype.card (MapN n) : ℝ) * Real.exp (ε ^ 2 * (n : ℝ)) ≤
        Real.exp (ε ^ 2 * (n : ℝ) / 2) := by
      rw [div_mul_eq_mul_div, div_eq_inv_mul]
      calc
        (Fintype.card (MapN n) : ℝ)⁻¹ *
            (((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ s * (Φ r - finMean Φ)).card : ℝ) *
              Real.exp (ε ^ 2 * (n : ℝ)))
            ≤ (Fintype.card (MapN n) : ℝ)⁻¹ * ∑ r : MapN n, Real.exp (s * ε * (Φ r - finMean Φ)) := by
              gcongr
        _ ≤ Real.exp ((s * ε) ^ 2 * (n : ℝ) / 2) := hmgf
        _ = Real.exp (ε ^ 2 * (n : ℝ) / 2) := by rw [hs2]
    have := mul_le_mul_of_nonneg_right hdiv (le_of_lt (Real.exp_pos (-(ε ^ 2 * (n : ℝ)))))
    have h1 : Real.exp (ε ^ 2 * (n : ℝ)) * Real.exp (-(ε ^ 2 * (n : ℝ))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (ε ^ 2 * (n : ℝ) / 2) * Real.exp (-(ε ^ 2 * (n : ℝ))) =
        Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, h1, mul_one, h2] at this
    exact this
  rw [uniformMapN_real_apply]
  have hsub : (Finset.univ.filter fun r : MapN n => r ∈ {r : MapN n | ε * (n : ℝ) ≤ |Φ r - finMean Φ|}) ⊆
      (Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ 1 * (Φ r - finMean Φ)) ∪
      (Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ (-1) * (Φ r - finMean Φ)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_union] at hr ⊢
    rcases le_total 0 (Φ r - finMean Φ) with h | h
    · left; rw [abs_of_nonneg h] at hr; linarith
    · right; rw [abs_of_nonpos h] at hr; linarith
  have hcard_le : ((Finset.univ.filter fun r : MapN n => r ∈ {r : MapN n | ε * (n : ℝ) ≤ |Φ r - finMean Φ|}).card : ℝ) ≤
      ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ 1 * (Φ r - finMean Φ)).card : ℝ) +
      ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ (-1) * (Φ r - finMean Φ)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hp := h_one_side 1 (Or.inl rfl)
  have hm := h_one_side (-1) (Or.inr rfl)
  calc
    ((Finset.univ.filter fun r : MapN n => r ∈ {r : MapN n | ε * (n : ℝ) ≤ |Φ r - finMean Φ|}).card : ℝ) /
        (Fintype.card (MapN n) : ℝ)
        ≤ (((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ 1 * (Φ r - finMean Φ)).card : ℝ) +
            ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ (-1) * (Φ r - finMean Φ)).card : ℝ)) /
          (Fintype.card (MapN n) : ℝ) := by gcongr
    _ = ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ 1 * (Φ r - finMean Φ)).card : ℝ) /
          (Fintype.card (MapN n) : ℝ) +
        ((Finset.univ.filter fun r : MapN n => ε * (n : ℝ) ≤ (-1) * (Φ r - finMean Φ)).card : ℝ) /
          (Fintype.card (MapN n) : ℝ) := add_div _ _ _
    _ ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) + Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) := add_le_add hp hm
    _ = 2 * Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) := by ring

/-! Section 4: Exact Binomial counts and uniform Poisson approximation -/

private lemma card_filter_count_eq_with_fixed {n : ℕ}
    (S F : Finset (Fin n)) (hSF : Disjoint S F) (v : Fin n) (j : ℕ) :
    (Finset.univ.filter fun r : MapN n =>
      (∀ i ∈ F, r i = v) ∧ (S.filter fun i => r i = v).card = j).card =
    S.card.choose j * (n - 1) ^ (S.card - j) * n ^ (n - S.card - F.card) := by
  classical
  have hdisj : ((S.powersetCard j).biUnion fun T =>
      Finset.univ.filter fun r : MapN n =>
        (∀ i ∈ F, r i = v) ∧ (S.filter fun i => r i = v) = T) =
      Finset.univ.filter fun r : MapN n =>
        (∀ i ∈ F, r i = v) ∧ (S.filter fun i => r i = v).card = j := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T, ⟨_, hTj⟩, hF, hT⟩
      exact ⟨hF, by rw [hT, hTj]⟩
    · rintro ⟨hF, hj⟩
      exact ⟨S.filter (fun i => r i = v), ⟨Finset.filter_subset _ _, hj⟩, hF, rfl⟩
  rw [← hdisj, Finset.card_biUnion]
  · have hfiber : ∀ T ∈ S.powersetCard j,
        (Finset.univ.filter fun r : MapN n =>
          (∀ i ∈ F, r i = v) ∧ (S.filter fun i => r i = v) = T).card =
        (n - 1) ^ (S.card - j) * n ^ (n - S.card - F.card) := by
      intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTj⟩
      let Fiber (i : Fin n) :=
        {a : Fin n // (i ∈ F ∨ i ∈ T → a = v) ∧ (i ∈ S \ T → a ≠ v)}
      let e : {r : MapN n // (∀ i ∈ F, r i = v) ∧ (S.filter fun i => r i = v) = T} ≃
          ∀ i : Fin n, Fiber i :=
        { toFun := fun ⟨r, hF, hEq⟩ i =>
            ⟨r i, ⟨fun h => by
              rcases h with hiF | hiT
              · exact hF i hiF
              · rw [← hEq] at hiT; exact (Finset.mem_filter.mp hiT).2,
              fun hiST hrv => by
                rcases Finset.mem_sdiff.mp hiST with ⟨hiS, hiT⟩
                apply hiT
                rw [← hEq]
                exact Finset.mem_filter.mpr ⟨hiS, hrv⟩⟩⟩
          invFun := fun g =>
            ⟨fun i => (g i).val,
              ⟨fun i hiF => (g i).property.1 (Or.inl hiF),
               by
                ext i
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hiS, hgv⟩
                  by_contra hiT
                  exact (g i).property.2 (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩) hgv
                · intro hiT
                  exact ⟨hTS hiT, (g i).property.1 (Or.inr hiT)⟩⟩⟩
          left_inv := fun ⟨r, _, _⟩ => by ext i; rfl
          right_inv := fun g => by ext i; rfl }
      have hcard_eq : (Finset.univ.filter fun r : MapN n =>
            (∀ i ∈ F, r i = v) ∧ (S.filter fun i => r i = v) = T).card =
          Fintype.card (∀ i : Fin n, Fiber i) := by
        rw [← Fintype.card_congr e, Fintype.card_subtype]
      rw [hcard_eq, Fintype.card_pi]
      have hcard_i : ∀ i : Fin n, Fintype.card (Fiber i) =
          if i ∈ F ∨ i ∈ T then 1 else if i ∈ S \ T then n - 1 else n := by
        intro i
        by_cases h1 : i ∈ F ∨ i ∈ T
        · rw [if_pos h1]
          have hnot : i ∉ S \ T := by
            intro hiST
            rcases Finset.mem_sdiff.mp hiST with ⟨hiS, hiT⟩
            rcases h1 with hiF | hiT'
            · exact Finset.disjoint_left.mp hSF hiS hiF
            · exact hiT hiT'
          have : Fintype.card (Fiber i) = Fintype.card {a : Fin n // a = v} := by
            refine Fintype.card_congr
              { toFun := fun ⟨a, ha⟩ => ⟨a, ha.1 h1⟩
                invFun := fun ⟨a, ha⟩ => ⟨a, ⟨fun _ => ha, fun h => (hnot h).elim⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [this]
          simp
        · rw [if_neg h1]
          by_cases h2 : i ∈ S \ T
          · rw [if_pos h2]
            have : Fintype.card (Fiber i) = Fintype.card {a : Fin n // a ≠ v} := by
              refine Fintype.card_congr
                { toFun := fun ⟨a, ha⟩ => ⟨a, ha.2 h2⟩
                  invFun := fun ⟨a, ha⟩ => ⟨a, ⟨fun h => (h1 h).elim, fun _ => ha⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [this, Fintype.card_subtype_compl, Fintype.card_fin]
            simp
          · rw [if_neg h2]
            have : Fintype.card (Fiber i) = Fintype.card (Fin n) := by
              refine Fintype.card_congr
                { toFun := fun ⟨a, _⟩ => a
                  invFun := fun a => ⟨a, ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [this, Fintype.card_fin]
      simp_rw [hcard_i]
      have hpart1 : (Finset.univ : Finset (Fin n)) = (F ∪ T) ∪ ((S \ T) ∪ (Finset.univ \ (S ∪ F))) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_iff]
        by_cases hF : i ∈ F
        · exact Or.inl (Or.inl hF)
        · by_cases hT' : i ∈ T
          · exact Or.inl (Or.inr hT')
          · by_cases hS : i ∈ S
            · exact Or.inr (Or.inl ⟨hS, hT'⟩)
            · exact Or.inr (Or.inr ⟨trivial, fun h => by rcases h with h | h <;> contradiction⟩)
      have hd1 : Disjoint (F ∪ T) ((S \ T) ∪ (Finset.univ \ (S ∪ F))) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rcases Finset.mem_union.mp hi1 with hiF | hiT
        · rcases Finset.mem_union.mp hi2 with hiST | hiRest
          · exact Finset.disjoint_left.mp hSF (Finset.mem_sdiff.mp hiST).1 hiF
          · exact (Finset.mem_sdiff.mp hiRest).2 (Finset.mem_union_right _ hiF)
        · rcases Finset.mem_union.mp hi2 with hiST | hiRest
          · exact (Finset.mem_sdiff.mp hiST).2 hiT
          · exact (Finset.mem_sdiff.mp hiRest).2 (Finset.mem_union_left _ (hTS hiT))
      have hd2 : Disjoint (S \ T) (Finset.univ \ (S ∪ F)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hi1).1)
      rw [hpart1, Finset.prod_union hd1, Finset.prod_union hd2]
      have hp1 : ∏ i ∈ F ∪ T, (if i ∈ F ∨ i ∈ T then 1 else if i ∈ S \ T then n - 1 else n) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rw [if_pos (Finset.mem_union.mp hi)]
      have hp2 : ∏ i ∈ S \ T, (if i ∈ F ∨ i ∈ T then 1 else if i ∈ S \ T then n - 1 else n) =
          (n - 1) ^ (S \ T).card := by
        have : ∀ i ∈ S \ T, (if i ∈ F ∨ i ∈ T then 1 else if i ∈ S \ T then n - 1 else n) = n - 1 := by
          intro i hi
          have hnot : ¬ (i ∈ F ∨ i ∈ T) := by
            rintro (hiF | hiT)
            · exact Finset.disjoint_left.mp hSF (Finset.mem_sdiff.mp hi).1 hiF
            · exact (Finset.mem_sdiff.mp hi).2 hiT
          rw [if_neg hnot, if_pos hi]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      have hp3 : ∏ i ∈ Finset.univ \ (S ∪ F),
            (if i ∈ F ∨ i ∈ T then 1 else if i ∈ S \ T then n - 1 else n) =
          n ^ (Finset.univ \ (S ∪ F)).card := by
        have : ∀ i ∈ Finset.univ \ (S ∪ F),
            (if i ∈ F ∨ i ∈ T then 1 else if i ∈ S \ T then n - 1 else n) = n := by
          intro i hi
          have hnotSF : i ∉ S ∪ F := (Finset.mem_sdiff.mp hi).2
          have hnot1 : ¬ (i ∈ F ∨ i ∈ T) := by
            rintro (hiF | hiT)
            · exact hnotSF (Finset.mem_union_right _ hiF)
            · exact hnotSF (Finset.mem_union_left _ (hTS hiT))
          have hnot2 : i ∉ S \ T := fun h => hnotSF (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
          rw [if_neg hnot1, if_neg hnot2]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      rw [hp1, hp2, hp3, one_mul]
      have hc1 : (S \ T).card = S.card - j := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hTj]
      have hc2 : (Finset.univ \ (S ∪ F)).card = n - S.card - F.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_union_of_disjoint hSF, Nat.sub_add_eq]
      rw [hc1, hc2]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_assoc]
  · intro T₁ _ T₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hne (hr₁.2.symm.trans hr₂.2)

private lemma prob_binCount_eq {n k j : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (v : Fin n) :
    ((Finset.univ.filter fun r : MapN n => binCount r k v = j).card : ℝ) /
      (Fintype.card (MapN n) : ℝ) =
    if j ≤ k then
      (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j)
    else 0 := by
  set S := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hScard : S.card = k := by
    have : S.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro a ha
        simp only [Finset.mem_range] at ha
        exact ⟨⟨a, lt_of_lt_of_le ha hk⟩, by simp [S, ha], rfl⟩
    simpa using this
  have hbin : ∀ r : MapN n, binCount r k v = (S.filter fun i => r i = v).card := by
    intro r
    unfold binCount
    congr 1
    ext i
    simp [S]
  simp_rw [hbin]
  have hcnt := card_filter_count_eq_with_fixed S ∅ (Finset.disjoint_empty_right S) v j
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.card_empty, Nat.sub_zero, hScard] at hcnt
  rw [hcnt, Fintype.card_fun, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  split_ifs with hjk
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ j * (n : ℝ) ^ (k - j) * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    push_cast
    rw [hcast, hpow]
    have h1 : (1 - 1 / (n : ℝ)) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_ne]
    rw [h1, one_div, inv_pow, div_pow]
    field_simp [hn_ne]
  · have hch : k.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]

private lemma mean_branch_eq {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : k ≤ n) :
    finMean (fun r : MapN n => (branch (word r) m k : ℝ)) / (n : ℝ) =
      1 - ∑ j ∈ Finset.range m,
        if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_ne : (Fintype.card (MapN n) : ℝ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  unfold finMean
  have hsum_swap :
      ∑ r : MapN n, (branch (word r) m k : ℝ) =
      ∑ v : Fin n, ((Finset.univ.filter fun r : MapN n => m ≤ binCount r k v).card : ℝ) := by
    have h1 : ∀ r : MapN n, (branch (word r) m k : ℝ) =
        ∑ v : Fin n, if m ≤ binCount r k v then (1 : ℝ) else 0 := by
      intro r
      rw [branch_word_eq_card_bins r hm hk]
      simp [Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Finset.sum_boole]
  rw [hsum_swap]
  have hcompl : ∀ v : Fin n,
      ((Finset.univ.filter fun r : MapN n => m ≤ binCount r k v).card : ℝ) /
        (Fintype.card (MapN n) : ℝ) =
      1 - ∑ j ∈ Finset.range m,
        if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0 := by
    intro v
    have hadd : (Finset.univ.filter fun r : MapN n => m ≤ binCount r k v).card +
        (Finset.univ.filter fun r : MapN n => binCount r k v < m).card = Fintype.card (MapN n) := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      · rw [Finset.disjoint_left]
        intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    have hlt : (Finset.univ.filter fun r : MapN n => binCount r k v < m).card =
        ∑ j ∈ Finset.range m, (Finset.univ.filter fun r : MapN n => binCount r k v = j).card := by
      have hbi : (Finset.univ.filter fun r : MapN n => binCount r k v < m) =
          (Finset.range m).biUnion (fun j => Finset.univ.filter fun r : MapN n => binCount r k v = j) := by
        ext r; simp
      rw [hbi, Finset.card_biUnion]
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (hr₁.symm.trans hr₂)
    have hreal : ((Finset.univ.filter fun r : MapN n => m ≤ binCount r k v).card : ℝ) =
        (Fintype.card (MapN n) : ℝ) -
          ∑ j ∈ Finset.range m, ((Finset.univ.filter fun r : MapN n => binCount r k v = j).card : ℝ) := by
      have haddR : ((Finset.univ.filter fun r : MapN n => m ≤ binCount r k v).card : ℝ) +
          ((Finset.univ.filter fun r : MapN n => binCount r k v < m).card : ℝ) =
          (Fintype.card (MapN n) : ℝ) := by exact_mod_cast hadd
      have hltR : ((Finset.univ.filter fun r : MapN n => binCount r k v < m).card : ℝ) =
          ∑ j ∈ Finset.range m, ((Finset.univ.filter fun r : MapN n => binCount r k v = j).card : ℝ) := by
        exact_mod_cast hlt
      linarith
    rw [hreal, sub_div, div_self hcard_ne, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => prob_binCount_eq hn hk v
  have hconst :
      (Fintype.card (MapN n) : ℝ)⁻¹ *
        ∑ v : Fin n, ((Finset.univ.filter fun r : MapN n => m ≤ binCount r k v).card : ℝ) =
      (n : ℝ) * (1 - ∑ j ∈ Finset.range m,
        if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0) := by
    rw [Finset.mul_sum]
    have : ∀ v : Fin n, (Fintype.card (MapN n) : ℝ)⁻¹ *
          ((Finset.univ.filter fun r : MapN n => m ≤ binCount r k v).card : ℝ) =
        1 - ∑ j ∈ Finset.range m,
          if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0 := by
      intro v
      rw [← div_eq_inv_mul]
      exact hcompl v
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst]
  field_simp [hn_ne]

private lemma prob_pos_eq_m {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (uniformMapN n).real {r : MapN n | Pos (word r) k = m} =
      if m ≤ k then
        ((k - 1).choose (m - 1) : ℝ) * (1 / (n : ℝ)) ^ (m - 1) * (1 - 1 / (n : ℝ)) ^ (k - m)
      else 0 := by
  rw [uniformMapN_real_apply]
  set i₀ : Fin n := ⟨k - 1, by omega⟩
  set S := Finset.univ.filter (fun i : Fin n => i.val < k - 1)
  have hSF : Disjoint S {i₀} := by
    rw [Finset.disjoint_singleton_right]
    simp [S, i₀]
  have hScard : S.card = k - 1 := by
    have : S.card = (Finset.range (k - 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro a ha
        simp only [Finset.mem_range] at ha
        exact ⟨⟨a, by omega⟩, by simp [S, ha], rfl⟩
    simpa using this
  have hPos_iff : ∀ r : MapN n, Pos (word r) k = m ↔
      (S.filter fun i => r i = r i₀).card = m - 1 := by
    intro r
    have hcard : Pos (word r) k = (S.filter fun i => r i = r i₀).card + 1 := by
      unfold Pos
      have hsplit : (Finset.Icc 1 k).filter (fun j => word r j = word r k) =
          insert k ((Finset.Icc 1 (k - 1)).filter fun j => word r j = word r k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, heq⟩
          by_cases hjk : j = k
          · exact Or.inl hjk
          · exact Or.inr ⟨⟨h1, by omega⟩, heq⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, heq⟩)
          · exact ⟨⟨hk1, le_rfl⟩, rfl⟩
          · exact ⟨⟨h1, by omega⟩, heq⟩
      have hk_not : k ∉ (Finset.Icc 1 (k - 1)).filter (fun j => word r j = word r k) := by
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and]; intro h; omega
      rw [hsplit, Finset.card_insert_of_notMem hk_not]
      congr 1
      refine Finset.card_bij (fun j hj => ⟨j - 1, by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2; omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨by omega, ?_⟩
        have hjn : j ≤ n := by omega
        have hwj : word r j = (r ⟨j - 1, by omega⟩).val + 1 := by simp [word, hj.1.1, hjn]
        have hwk : word r k = (r i₀).val + 1 := by simp [word, hk1, hkn, i₀]
        rw [hwj, hwk] at hj
        exact Fin.ext (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        have := congrArg Fin.val h; dsimp at this; omega
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨i.val + 1, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle : i.val + 1 ≤ n := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp [word, hk1, hkn, hle, i₀, hi.2]
    omega
  have hbi : (Finset.univ.filter fun r : MapN n => r ∈ {r : MapN n | Pos (word r) k = m}) =
      Finset.univ.biUnion fun v : Fin n =>
        Finset.univ.filter fun r : MapN n =>
          (∀ i ∈ ({i₀} : Finset (Fin n)), r i = v) ∧ (S.filter fun i => r i = v).card = m - 1 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_biUnion, Finset.mem_singleton, forall_eq]
    rw [hPos_iff]
    constructor
    · intro h; exact ⟨r i₀, rfl, h⟩
    · rintro ⟨v, rfl, h⟩; exact h
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ v : Fin n,
        (Finset.univ.filter fun r : MapN n =>
          (∀ i ∈ ({i₀} : Finset (Fin n)), r i = v) ∧ (S.filter fun i => r i = v).card = m - 1).card =
        (k - 1).choose (m - 1) * (n - 1) ^ (k - m) * n ^ (n - k) := by
      intro v
      have h := card_filter_count_eq_with_fixed S {i₀} hSF v (m - 1)
      rw [hScard, Finset.card_singleton] at h
      have hsub1 : k - 1 - (m - 1) = k - m := by omega
      have hsub2 : n - (k - 1) - 1 = n - k := by omega
      rw [hsub1, hsub2] at h
      exact h
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fintype.card_fun, Fintype.card_fin]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    split_ifs with hmk
    · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      have hpow : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (m - 1) * (n : ℝ) ^ (k - m) * (n : ℝ) ^ (n - k) := by
        rw [← pow_succ', ← pow_add, ← pow_add]
        congr 1; omega
      push_cast
      rw [hcast, hpow]
      have h1 : (1 - 1 / (n : ℝ)) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_ne]
      rw [h1, one_div, inv_pow, div_pow]
      field_simp [hn_ne]
    · have hch : (k - 1).choose (m - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch]
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq] at hr₁ hr₂
    exact hne (hr₁.1.symm.trans hr₂.1)

private lemma prod_sub_le_sum {j : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ r < j, 0 ≤ a r) (hab : ∀ r < j, a r ≤ b r) (hb : ∀ r < j, b r ≤ 1) :
    0 ≤ (∏ r ∈ Finset.range j, b r) - (∏ r ∈ Finset.range j, a r) ∧
      (∏ r ∈ Finset.range j, b r) - (∏ r ∈ Finset.range j, a r) ≤
        ∑ r ∈ Finset.range j, (b r - a r) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (fun r hr => ha r (Nat.lt_succ_of_lt hr))
      (fun r hr => hab r (Nat.lt_succ_of_lt hr))
      (fun r hr => hb r (Nat.lt_succ_of_lt hr))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have ha_j : 0 ≤ a j := ha j (Nat.lt_succ_self j)
    have hab_j : a j ≤ b j := hab j (Nat.lt_succ_self j)
    have hb_j : b j ≤ 1 := hb j (Nat.lt_succ_self j)
    have hprod_a : 0 ≤ ∏ r ∈ Finset.range j, a r :=
      Finset.prod_nonneg fun r hr => ha r (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))
    have hprod_a1 : (∏ r ∈ Finset.range j, a r) ≤ 1 :=
      Finset.prod_le_one (fun r hr => ha r (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)))
        (fun r hr => le_trans (hab r (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)))
          (hb r (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))))
    have hsplit : (∏ r ∈ Finset.range j, b r) * b j - (∏ r ∈ Finset.range j, a r) * a j =
        ((∏ r ∈ Finset.range j, b r) - (∏ r ∈ Finset.range j, a r)) * b j +
          (∏ r ∈ Finset.range j, a r) * (b j - a j) := by ring
    rw [hsplit]
    constructor
    · nlinarith
    · nlinarith

private lemma binom_poisson_bound {n k j : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    |(if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0) -
      Real.exp (-((k : ℝ) / (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ)| ≤
    ((j ^ 2 + j + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hk_le : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
  have hk_nn : 0 ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hn_pos)
  have hfact_ge : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hexp_le : Real.exp (-((k : ℝ) / (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-((k : ℝ) / (n : ℝ))) := le_of_lt (Real.exp_pos _)
  split_ifs with hjk
  · -- Case j ≤ k
    have hA : |(k.choose j : ℝ) * (1 / (n : ℝ)) ^ j - ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ)| ≤
        ((j ^ 2 : ℕ) : ℝ) / (n : ℝ) := by
      have hdesc : (k.choose j : ℝ) * (Nat.factorial j : ℝ) =
          ∏ r ∈ Finset.range j, ((k - r : ℕ) : ℝ) := by
        have hnat : ∀ m : ℕ, k.choose m * Nat.factorial m = ∏ r ∈ Finset.range m, (k - r) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq, mul_right_comm, ih,
              Finset.prod_range_succ]
        rw [← Nat.cast_mul, hnat j, Nat.cast_prod]
      have hch_eq : (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j =
          (∏ r ∈ Finset.range j, (((k - r : ℕ) : ℝ) / (n : ℝ))) / (Nat.factorial j : ℝ) := by
        have hfact_ne : (Nat.factorial j : ℝ) ≠ 0 := ne_of_gt (by linarith)
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hdesc,
          one_div, inv_pow, div_div]
        field_simp [hfact_ne, hn_ne]
      have hkn_eq : ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ) =
          (∏ _r ∈ Finset.range j, ((k : ℝ) / (n : ℝ))) / (Nat.factorial j : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hch_eq, hkn_eq, ← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (Nat.factorial j : ℝ))]
      have hprod := prod_sub_le_sum (j := j)
        (a := fun r => ((k - r : ℕ) : ℝ) / (n : ℝ))
        (b := fun _ => (k : ℝ) / (n : ℝ))
        (fun r _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos))
        (fun r _ => div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k r) (le_of_lt hn_pos))
        (fun _ _ => hk_le)
      rw [abs_sub_comm, abs_of_nonneg hprod.1]
      calc
        ((∏ _r ∈ Finset.range j, (k : ℝ) / (n : ℝ)) - ∏ r ∈ Finset.range j, ((k - r : ℕ) : ℝ) / (n : ℝ)) /
            (Nat.factorial j : ℝ)
            ≤ (∑ r ∈ Finset.range j, ((k : ℝ) / (n : ℝ) - ((k - r : ℕ) : ℝ) / (n : ℝ))) / 1 := by
              exact div_le_div₀ (by linarith [hprod.1, hprod.2]) hprod.2 zero_lt_one hfact_ge
        _ = ∑ r ∈ Finset.range j, ((k : ℝ) / (n : ℝ) - ((k - r : ℕ) : ℝ) / (n : ℝ)) := div_one _
        _ ≤ ∑ _r ∈ Finset.range j, ((j : ℝ) / (n : ℝ)) := by
              gcongr with r hr
              have hrk : r ≤ k := le_trans (le_of_lt (Finset.mem_range.mp hr)) hjk
              have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
              rw [hsub, ← sub_div, sub_sub_cancel]
              gcongr
              exact_mod_cast le_of_lt (Finset.mem_range.mp hr)
        _ = ((j ^ 2 : ℕ) : ℝ) / (n : ℝ) := by
              simp [sq, mul_div_assoc]
    have hB : |(1 - 1 / (n : ℝ)) ^ (k - j) - Real.exp (-((k : ℝ) / (n : ℝ)))| ≤
        ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have h1_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
        have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
        linarith
      have hexp1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
        have := Real.add_one_le_exp (-(1 / (n : ℝ)))
        linarith
      have hexp2 : Real.exp (-(1 / (n : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ 1 / (n : ℝ) := (by positivity); linarith)
      have hgap : Real.exp (-(1 / (n : ℝ))) - (1 - 1 / (n : ℝ)) ≤ 1 / ((n : ℝ) ^ 2) := by
        have hpos1 : 0 < 1 + 1 / (n : ℝ) := by positivity
        have hle1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
          have := Real.add_one_le_exp (1 / (n : ℝ)); linarith
        have hinv : Real.exp (-(1 / (n : ℝ))) ≤ (1 + 1 / (n : ℝ))⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hpos1 hle1
        have halg : (1 + 1 / (n : ℝ))⁻¹ - (1 - 1 / (n : ℝ)) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          field_simp [hn_ne]
          ring
        have hnn : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
        calc
          Real.exp (-(1 / (n : ℝ))) - (1 - 1 / (n : ℝ))
              ≤ (1 + 1 / (n : ℝ))⁻¹ - (1 - 1 / (n : ℝ)) := by linarith
          _ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := halg
          _ ≤ 1 / ((n : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) hnn
      have hpow_k := prod_sub_le_sum (j := k)
        (a := fun _ => 1 - 1 / (n : ℝ))
        (b := fun _ => Real.exp (-(1 / (n : ℝ))))
        (fun _ _ => h1_nn) (fun _ _ => hexp1) (fun _ _ => hexp2)
      simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] at hpow_k
      have hexp_k : (Real.exp (-(1 / (n : ℝ)))) ^ k = Real.exp (-((k : ℝ) / (n : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_k] at hpow_k
      have hstep1 : |Real.exp (-((k : ℝ) / (n : ℝ))) - (1 - 1 / (n : ℝ)) ^ k| ≤ 1 / (n : ℝ) := by
        rw [abs_of_nonneg hpow_k.1]
        calc
          Real.exp (-((k : ℝ) / (n : ℝ))) - (1 - 1 / (n : ℝ)) ^ k
              ≤ (k : ℝ) * (Real.exp (-(1 / (n : ℝ))) - (1 - 1 / (n : ℝ))) := hpow_k.2
          _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
                have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
                nlinarith [hgap, hexp1]
          _ = 1 / (n : ℝ) := by field_simp [hn_ne]
      have hpow_j := prod_sub_le_sum (j := j)
        (a := fun _ => 1 - 1 / (n : ℝ))
        (b := fun _ => (1 : ℝ))
        (fun _ _ => h1_nn)
        (fun _ _ => by have : (0 : ℝ) ≤ 1 / (n : ℝ) := (by positivity); linarith)
        (fun _ _ => le_rfl)
      simp only [Finset.prod_const, Finset.card_range, one_pow, Finset.sum_const, nsmul_eq_mul] at hpow_j
      have hstep2 : |(1 - 1 / (n : ℝ)) ^ (k - j) - (1 - 1 / (n : ℝ)) ^ k| ≤ (j : ℝ) / (n : ℝ) := by
        have hfac : (1 - 1 / (n : ℝ)) ^ (k - j) - (1 - 1 / (n : ℝ)) ^ k =
            (1 - 1 / (n : ℝ)) ^ (k - j) * (1 - (1 - 1 / (n : ℝ)) ^ j) := by
          rw [mul_sub, mul_one, ← pow_add, Nat.sub_add_cancel hjk]
        rw [hfac, abs_of_nonneg (mul_nonneg (pow_nonneg h1_nn _) hpow_j.1)]
        have hle1 : (1 - 1 / (n : ℝ)) ^ (k - j) ≤ 1 :=
          pow_le_one₀ h1_nn (by have : (0 : ℝ) ≤ 1 / (n : ℝ) := (by positivity); linarith)
        have hsub : 1 - (1 - 1 / (n : ℝ)) = 1 / (n : ℝ) := by ring
        rw [hsub] at hpow_j
        calc
          (1 - 1 / (n : ℝ)) ^ (k - j) * (1 - (1 - 1 / (n : ℝ)) ^ j)
              ≤ 1 * ((j : ℝ) * (1 / (n : ℝ))) := mul_le_mul hle1 hpow_j.2 hpow_j.1 zero_le_one
          _ = (j : ℝ) / (n : ℝ) := by ring
      have htri := abs_sub_le ((1 - 1 / (n : ℝ)) ^ (k - j)) ((1 - 1 / (n : ℝ)) ^ k)
        (Real.exp (-((k : ℝ) / (n : ℝ))))
      rw [abs_sub_comm ((1 - 1 / (n : ℝ)) ^ k)] at htri
      calc
        |(1 - 1 / (n : ℝ)) ^ (k - j) - Real.exp (-((k : ℝ) / (n : ℝ)))|
            ≤ (j : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by linarith
        _ = ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
    have hA2_le : ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact le_trans (pow_le_one₀ hk_nn hk_le) hfact_ge
    have hA2_nn : 0 ≤ ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ) :=
      div_nonneg (pow_nonneg hk_nn j) (by linarith)
    have hB1_le : (1 - 1 / (n : ℝ)) ^ (k - j) ≤ 1 :=
      pow_le_one₀
        (by have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn); linarith)
        (by have : (0 : ℝ) ≤ 1 / (n : ℝ) := (by positivity); linarith)
    have hB1_nn : 0 ≤ (1 - 1 / (n : ℝ)) ^ (k - j) :=
      pow_nonneg (by have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn); linarith) _
    have hsplit : (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) -
        Real.exp (-((k : ℝ) / (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ) =
        ((k.choose j : ℝ) * (1 / (n : ℝ)) ^ j - ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ)) *
          (1 - 1 / (n : ℝ)) ^ (k - j) +
        (((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ)) *
          ((1 - 1 / (n : ℝ)) ^ (k - j) - Real.exp (-((k : ℝ) / (n : ℝ)))) := by ring
    rw [hsplit]
    calc
      |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ = |(k.choose j : ℝ) * (1 / (n : ℝ)) ^ j - ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ)| *
            (1 - 1 / (n : ℝ)) ^ (k - j) +
          (((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ)) *
            |(1 - 1 / (n : ℝ)) ^ (k - j) - Real.exp (-((k : ℝ) / (n : ℝ)))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hB1_nn, abs_of_nonneg hA2_nn]
      _ ≤ (((j ^ 2 : ℕ) : ℝ) / (n : ℝ)) * 1 + 1 * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            gcongr
      _ = ((j ^ 2 + j + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
  · -- Case k < j (so 1 ≤ j)
    have hj1 : 1 ≤ j := by omega
    rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hexp_nn (pow_nonneg hk_nn j)) (by linarith))]
    have hpow_le : ((k : ℝ) / (n : ℝ)) ^ j ≤ (k : ℝ) / (n : ℝ) := by
      have : j = 1 + (j - 1) := by omega
      rw [this, pow_add, pow_one]
      nlinarith [pow_le_one₀ (n := j - 1) hk_nn hk_le, hk_nn]
    calc
      Real.exp (-((k : ℝ) / (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ)
          ≤ (1 * ((k : ℝ) / (n : ℝ))) / 1 := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul hexp_le hpow_le (pow_nonneg hk_nn j) zero_le_one
            · exact zero_lt_one
            · exact hfact_ge
      _ = (k : ℝ) / (n : ℝ) := by ring
      _ ≤ ((j ^ 2 + j + 1 : ℕ) : ℝ) / (n : ℝ) := by
            gcongr
            exact_mod_cast (by nlinarith : k ≤ j ^ 2 + j + 1)

private lemma mean_branch_approx {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : k ≤ n) :
    |finMean (fun r : MapN n => (branch (word r) m k : ℝ)) / (n : ℝ) -
      limitCurve m ((k : ℝ) / (n : ℝ))| ≤
    ((m * (m ^ 2 + m + 1) : ℕ) : ℝ) / (n : ℝ) := by
  rw [mean_branch_eq hn hm hk]
  unfold limitCurve
  rw [Finset.mul_sum]
  have hsub : (1 - ∑ j ∈ Finset.range m,
        if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0) -
      (1 - ∑ j ∈ Finset.range m, Real.exp (-((k : ℝ) / (n : ℝ))) * (((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ))) =
      ∑ j ∈ Finset.range m,
        (Real.exp (-((k : ℝ) / (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ) -
          if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0) := by
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub]
  calc
    |∑ j ∈ Finset.range m, _|
        ≤ ∑ j ∈ Finset.range m, |Real.exp (-((k : ℝ) / (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ j / (Nat.factorial j : ℝ) -
            if j ≤ k then (k.choose j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (k - j) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, (((m ^ 2 + m + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          gcongr with j hj
          rw [abs_sub_comm]
          refine le_trans (binom_poisson_bound hn hk) ?_
          have hjm : j ≤ m := le_of_lt (Finset.mem_range.mp hj)
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (by nlinarith : j ^ 2 + j + 1 ≤ m ^ 2 + m + 1)) (Nat.cast_nonneg n)
    _ = ((m * (m ^ 2 + m + 1) : ℕ) : ℝ) / (n : ℝ) := by
          simp [mul_div_assoc]

/-! Section 5: Universal laws for every coupling -/

private lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  exact h.congr fun n => by simp [div_eq_mul_inv]

private lemma hasLaw_preimage_real {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X)
    (n : ℕ) (S : Set (MapN n)) :
    P.real (X n ⁻¹' S) = (uniformMapN n).real S := by
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  unfold Measure.real
  rw [← Measure.map_apply (hX.1 n) hS, (hX.2 n).map_eq]

private lemma summable_nat_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => (n : ℝ) * Real.exp (-(c * (n : ℝ))) := by
  have h1 : ∀ n : ℕ, (n : ℝ) * Real.exp (-(c * (n : ℝ))) ≤
      (2 / c) * (Real.exp (-(c / 2))) ^ n := by
    intro n
    have hlin : (c / 2) * (n : ℝ) ≤ Real.exp ((c / 2) * (n : ℝ)) := by
      have := Real.add_one_le_exp ((c / 2) * (n : ℝ))
      linarith
    have hpos : 0 < Real.exp (-(c * (n : ℝ))) := Real.exp_pos _
    have hpow : (Real.exp (-(c / 2))) ^ n = Real.exp (-(c / 2) * (n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hmul : (c / 2) * ((n : ℝ) * Real.exp (-(c * (n : ℝ)))) ≤
        Real.exp ((c / 2) * (n : ℝ)) * Real.exp (-(c * (n : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hlin (le_of_lt hpos)
      linarith
    rw [← Real.exp_add] at hmul
    have hexp_eq : (c / 2) * (n : ℝ) + -(c * (n : ℝ)) = -(c / 2) * (n : ℝ) := by ring
    rw [hexp_eq] at hmul
    have hc2 : 0 < c / 2 := by linarith
    have := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr hc2))
    have hinv : (c / 2)⁻¹ = 2 / c := by field_simp
    rw [hinv] at this
    calc
      (n : ℝ) * Real.exp (-(c * (n : ℝ)))
          = (2 / c) * ((c / 2) * ((n : ℝ) * Real.exp (-(c * (n : ℝ))))) := by
            field_simp [ne_of_gt hc]
      _ ≤ (2 / c) * Real.exp (-(c / 2) * (n : ℝ)) := this
  have hgeom : Summable fun n : ℕ => (2 / c) * (Real.exp (-(c / 2))) ^ n :=
    (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (2 / c)
  exact Summable.of_nonneg_of_le (fun n => by positivity) h1 hgeom

private lemma uniform_branch_prob_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    (uniformMapN n).real
      {r : MapN n | ∃ k ∈ Finset.Icc 1 n,
        ε ≤ |(branch (word r) m k : ℝ) / (n : ℝ) -
          finMean (fun s : MapN n => (branch (word s) m k : ℝ)) / (n : ℝ)|} ≤
    2 * (n : ℝ) * Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E (k : ℕ) : Set (MapN n) :=
    {r : MapN n | ε * (n : ℝ) ≤
      |(branch (word r) m k : ℝ) - finMean (fun s : MapN n => (branch (word s) m k : ℝ))|}
  have hsub : {r : MapN n | ∃ k ∈ Finset.Icc 1 n,
        ε ≤ |(branch (word r) m k : ℝ) / (n : ℝ) -
          finMean (fun s : MapN n => (branch (word s) m k : ℝ)) / (n : ℝ)|} ⊆
      ⋃ k ∈ Finset.Icc 1 n, E k := by
    intro r hr
    rcases hr with ⟨k, hk, hle⟩
    refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    simp only [E, Set.mem_ofPred_eq]
    rw [← sub_div, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hle
    exact hle
  have : Nonempty (MapN n) := ⟨id⟩
  have : IsProbabilityMeasure (uniformMapN n) := by
    unfold uniformMapN; infer_instance
  calc
    (uniformMapN n).real {r : MapN n | ∃ k ∈ Finset.Icc 1 n,
        ε ≤ |(branch (word r) m k : ℝ) / (n : ℝ) -
          finMean (fun s : MapN n => (branch (word s) m k : ℝ)) / (n : ℝ)|}
        ≤ (uniformMapN n).real (⋃ k ∈ Finset.Icc 1 n, E k) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (uniformMapN n).real (E k) :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (2 * Real.exp (-(ε ^ 2 * (n : ℝ) / 2))) := by
          gcongr with k hk
          exact mcdiarmid_tail hn (fun r => (branch (word r) m k : ℝ))
            (fun r i a => branch_word_bounded_diff hm (Finset.mem_Icc.mp hk).2 r i a) hε
    _ = 2 * (n : ℝ) * Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) := by
          simp [Nat.card_Icc]
          ring

lemma uniform_branch_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X)
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ w ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 n,
      |(branch (word (X n w)) m k : ℝ) / (n : ℝ) - limitCurve m ((k : ℝ) / (n : ℝ))| < ε := by
  have hq : ∀ q : ℕ, ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 n,
      |(branch (word (X n w)) m k : ℝ) / (n : ℝ) - limitCurve m ((k : ℝ) / (n : ℝ))| <
        1 / ((q + 1 : ℕ) : ℝ) := by
    intro q
    set δ : ℝ := 1 / ((q + 1 : ℕ) : ℝ)
    have hδ : 0 < δ := by positivity
    set ε : ℝ := δ / 2
    have hε : 0 < ε := by positivity
    let S (n : ℕ) : Set (MapN n) :=
      {r : MapN n | ∃ k ∈ Finset.Icc 1 n,
        ε ≤ |(branch (word r) m k : ℝ) / (n : ℝ) -
          finMean (fun s : MapN n => (branch (word s) m k : ℝ)) / (n : ℝ)|}
    let A (n : ℕ) : Set Ω := X n ⁻¹' S n
    have hsum : ∑' n, P (A n) ≠ (⊤ : ENNReal) := by
      have hreal_le : ∀ n : ℕ, P.real (A n) ≤ 2 * ((n : ℝ) * Real.exp (-(ε ^ 2 / 2 * (n : ℝ)))) := by
        intro n
        rw [hasLaw_preimage_real hX n (S n)]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [S]
        · have hb := uniform_branch_prob_bound hn hm hε
          have heq : 2 * (n : ℝ) * Real.exp (-(ε ^ 2 * (n : ℝ) / 2)) =
              2 * ((n : ℝ) * Real.exp (-(ε ^ 2 / 2 * (n : ℝ)))) := by
            have harg : -(ε ^ 2 * (n : ℝ) / 2) = -(ε ^ 2 / 2 * (n : ℝ)) := by ring
            rw [harg, mul_assoc]
          rw [← heq]
          exact hb
      have hsumm_real : Summable (fun n : ℕ => P.real (A n)) :=
        Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hreal_le
          ((summable_nat_mul_exp_neg (by positivity : 0 < ε ^ 2 / 2)).mul_left 2)
      have htsum_lt : ∑' n, P (A n) < (⊤ : ENNReal) := by
        have hconv : ∀ n, P (A n) = ENNReal.ofReal (P.real (A n)) := fun n =>
          (ENNReal.ofReal_toReal (measure_ne_top P (A n))).symm
        simp_rw [hconv]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsumm_real]
        exact ENNReal.ofReal_lt_top
      exact ne_of_lt htsum_lt
    have hae : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∉ A n := MeasureTheory.ae_eventually_notMem hsum
    have hN : ∃ N : ℕ, 1 ≤ N ∧ ((m * (m ^ 2 + m + 1) : ℕ) : ℝ) / (N : ℝ) < ε := by
      obtain ⟨N, hN⟩ := exists_nat_gt (((m * (m ^ 2 + m + 1) : ℕ) : ℝ) / ε)
      refine ⟨max N 1, le_max_right _ _, ?_⟩
      have hNpos : (0 : ℝ) < (max N 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ hNpos]
      have hlt : ((m * (m ^ 2 + m + 1) : ℕ) : ℝ) / ε < (max N 1 : ℕ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    rcases hN with ⟨N, hN1, hNlt⟩
    filter_upwards [hae] with w hw
    filter_upwards [hw, Filter.eventually_ge_atTop N] with n hnw hnN
    intro k hk
    have hn1 : 1 ≤ n := le_trans hN1 hnN
    have h1 : |(branch (word (X n w)) m k : ℝ) / (n : ℝ) -
        finMean (fun s : MapN n => (branch (word s) m k : ℝ)) / (n : ℝ)| < ε := by
      by_contra hge
      push Not at hge
      exact hnw ⟨k, hk, hge⟩
    have h2 : |finMean (fun s : MapN n => (branch (word s) m k : ℝ)) / (n : ℝ) -
        limitCurve m ((k : ℝ) / (n : ℝ))| < ε := by
      refine lt_of_le_of_lt (mean_branch_approx hn1 hm (Finset.mem_Icc.mp hk).2) ?_
      refine lt_of_le_of_lt ?_ hNlt
      gcongr
    have htri := abs_sub_le ((branch (word (X n w)) m k : ℝ) / (n : ℝ))
      (finMean (fun s : MapN n => (branch (word s) m k : ℝ)) / (n : ℝ))
      (limitCurve m ((k : ℝ) / (n : ℝ)))
    have hε2 : ε + ε = δ := by dsimp [ε]; ring
    linarith
  filter_upwards [ae_all_iff.mpr hq] with w hw
  intro ε hε
  obtain ⟨q, hq_lt⟩ := exists_nat_one_div_lt hε
  filter_upwards [hw q] with n hn
  intro k hk
  have hnk := hn k hk
  push_cast at hnk
  exact lt_trans hnk hq_lt

lemma upperEnv_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X) :
    ∀ᵐ w ∂P,
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 n,
        |(upperEnv (word (X n w)) k : ℝ) / (n : ℝ) - (1 - Real.exp (-(k : ℝ) / (n : ℝ)))| < ε) ∧
      Tendsto (fun n : ℕ => (upperEnv (word (X n w)) n : ℝ) / (n : ℝ))
        atTop (𝓝 (1 - Real.exp (-1))) := by
  filter_upwards [uniform_branch_ae hX le_rfl] with w hw
  have h1 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 n,
      |(upperEnv (word (X n w)) k : ℝ) / (n : ℝ) - (1 - Real.exp (-(k : ℝ) / (n : ℝ)))| < ε := by
    intro ε hε
    filter_upwards [hw ε hε] with n hn
    intro k hk
    have h := hn k hk
    rw [← upperEnv_eq_branch_one] at h
    simpa [limitCurve, neg_div] using h
  refine ⟨h1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧
      ∀ k ∈ Finset.Icc 1 n,
        |(upperEnv (word (X n w)) k : ℝ) / (n : ℝ) - (1 - Real.exp (-(k : ℝ) / (n : ℝ)))| < ε :=
    (Filter.eventually_ge_atTop 1).and (h1 ε hε)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hn1, hk⟩
  have hnn := hk n (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
  have hdiv : -(n : ℝ) / (n : ℝ) = -1 := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [this]
  rw [hdiv] at hnn
  rw [Real.dist_eq]
  exact hnn

private lemma limitCurve_sub_succ (m : ℕ) (t : ℝ) :
    limitCurve m t - limitCurve (m + 1) t = Real.exp (-t) * t ^ m / (Nat.factorial m : ℝ) := by
  unfold limitCurve
  rw [Finset.sum_range_succ, mul_add]
  ring

private lemma tendsto_prob_branch_close {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      P.real {w | δ ≤ |(branch (word (X n w)) m ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve m t|})
      atTop (𝓝 0) := by
  have hfloor_tendsto : Tendsto (fun n : ℕ => (⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 t) := by
    have h1 : ∀ n : ℕ, 1 ≤ n → t - 1 / (n : ℝ) ≤ (⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ∧
        (⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ≤ t := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have htn : 0 ≤ t * (n : ℝ) := mul_nonneg (le_of_lt ht.1) (le_of_lt hn_pos)
      have hle : (⌊t * (n : ℝ)⌋₊ : ℝ) ≤ t * (n : ℝ) := Nat.floor_le htn
      have hgt : t * (n : ℝ) - 1 < (⌊t * (n : ℝ)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (t * (n : ℝ)); linarith
      constructor
      · rw [le_div_iff₀ hn_pos]; field_simp [ne_of_gt hn_pos]; linarith
      · rw [div_le_iff₀ hn_pos]; exact hle
    have hlo : Tendsto (fun n : ℕ => t - 1 / (n : ℝ)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (h1 n hn).1)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (h1 n hn).2)
  have hcont : Continuous (limitCurve m) := (contDiff_limitCurve m).continuous
  have hcurve : Tendsto (fun n : ℕ => limitCurve m ((⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))
      atTop (𝓝 (limitCurve m t)) :=
    (hcont.tendsto t).comp hfloor_tendsto
  have hev_curve : ∀ᶠ (n : ℕ) in atTop,
      |limitCurve m ((⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) - limitCurve m t| < δ / 3 := by
    have := (Metric.tendsto_atTop.mp hcurve) (δ / 3) (by positivity)
    rw [Filter.eventually_atTop]
    rcases this with ⟨N, hN⟩
    exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  have hev_mean : ∀ᶠ (n : ℕ) in atTop,
      ((m * (m ^ 2 + m + 1) : ℕ) : ℝ) / (n : ℝ) < δ / 3 := by
    have ht0 := tendsto_const_div_nat ((m * (m ^ 2 + m + 1) : ℕ) : ℝ)
    exact ht0.eventually (gt_mem_nhds (by positivity))
  have hbound : ∀ᶠ n in atTop,
      P.real {w | δ ≤ |(branch (word (X n w)) m ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve m t|} ≤
        2 * Real.exp (-((δ / 3) ^ 2 * (n : ℝ) / 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hev_curve, hev_mean] with n hn hc hmn
    have hkn : ⌊t * (n : ℝ)⌋₊ ≤ n := by
      exact Nat.floor_le_of_le (by nlinarith [ht.2])
    let S : Set (MapN n) :=
      {r | δ ≤ |(branch (word r) m ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve m t|}
    let T : Set (MapN n) :=
      {r | (δ / 3) * (n : ℝ) ≤
        |(branch (word r) m ⌊t * (n : ℝ)⌋₊ : ℝ) -
          finMean (fun s : MapN n => (branch (word s) m ⌊t * (n : ℝ)⌋₊ : ℝ))|}
    have hST : S ⊆ T := by
      intro r hr
      simp only [S, T, Set.mem_ofPred_eq] at hr ⊢
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hma := lt_of_le_of_lt (mean_branch_approx hn hm hkn) hmn
      have htri1 := abs_sub_le ((branch (word r) m ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))
        (finMean (fun s : MapN n => (branch (word s) m ⌊t * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ))
        (limitCurve m t)
      have htri2 := abs_sub_le
        (finMean (fun s : MapN n => (branch (word s) m ⌊t * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ))
        (limitCurve m ((⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))
        (limitCurve m t)
      have hdiv_ge : δ / 3 ≤
          |(branch (word r) m ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) -
            finMean (fun s : MapN n => (branch (word s) m ⌊t * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ)| := by
        linarith
      rw [← sub_div, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hdiv_ge
      exact hdiv_ge
    change P.real (X n ⁻¹' S) ≤ _
    rw [hasLaw_preimage_real hX n S]
    have : Nonempty (MapN n) := ⟨id⟩
    have : IsProbabilityMeasure (uniformMapN n) := by unfold uniformMapN; infer_instance
    exact le_trans (measureReal_mono hST (measure_ne_top _ _))
      (mcdiarmid_tail hn (fun r => (branch (word r) m ⌊t * (n : ℝ)⌋₊ : ℝ))
        (fun r i a => branch_word_bounded_diff hm hkn r i a) (by positivity))
  have hrhs : Tendsto (fun n : ℕ => 2 * Real.exp (-((δ / 3) ^ 2 * (n : ℝ) / 2))) atTop (𝓝 0) := by
    have hneg : -((δ / 3) ^ 2 / 2) < 0 := by
      have : 0 < (δ / 3) ^ 2 / 2 := by positivity
      linarith
    have hlin : Tendsto (fun n : ℕ => -((δ / 3) ^ 2 / 2) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hneg tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((δ / 3) ^ 2 * (n : ℝ) / 2))) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp hlin).congr fun n => ?_
      dsimp; congr 1; ring
    simpa using hexp.const_mul 2
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbound hrhs

private lemma tendsto_prob_pos_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => P.real {w | Pos (word (X n w)) ⌊t * (n : ℝ)⌋₊ = m})
      atTop (𝓝 (Real.exp (-t) * t ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))) := by
  have hfloor_sub : Tendsto (fun n : ℕ => ((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 t) := by
    have hev : ∀ᶠ (n : ℕ) in atTop, 1 ≤ ⌊t * (n : ℝ)⌋₊ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      apply Nat.le_floor
      have h1 : 1 / t < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have := (div_lt_iff₀ ht.1).mp h1
      push_cast
      linarith
    have h1 : ∀ᶠ (n : ℕ) in atTop,
        t - 2 / (n : ℝ) ≤ ((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ) ∧
        ((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ) ≤ t := by
      filter_upwards [Filter.eventually_ge_atTop 1, hev] with n hn hf
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub hf, Nat.cast_one]
      have hle : (⌊t * (n : ℝ)⌋₊ : ℝ) ≤ t * (n : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt ht.1) (le_of_lt hn_pos))
      have hgt : t * (n : ℝ) - 1 < (⌊t * (n : ℝ)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (t * (n : ℝ)); linarith
      constructor
      · rw [le_div_iff₀ hn_pos]; field_simp [ne_of_gt hn_pos]; linarith
      · rw [div_le_iff₀ hn_pos]; linarith
    have hlo : Tendsto (fun n : ℕ => t - 2 / (n : ℝ)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_nat 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2)
  have hcont : Continuous (fun u : ℝ => Real.exp (-u) * u ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) := by
    fun_prop
  have hpois : Tendsto (fun n : ℕ =>
      Real.exp (-(((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ))) *
        (((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))
      atTop (𝓝 (Real.exp (-t) * t ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))) :=
    (hcont.tendsto t).comp hfloor_sub
  have hev_eq : ∀ᶠ n in atTop,
      |P.real {w | Pos (word (X n w)) ⌊t * (n : ℝ)⌋₊ = m} -
        Real.exp (-(((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ))) *
          (((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)| ≤
      (((m - 1) ^ 2 + (m - 1) + 1 : ℕ) : ℝ) / (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hk1 : 1 ≤ ⌊t * (n : ℝ)⌋₊ := by
      apply Nat.le_floor
      have h1 : 1 / t < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
      have := (div_lt_iff₀ ht.1).mp h1
      push_cast
      linarith
    have hkn : ⌊t * (n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith [ht.2])
    have hksub : ⌊t * (n : ℝ)⌋₊ - 1 ≤ n := le_trans (Nat.sub_le _ _) hkn
    change |P.real (X n ⁻¹' {r | Pos (word r) ⌊t * (n : ℝ)⌋₊ = m}) - _| ≤ _
    rw [hasLaw_preimage_real hX n, prob_pos_eq_m hn1 hm hk1 hkn]
    have hiff : m ≤ ⌊t * (n : ℝ)⌋₊ ↔ m - 1 ≤ ⌊t * (n : ℝ)⌋₊ - 1 := by omega
    have hsub : ⌊t * (n : ℝ)⌋₊ - m = ⌊t * (n : ℝ)⌋₊ - 1 - (m - 1) := by omega
    simp_rw [hiff, hsub]
    exact binom_poisson_bound hn1 hksub
  have herr0 : Tendsto (fun n : ℕ =>
      P.real {w | Pos (word (X n w)) ⌊t * (n : ℝ)⌋₊ = m} -
        Real.exp (-(((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ))) *
          (((⌊t * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrhs := tendsto_const_div_nat (((m - 1) ^ 2 + (m - 1) + 1 : ℕ) : ℝ)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using hev_eq) hrhs
  have hadd := herr0.add hpois
  simpa using hadd

lemma scaling_dist_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      Tendsto (fun n : ℕ =>
        P.real {w | |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) -
          limitCurve m t| < ε})
        atTop (𝓝 (Real.exp (-t) * t ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))) := by
  have htpos : 0 < t := ht.1
  have hgap_down : 0 < limitCurve m t - limitCurve (m + 1) t := by
    rw [limitCurve_sub_succ]
    positivity
  let ε₀ : ℝ :=
    if m = 1 then (limitCurve 1 t - limitCurve 2 t) / 3
    else min ((limitCurve m t - limitCurve (m + 1) t) / 3)
             ((limitCurve (m - 1) t - limitCurve m t) / 3)
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    split_ifs with hm1
    · subst hm1; linarith
    · have hgap_up : 0 < limitCurve (m - 1) t - limitCurve m t := by
        have hsucc : m - 1 + 1 = m := by omega
        have := limitCurve_sub_succ (m - 1) t
        rw [hsucc] at this
        rw [this]
        positivity
      exact lt_min (by linarith) (by linarith)
  refine ⟨ε₀, hε₀_pos, fun ε hε => ?_⟩
  have hε_down : 2 * ε < limitCurve m t - limitCurve (m + 1) t := by
    have hle : ε ≤ (limitCurve m t - limitCurve (m + 1) t) / 3 := by
      refine le_trans hε.2 ?_
      dsimp [ε₀]
      split_ifs with hm1
      · subst hm1; exact le_rfl
      · exact min_le_left _ _
    linarith [hε.1]
  let A (n : ℕ) : Set Ω := {w | Pos (word (X n w)) ⌊t * (n : ℝ)⌋₊ = m}
  let B (n : ℕ) : Set Ω :=
    {w | |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve m t| < ε}
  let E_m (n : ℕ) : Set Ω :=
    {w | ε ≤ |(branch (word (X n w)) m ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve m t|}
  let E_succ (n : ℕ) : Set Ω :=
    {w | ε ≤ |(branch (word (X n w)) (m + 1) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve (m + 1) t|}
  let E_pred (n : ℕ) : Set Ω :=
    if m = 1 then ∅
    else {w | ε ≤ |(branch (word (X n w)) (m - 1) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve (m - 1) t|}
  have hA_minus_B : ∀ n, A n \ B n ⊆ E_m n := by
    intro n w ⟨hwA, hwB⟩
    simp only [A, B, E_m, Set.mem_ofPred_eq, not_lt] at hwA hwB ⊢
    rw [pos_pos_eq_branch, hwA] at hwB
    exact hwB
  have hB_minus_A : ∀ᶠ n in atTop, B n \ A n ⊆ E_succ n ∪ E_pred n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1 : 1 ≤ ⌊t * (n : ℝ)⌋₊ := by
      apply Nat.le_floor
      have h1 : 1 / t < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
      have := (div_lt_iff₀ ht.1).mp h1
      push_cast
      linarith
    intro w ⟨hwB, hwA⟩
    simp only [A, B, Set.mem_ofPred_eq] at hwA hwB
    set m' := Pos (word (X n w)) ⌊t * (n : ℝ)⌋₊
    have hm'1 : 1 ≤ m' := pos_ge_one _ hk1
    have hne : m' ≠ m := hwA
    rw [pos_pos_eq_branch] at hwB
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- m' < m, so m ≠ 1 and m' ≤ m - 1
      have hm_ne1 : m ≠ 1 := by omega
      right
      simp only [E_pred, hm_ne1, ↓reduceIte, Set.mem_ofPred_eq]
      have hle_br : (branch (word (X n w)) (m - 1) ⌊t * (n : ℝ)⌋₊ : ℝ) ≤
          (branch (word (X n w)) m' ⌊t * (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast branch_antitone _ hm'1 (by omega) _
      have hle_div : (branch (word (X n w)) (m - 1) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ≤
          (branch (word (X n w)) m' ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by gcongr
      have hε_up : 2 * ε < limitCurve (m - 1) t - limitCurve m t := by
        have hle : ε ≤ (limitCurve (m - 1) t - limitCurve m t) / 3 := by
          refine le_trans hε.2 ?_
          dsimp [ε₀]
          rw [if_neg hm_ne1]
          exact min_le_right _ _
        linarith [hε.1]
      have hlt_val := (abs_lt.mp hwB).2
      rw [le_abs]
      right
      linarith
    · -- m' > m, so m + 1 ≤ m'
      left
      simp only [E_succ, Set.mem_ofPred_eq]
      have hle_br : (branch (word (X n w)) m' ⌊t * (n : ℝ)⌋₊ : ℝ) ≤
          (branch (word (X n w)) (m + 1) ⌊t * (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast branch_antitone _ (by omega) (by omega) _
      have hle_div : (branch (word (X n w)) m' ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ≤
          (branch (word (X n w)) (m + 1) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by gcongr
      have hgt_val := (abs_lt.mp hwB).1
      rw [le_abs]
      left
      linarith
  have hdiff_le : ∀ᶠ n in atTop,
      |P.real (B n) - P.real (A n)| ≤ P.real (E_m n) + P.real (E_succ n) + P.real (E_pred n) := by
    filter_upwards [hB_minus_A] with n hBA
    have h1 : P.real (A n) ≤ P.real (B n) + P.real (E_m n) := by
      calc
        P.real (A n) ≤ P.real (B n ∪ (A n \ B n)) :=
          measureReal_mono (fun w hw => by by_cases h : w ∈ B n <;> simp [h, hw]) (measure_ne_top P _)
        _ ≤ P.real (B n) + P.real (A n \ B n) := measureReal_union_le _ _
        _ ≤ P.real (B n) + P.real (E_m n) :=
            add_le_add le_rfl (measureReal_mono (hA_minus_B n) (measure_ne_top P _))
    have h2 : P.real (B n) ≤ P.real (A n) + P.real (E_succ n) + P.real (E_pred n) := by
      calc
        P.real (B n) ≤ P.real (A n ∪ (B n \ A n)) :=
          measureReal_mono (fun w hw => by by_cases h : w ∈ A n <;> simp [h, hw]) (measure_ne_top P _)
        _ ≤ P.real (A n) + P.real (B n \ A n) := measureReal_union_le _ _
        _ ≤ P.real (A n) + P.real (E_succ n ∪ E_pred n) :=
            add_le_add le_rfl (measureReal_mono hBA (measure_ne_top P _))
        _ ≤ P.real (A n) + (P.real (E_succ n) + P.real (E_pred n)) := by
            gcongr; exact measureReal_union_le _ _
        _ = P.real (A n) + P.real (E_succ n) + P.real (E_pred n) := by ring
    have hnn1 : 0 ≤ P.real (E_m n) := measureReal_nonneg
    have hnn2 : 0 ≤ P.real (E_succ n) := measureReal_nonneg
    have hnn3 : 0 ≤ P.real (E_pred n) := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hE1 : Tendsto (fun n => P.real (E_m n)) atTop (𝓝 0) :=
    tendsto_prob_branch_close hX ht hm hε.1
  have hE2 : Tendsto (fun n => P.real (E_succ n)) atTop (𝓝 0) :=
    tendsto_prob_branch_close hX ht (by omega) hε.1
  have hE3 : Tendsto (fun n => P.real (E_pred n)) atTop (𝓝 0) := by
    by_cases hm1 : m = 1
    · simp [E_pred, hm1]
    · simp only [E_pred, hm1, ↓reduceIte]
      exact tendsto_prob_branch_close hX ht (by omega) hε.1
  have hsum0 : Tendsto (fun n => P.real (E_m n) + P.real (E_succ n) + P.real (E_pred n)) atTop (𝓝 0) := by
    simpa using (hE1.add hE2).add hE3
  have hBA0 : Tendsto (fun n => P.real (B n) - P.real (A n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using hdiff_le) hsum0
  have hA := tendsto_prob_pos_eq hX ht hm
  have hsum := hBA0.add hA
  rw [zero_add] at hsum
  exact hsum.congr fun n => by dsimp [A, B]; ring

lemma not_converge_in_prob_scaling {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) :
    ∃ ε > 0, ¬ Tendsto (fun n : ℕ =>
      P.real {w | ε ≤ |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - c|})
      atTop (𝓝 0) := by
  obtain ⟨ε₁, hε₁, hT1⟩ := scaling_dist_limit hX ht (m := 1) le_rfl
  obtain ⟨ε₂, hε₂, hT2⟩ := scaling_dist_limit hX ht (m := 2) (by decide)
  have hgap : 0 < limitCurve 1 t - limitCurve 2 t := by
    rw [limitCurve_sub_succ]; positivity [ht.1]
  let δ := min (min ε₁ ε₂) ((limitCurve 1 t - limitCurve 2 t) / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min hε₁ hε₂) (by linarith)
  refine ⟨δ, hδ_pos, fun hconv => ?_⟩
  by_cases hc : 2 * δ ≤ |limitCurve 1 t - c|
  · have hsub : ∀ n,
        {w | |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve 1 t| < δ} ⊆
        {w | δ ≤ |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - c|} := by
      intro n w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      set y := (Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)
      have htri : |limitCurve 1 t - c| ≤ |y - limitCurve 1 t| + |y - c| := by
        rw [abs_sub_comm y (limitCurve 1 t)]
        exact abs_sub_le (limitCurve 1 t) y c
      linarith
    have hlim := hT1 δ ⟨hδ_pos, le_trans (min_le_left _ _) (min_le_left _ _)⟩
    have hle : Real.exp (-t) * t ^ (1 - 1) / (Nat.factorial (1 - 1) : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim hconv
        (Eventually.of_forall fun n => measureReal_mono (hsub n) (measure_ne_top _ _))
    have hpos : 0 < Real.exp (-t) * t ^ (1 - 1) / (Nat.factorial (1 - 1) : ℝ) := by
      have := ht.1; positivity
    linarith
  · push Not at hc
    have hc2 : 2 * δ ≤ |limitCurve 2 t - c| := by
      have hδ4 : δ ≤ (limitCurve 1 t - limitCurve 2 t) / 4 := min_le_right _ _
      have htri := abs_sub_le (limitCurve 1 t) c (limitCurve 2 t)
      rw [abs_sub_comm c (limitCurve 2 t)] at htri
      rw [abs_of_pos hgap] at htri
      linarith
    have hsub : ∀ n,
        {w | |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - limitCurve 2 t| < δ} ⊆
        {w | δ ≤ |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - c|} := by
      intro n w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      set y := (Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)
      have htri : |limitCurve 2 t - c| ≤ |y - limitCurve 2 t| + |y - c| := by
        rw [abs_sub_comm y (limitCurve 2 t)]
        exact abs_sub_le (limitCurve 2 t) y c
      linarith
    have hlim := hT2 δ ⟨hδ_pos, le_trans (min_le_left _ _) (min_le_right _ _)⟩
    have hle : Real.exp (-t) * t ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim hconv
        (Eventually.of_forall fun n => measureReal_mono (hsub n) (measure_ne_top _ _))
    have hpos : 0 < Real.exp (-t) * t ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ) := by
      have := ht.1; positivity
    linarith

private lemma prob_pair_eq {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (uniformMapN n).real {r : MapN n | r i = r j} = 1 / (n : ℝ) := by
  rw [uniformMapN_real_apply]
  have hbi : (Finset.univ.filter fun r : MapN n => r ∈ {r : MapN n | r i = r j}) =
      Finset.univ.biUnion fun v : Fin n =>
        Finset.univ.filter fun r : MapN n =>
          (∀ x ∈ ({i, j} : Finset (Fin n)), r x = v) ∧ ((∅ : Finset (Fin n)).filter fun x => r x = v).card = 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, Finset.filter_empty, Finset.card_empty, and_true]
    constructor
    · intro h; exact ⟨r i, rfl, h.symm⟩
    · rintro ⟨v, rfl, h⟩; exact h.symm
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ v : Fin n,
        (Finset.univ.filter fun r : MapN n =>
          (∀ x ∈ ({i, j} : Finset (Fin n)), r x = v) ∧
            ((∅ : Finset (Fin n)).filter fun x => r x = v).card = 0).card = n ^ (n - 2) := by
      intro v
      have h := card_filter_count_eq_with_fixed (∅ : Finset (Fin n)) {i, j}
        (Finset.disjoint_empty_left _) v 0
      rw [Finset.card_pair hij] at h
      simpa using h
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fintype.card_fun, Fintype.card_fin]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (n - 2) := by
      rw [mul_assoc, ← pow_succ', ← pow_succ']
      congr 1; omega
    push_cast
    rw [hpow]
    field_simp [hn_ne]
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hr₁ hr₂
    exact hne (hr₁.1.1.symm.trans hr₂.1.1)

lemma unscaled_prob_identity {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → MapN n} (hX : IsUniformCoupling P X)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => P.real {w | Pos (Pos (word (X n w))) k = k}) atTop (𝓝 1) := by
  have hcompl : ∀ n : ℕ, 1 ≤ n →
      P.real {w | Pos (Pos (word (X n w))) k = k} =
        1 - P.real {w | Pos (Pos (word (X n w))) k ≠ k} := by
    intro n _
    have hm : MeasurableSet {w | Pos (Pos (word (X n w))) k = k} := by
      change MeasurableSet (X n ⁻¹' {r | Pos (Pos (word r)) k = k})
      exact (hX.1 n) ((Set.to_countable _).measurableSet)
    have hc : ({w | Pos (Pos (word (X n w))) k = k})ᶜ =
        {w | Pos (Pos (word (X n w))) k ≠ k} := rfl
    have h := measureReal_compl (μ := P) hm
    have huniv : P.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [hc, huniv] at h
    linarith
  suffices h0 : Tendsto (fun n : ℕ => P.real {w | Pos (Pos (word (X n w))) k ≠ k}) atTop (𝓝 0) by
    have h1 : Tendsto (fun n : ℕ => 1 - P.real {w | Pos (Pos (word (X n w))) k ≠ k}) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    exact h1.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hcompl n hn).symm)
  have hle : ∀ᶠ n in atTop,
      P.real {w | Pos (Pos (word (X n w))) k ≠ k} ≤ ((k * k : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max k 2)] with n hn
    have hkn : k ≤ n := le_trans (le_max_left k 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right k 2) hn
    let S : Set (MapN n) := {r | Pos (Pos (word r)) k ≠ k}
    change P.real (X n ⁻¹' S) ≤ _
    rw [hasLaw_preimage_real hX n S]
    let pairs := ((Finset.univ : Finset (Fin n)).filter fun i => i.val < k) ×ˢ
                 ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k)
    let pairs' := pairs.filter fun p => p.1 ≠ p.2
    have hsub : S ⊆ ⋃ p ∈ pairs', {r : MapN n | r p.1 = r p.2} := by
      intro r hr
      simp only [S, Set.mem_ofPred_eq] at hr
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hno
      apply hr
      have hall : ∀ j ∈ Finset.Icc 1 k, Pos (word r) j = 1 := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        unfold Pos
        have hfilt : (Finset.Icc 1 j).filter (fun x => word r x = word r j) = {j} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hx1, hxj⟩, hwx⟩
            by_contra hne
            have hxn : x ≤ n := le_trans (le_trans hxj hj.2) hkn
            have hjn : j ≤ n := le_trans hj.2 hkn
            have hx' : word r x = (r ⟨x - 1, by omega⟩).val + 1 := by simp [word, hx1, hxn]
            have hj' : word r j = (r ⟨j - 1, by omega⟩).val + 1 := by simp [word, hj.1, hjn]
            rw [hx', hj'] at hwx
            have hreq : r ⟨x - 1, by omega⟩ = r ⟨j - 1, by omega⟩ := Fin.ext (by omega)
            have hmem : (⟨x - 1, by omega⟩, ⟨j - 1, by omega⟩) ∈ pairs' := by
              simp only [pairs', pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
              refine ⟨⟨by omega, by omega⟩, fun h => hne (by
                have := congrArg Fin.val h; dsimp at this; omega)⟩
            exact hno _ hmem hreq
          · rintro rfl
            exact ⟨⟨hj.1, le_rfl⟩, rfl⟩
        rw [hfilt, Finset.card_singleton]
      rw [pos_pos_eq_branch, hall k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)]
      unfold branch
      have hfilt : (Finset.Icc 1 k).filter (fun j => Pos (word r) j = 1) = Finset.Icc 1 k := by
        rw [Finset.filter_eq_self]
        exact hall
      rw [hfilt, Nat.card_Icc]
      omega
    have : Nonempty (MapN n) := ⟨id⟩
    have : IsProbabilityMeasure (uniformMapN n) := by unfold uniformMapN; infer_instance
    have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
      have : (Finset.univ.filter fun i : Fin n => i.val < k).card = (Finset.range k).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp at hi ⊢; exact hi
        · intro _ _ _ _ h; exact Fin.ext h
        · intro a ha; simp at ha; exact ⟨⟨a, by omega⟩, by simp [ha], rfl⟩
      simpa using this
    have hp_le : pairs'.card ≤ k * k := by
      calc
        pairs'.card ≤ pairs.card := Finset.card_filter_le _ _
        _ = k * k := by simp [pairs, hcard_lt]
    calc
      (uniformMapN n).real S
          ≤ (uniformMapN n).real (⋃ p ∈ pairs', {r : MapN n | r p.1 = r p.2}) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ p ∈ pairs', (uniformMapN n).real {r : MapN n | r p.1 = r p.2} :=
            measureReal_biUnion_finset_le _ _
      _ = ∑ _p ∈ pairs', (1 / (n : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            exact prob_pair_eq hn2 (Finset.mem_filter.mp hp).2
      _ = (pairs'.card : ℝ) / (n : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ((k * k : ℕ) : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hp_le) (Nat.cast_nonneg n)
  have hrhs := tendsto_const_div_nat ((k * k : ℕ) : ℝ)
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hle hrhs

/-! Section 6: Failure of unscaled a.s. convergence across couplings (cf. mo-236203-c2) -/

private lemma second_val (f : ℕ → ℕ) :
    (Pos (Pos f) 2 : ℝ) = if f 1 = f 2 then 1 else 2 := by
  have h1 : Pos f 1 = 1 := by
    unfold Pos
    rw [show Finset.Icc (1 : ℕ) 1 = insert 1 ∅ by decide, Finset.filter_insert]
    simp
  have h2 : ∀ u : ℕ → ℕ, Pos u 2 = if u 1 = u 2 then 2 else 1 := by
    intro u
    unfold Pos
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.filter_insert,
      show ({2} : Finset ℕ) = insert 2 ∅ by rfl, Finset.filter_insert]
    split <;> simp_all
  rw [h2, h1, h2]
  split <;> norm_num

private lemma pin_limit {f : ℕ → ℝ} {a b : ℝ} (ht : Tendsto f atTop (𝓝 a))
    (hf : ∃ᶠ n in atTop, f n = b) : a = b := by
  by_contra h
  exact hf (ht.eventually (eventually_ne_nhds h))

lemma exists_nonconvergent_unscaled_coupling :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ∀ n, Ω → MapN n),
      IsUniformCoupling P X ∧
      ¬ ∃ g : ℝ → ℝ, ∀ᵐ w ∂P, ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n : ℕ => (Pos (Pos (word (X n w))) k : ℝ)) atTop (𝓝 (g k)) := by
  have : ∀ n, IsProbabilityMeasure (uniformMapN n) := fun n => by
    let : Nonempty (MapN n) := ⟨id⟩
    unfold uniformMapN; infer_instance
  obtain ⟨Ω, mΩ, P, X, hm, hl, hi, hP⟩ := exists_hasLaw_indepFun MapN uniformMapN
  refine ⟨Ω, mΩ, P, hP, X, ⟨hm, hl⟩, ?_⟩
  rintro ⟨g, hg⟩
  let eqEvent (n : ℕ) : Set (MapN n) :=
    if h : 2 ≤ n then {r | r ⟨0, by omega⟩ = r ⟨1, by omega⟩} else ∅
  let neEvent (n : ℕ) : Set (MapN n) :=
    if h : 2 ≤ n then {r | r ⟨0, by omega⟩ ≠ r ⟨1, by omega⟩} else ∅
  have hfreq : ∀ (E : ∀ n, Set (MapN n)),
      (∑' n, P (X n ⁻¹' E n) = (⊤ : ENNReal)) →
      ∀ᵐ w ∂P, ∃ᶠ n in atTop, X n w ∈ E n := by
    intro E hdiv
    let s := fun n => X n ⁻¹' E n
    have hE : ∀ n, MeasurableSet (E n) := fun _ => (Set.to_countable _).measurableSet
    have hs : ∀ n, MeasurableSet (s n) := fun n => hm n (hE n)
    have hind : iIndepSet s P := (iIndepSet_iff_meas_biInter hs).2 fun t =>
      hi.measure_inter_preimage_eq_mul t (sets := E) (fun i _ => hE i)
    have hh : ∀ᵐ w ∂P, w ∈ limsup s atTop := by
      rw [ae_iff]
      change P (limsup s atTop)ᶜ = 0
      rw [prob_compl_eq_one_sub (MeasurableSet.measurableSet_limsup hs),
        measure_limsup_eq_one hs hind hdiv, tsub_self]
    exact hh.mono fun _ h => mem_limsup_iff_frequently_mem.mp h
  have hdiv_eq : ∑' n, P (X n ⁻¹' eqEvent n) = (⊤ : ENNReal) := by
    by_contra h
    apply Real.not_summable_natCast_inv
    have hsum_real : Summable (fun n : ℕ => (P (X n ⁻¹' eqEvent n)).toReal) :=
      ENNReal.summable_toReal h
    have hshift : Summable (fun n : ℕ => (P (X (n + 2) ⁻¹' eqEvent (n + 2))).toReal) :=
      (summable_nat_add_iff (f := fun n : ℕ => (P (X n ⁻¹' eqEvent n)).toReal) 2).mpr hsum_real
    have htail : (fun n : ℕ => (P (X (n + 2) ⁻¹' eqEvent (n + 2))).toReal) =
        fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹ := by
      ext n
      change P.real (X (n + 2) ⁻¹' eqEvent (n + 2)) = _
      rw [hasLaw_preimage_real ⟨hm, hl⟩ (n + 2) (eqEvent (n + 2))]
      simp only [eqEvent, show 2 ≤ n + 2 by omega, ↓reduceDIte]
      have hne01 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by simp
      rw [prob_pair_eq (by omega) hne01]
      simp [one_div]
    rw [htail] at hshift
    exact (summable_nat_add_iff 2).mp hshift
  have hdiv_ne : ∑' n, P (X n ⁻¹' neEvent n) = (⊤ : ENNReal) := by
    by_contra h
    have hsum_real : Summable (fun n : ℕ => (P (X n ⁻¹' neEvent n)).toReal) :=
      ENNReal.summable_toReal h
    have h0 := hsum_real.tendsto_atTop_zero
    have hge : ∀ n : ℕ, 2 ≤ n → (1 / 2 : ℝ) ≤ (P (X n ⁻¹' neEvent n)).toReal := by
      intro n hn
      change (1 / 2 : ℝ) ≤ P.real (X n ⁻¹' neEvent n)
      rw [hasLaw_preimage_real ⟨hm, hl⟩ n (neEvent n)]
      simp only [neEvent, hn, ↓reduceDIte]
      have hm_eq : MeasurableSet {r : MapN n | r ⟨0, by omega⟩ = r ⟨1, by omega⟩} :=
        (Set.to_countable _).measurableSet
      have hc := measureReal_compl (μ := uniformMapN n) hm_eq
      have huniv : (uniformMapN n).real Set.univ = 1 := by simp [Measure.real, measure_univ]
      have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      rw [huniv, prob_pair_eq hn hne01] at hc
      have hset : ({r : MapN n | r ⟨0, by omega⟩ = r ⟨1, by omega⟩})ᶜ =
          {r : MapN n | r ⟨0, by omega⟩ ≠ r ⟨1, by omega⟩} := rfl
      rw [← hset, hc]
      have : 1 / (n : ℝ) ≤ 1 / 2 := by
        gcongr; exact_mod_cast hn
      linarith
    have hle0 : (1 / 2 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h0
        (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn; exact hge n hn)
    linarith
  obtain ⟨w, hw, h0, h1⟩ := (hg.and ((hfreq eqEvent hdiv_eq).and (hfreq neEvent hdiv_ne))).exists
  have ht := hw 2 (by decide)
  have ha : g 2 = 1 := by
    apply pin_limit ht
    apply h0.mono
    intro n hn
    by_cases hn2 : 2 ≤ n
    · simp only [eqEvent, hn2, ↓reduceDIte, Set.mem_ofPred_eq] at hn
      rw [second_val]
      have hw1 : word (X n w) 1 = (X n w ⟨0, by omega⟩).val + 1 := by
        rw [word, dif_pos ⟨le_rfl, by omega⟩]
      have hw2 : word (X n w) 2 = (X n w ⟨1, by omega⟩).val + 1 := by
        rw [word, dif_pos ⟨by omega, hn2⟩]
      rw [hw1, hw2, hn]
      simp
    · simp [eqEvent, hn2] at hn
  have hb : g 2 = 2 := by
    apply pin_limit ht
    apply h1.mono
    intro n hn
    by_cases hn2 : 2 ≤ n
    · simp only [neEvent, hn2, ↓reduceDIte, Set.mem_ofPred_eq] at hn
      rw [second_val]
      have hw1 : word (X n w) 1 = (X n w ⟨0, by omega⟩).val + 1 := by
        rw [word, dif_pos ⟨le_rfl, by omega⟩]
      have hw2 : word (X n w) 2 = (X n w ⟨1, by omega⟩).val + 1 := by
        rw [word, dif_pos ⟨by omega, hn2⟩]
      have hne : word (X n w) 1 ≠ word (X n w) 2 := by
        rw [hw1, hw2]
        intro heq
        exact hn (Fin.ext (by omega))
      simp [hne]
    · simp [neEvent, hn2] at hn
  linarith

end OMA.P_mo_236203_c3

theorem OMA.solution : type_of% @OMA.S_mo_236203_c3.main := by
  open OMA.P_mo_236203_c3 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f k
    exact ⟨pos_pos_eq_branch f k, upperEnv_eq_branch_one f k, branch_one_eq_card_image f k⟩
  · intro m _
    exact contDiff_limitCurve m
  · exact one_sub_exp_neg_one_ne_two_div_pi
  · intro Ω _ P _ X hX
    exact ⟨fun m hm => uniform_branch_ae hX hm,
           upperEnv_ae hX,
           fun t ht m hm => scaling_dist_limit hX ht hm,
           fun t ht c => not_converge_in_prob_scaling hX ht c,
           fun k hk => unscaled_prob_identity hX hk⟩
  · exact exists_nonconvergent_unscaled_coupling
