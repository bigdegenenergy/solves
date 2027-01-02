import OMAStatements.S_mo_53542_c3

open OMA.S_mo_53542_c3

namespace OMA.P_mo_53542_c3

noncomputable section

lemma sum_union_le_sum {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_union_le_sum hf).trans (add_le_add le_rfl ih)

/-! Section 1: Basic properties of `cutNorm` and `coveringNumber` -/

lemma cutNorm_range_finite {n : ℕ} (A : Mat n) :
    (Set.range fun p : Finset (Fin n) × Finset (Fin n) =>
      |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|).Finite :=
  Set.finite_range _

lemma cutNorm_range_nonempty {n : ℕ} (A : Mat n) :
    (Set.range fun p : Finset (Fin n) × Finset (Fin n) =>
      |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|).Nonempty :=
  Set.range_nonempty _

lemma cutNorm_le_iff {n : ℕ} {A : Mat n} {ε : ℝ} :
    cutNorm A ≤ ε ↔ ∀ I J : Finset (Fin n), |∑ i ∈ I, ∑ j ∈ J, A i j| ≤ ε := by
  unfold cutNorm
  rw [csSup_le_iff (cutNorm_range_finite A).bddAbove (cutNorm_range_nonempty A)]
  constructor
  · intro h I J
    exact h _ ⟨(I, J), rfl⟩
  · rintro h _ ⟨⟨I, J⟩, rfl⟩
    exact h I J

lemma abs_rect_sum_le_cutNorm {n : ℕ} (A : Mat n) (I J : Finset (Fin n)) :
    |∑ i ∈ I, ∑ j ∈ J, A i j| ≤ cutNorm A :=
  le_csSup (cutNorm_range_finite A).bddAbove ⟨(I, J), rfl⟩

lemma cutNorm_nonneg {n : ℕ} (A : Mat n) : 0 ≤ cutNorm A := by
  have h := abs_rect_sum_le_cutNorm A ∅ ∅
  simpa using h

lemma cutNorm_sub_comm {n : ℕ} (A B : Mat n) :
    cutNorm (fun i j => A i j - B i j) = cutNorm (fun i j => B i j - A i j) := by
  apply le_antisymm <;> rw [cutNorm_le_iff] <;> intro I J
  · have h := abs_rect_sum_le_cutNorm (fun i j => B i j - A i j) I J
    have heq : ∑ i ∈ I, ∑ j ∈ J, (A i j - B i j) = -(∑ i ∈ I, ∑ j ∈ J, (B i j - A i j)) := by
      simp
    rw [heq, abs_neg]
    exact h
  · have h := abs_rect_sum_le_cutNorm (fun i j => A i j - B i j) I J
    have heq : ∑ i ∈ I, ∑ j ∈ J, (B i j - A i j) = -(∑ i ∈ I, ∑ j ∈ J, (A i j - B i j)) := by
      simp
    rw [heq, abs_neg]
    exact h

lemma cutNorm_sub_le_add {n : ℕ} (A B C : Mat n) :
    cutNorm (fun i j => A i j - C i j) ≤
      cutNorm (fun i j => A i j - B i j) + cutNorm (fun i j => B i j - C i j) := by
  rw [cutNorm_le_iff]
  intro I J
  have hsplit : ∑ i ∈ I, ∑ j ∈ J, (A i j - C i j) =
      (∑ i ∈ I, ∑ j ∈ J, (A i j - B i j)) + (∑ i ∈ I, ∑ j ∈ J, (B i j - C i j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_rect_sum_le_cutNorm _ I J) (abs_rect_sum_le_cutNorm _ I J))

lemma inCube_zero (n : ℕ) : inCube (fun _ _ : Fin n => (0 : ℝ)) :=
  fun _ _ => ⟨le_rfl, zero_le_one⟩

lemma inCube_one (n : ℕ) : inCube (fun _ _ : Fin n => (1 : ℝ)) :=
  fun _ _ => ⟨zero_le_one, le_rfl⟩

lemma net_nonempty {n : ℕ} {ε : ℝ} {S : Finset (Mat n)} (hS : IsCutNet ε S) : S.Nonempty := by
  obtain ⟨B, hB, _⟩ := hS.2 _ (inCube_zero n)
  exact ⟨B, hB⟩

lemma one_le_card_of_net {n : ℕ} {ε : ℝ} {S : Finset (Mat n)} (hS : IsCutNet ε S) :
    1 ≤ S.card :=
  Finset.one_le_card.mpr (net_nonempty hS)

lemma two_le_card_of_net {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hlt : ε < (n : ℝ) ^ 2 / 2)
    {S : Finset (Mat n)} (hS : IsCutNet ε S) : 2 ≤ S.card := by
  by_contra hlt2
  have hle1 : S.card ≤ 1 := by omega
  obtain ⟨B0, hB0, h0⟩ := hS.2 _ (inCube_zero n)
  obtain ⟨B1, hB1, h1⟩ := hS.2 _ (inCube_one n)
  have hEq : B0 = B1 := Finset.card_le_one.mp hle1 B0 hB0 B1 hB1
  subst hEq
  have htri : cutNorm (fun _ _ : Fin n => (1 : ℝ) - 0) ≤ 2 * ε := by
    calc cutNorm (fun _ _ : Fin n => (1 : ℝ) - 0)
        ≤ cutNorm (fun i j => (1 : ℝ) - B0 i j) + cutNorm (fun i j => B0 i j - 0) :=
          cutNorm_sub_le_add _ B0 _
      _ = cutNorm (fun i j => (1 : ℝ) - B0 i j) + cutNorm (fun i j => 0 - B0 i j) := by
          rw [cutNorm_sub_comm B0]
      _ ≤ ε + ε := add_le_add h1 h0
      _ = 2 * ε := by ring
  have hsum : |(∑ _i : Fin n, ∑ _j : Fin n, ((1 : ℝ) - 0))| ≤ 2 * ε :=
    (abs_rect_sum_le_cutNorm _ Finset.univ Finset.univ).trans htri
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← sq, abs_of_nonneg hn0] at hsum
  linarith

lemma coveringNumber_le_of_net {n : ℕ} {ε : ℝ} {S : Finset (Mat n)} (hS : IsCutNet ε S) :
    coveringNumber n ε ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma isLeast_coveringNumber_of_exists {n : ℕ} {ε : ℝ}
    (hex : ∃ S : Finset (Mat n), IsCutNet ε S) :
    IsLeast {m : ℕ | ∃ S : Finset (Mat n), IsCutNet ε S ∧ S.card = m} (coveringNumber n ε) := by
  obtain ⟨S, hS⟩ := hex
  have hne : {m : ℕ | ∃ S : Finset (Mat n), IsCutNet ε S ∧ S.card = m}.Nonempty :=
    ⟨S.card, S, hS, rfl⟩
  exact ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩

lemma coveringNumber_eq_one_of_ge {n : ℕ} {ε : ℝ} (hge : (n : ℝ) ^ 2 / 2 ≤ ε) :
    coveringNumber n ε = 1 := by
  let B : Mat n := fun _ _ => (1 / 2 : ℝ)
  have hnet : IsCutNet ε ({B} : Finset (Mat n)) := by
    refine ⟨?_, ?_⟩
    · intro M hM i j
      rw [Finset.mem_singleton.mp hM]
      norm_num [B]
    · intro A hA
      refine ⟨B, Finset.mem_singleton_self B, ?_⟩
      rw [cutNorm_le_iff]
      intro I J
      have h1 : ∀ i j, |A i j - B i j| ≤ 1 / 2 := fun i j => by
        have ⟨h0, h1⟩ := hA i j
        rw [abs_le]
        constructor <;> dsimp [B] <;> linarith
      calc |∑ i ∈ I, ∑ j ∈ J, (A i j - B i j)|
          ≤ ∑ i ∈ I, |∑ j ∈ J, (A i j - B i j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 i j)
        _ = (I.card : ℝ) * (J.card : ℝ) * (1 / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (n : ℝ) * (n : ℝ) * (1 / 2) := by
            have hI : (I.card : ℝ) ≤ n := by exact_mod_cast (show I.card ≤ n by simpa using Finset.card_le_univ I)
            have hJ : (J.card : ℝ) ≤ n := by exact_mod_cast (show J.card ≤ n by simpa using Finset.card_le_univ J)
            gcongr
        _ = (n : ℝ) ^ 2 / 2 := by ring
        _ ≤ ε := hge
  have hle : coveringNumber n ε ≤ 1 := by
    simpa using coveringNumber_le_of_net hnet
  have ⟨S, hS, hcard⟩ := (isLeast_coveringNumber_of_exists ⟨{B}, hnet⟩).1
  have hge1 : 1 ≤ coveringNumber n ε := by
    rw [← hcard]
    exact one_le_card_of_net hS
  omega

/-! Section 2: Finite Bernoulli Hoeffding lemma -/

lemma bernoulli_mgf_le {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) ≤ Real.exp (s ^ 2 / 8) := by
  by_cases hpz : p = 0
  · subst hpz; simp; positivity
  by_cases hpo : p = 1
  · subst hpo; simp; positivity
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have hq_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hpo)
  have hden_pos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := fun x => by positivity
  let φ : ℝ → ℝ := fun x => -x * p + Real.log (1 - p + p * Real.exp x)
  let q : ℝ → ℝ := fun x => p * Real.exp x / (1 - p + p * Real.exp x)
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (q x - p) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -t * p) (-p) x := by
      simpa using (hasDerivAt_id x).neg.mul_const p
    have h2 : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      rw [← zero_add (p * Real.exp x)]
      exact (hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_exp x).const_mul p)
    have h3 : HasDerivAt (fun t : ℝ => Real.log (1 - p + p * Real.exp t))
        (p * Real.exp x / (1 - p + p * Real.exp x)) x :=
      h2.log (ne_of_gt (hden_pos x))
    have hEq : -p + p * Real.exp x / (1 - p + p * Real.exp x) = q x - p := by
      dsimp [q]; ring
    rw [← hEq]
    exact h1.add h3
  have hq_deriv : ∀ x : ℝ, HasDerivAt (fun t => q t - p) (q x * (1 - q x)) x := fun x => by
    have hd : 1 - p + p * Real.exp x ≠ 0 := ne_of_gt (hden_pos x)
    have hnum : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      rw [← zero_add (p * Real.exp x)]
      exact (hasDerivAt_const x (1 - p)).add hnum
    have hEq : (p * Real.exp x * (1 - p + p * Real.exp x) - p * Real.exp x * (p * Real.exp x)) /
        (1 - p + p * Real.exp x) ^ 2 - 0 = q x * (1 - q x) := by
      dsimp [q]; field_simp; ring
    rw [← hEq]
    exact (hnum.div hden hd).sub (hasDerivAt_const x p)
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 - φ x
  let g' : ℝ → ℝ := fun x => x / 4 - (q x - p)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have hEq : ((2 : ℕ) * x ^ (2 - 1) : ℝ) / 8 = x / 4 := by norm_num; ring
      rw [← hEq]
      exact (hasDerivAt_pow 2 x).div_const 8
    exact h1.sub (hφ_deriv x)
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (1 / 4 - q x * (1 - q x)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact h1.sub (hq_deriv x)
  have hg'_mono : Monotone g' := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hg'_deriv x).differentiableAt
    · intro x
      rw [(hg'_deriv x).deriv]
      nlinarith [sq_nonneg (q x - 1 / 2)]
  have hg'_zero : g' 0 = 0 := by
    dsimp [g', q]
    simp
  have hg_zero : g 0 = 0 := by
    dsimp [g, φ]
    simp
  have hg_nonneg : 0 ≤ g s := by
    rcases le_total 0 s with hs | hs
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv, ← hg'_zero]
          exact hg'_mono (le_of_lt (by simpa using hx))
      rw [← hg_zero]
      exact hmono (Set.mem_Ici.mpr le_rfl) hs hs
    · have hanti : AntitoneOn g (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv, ← hg'_zero]
          exact hg'_mono (le_of_lt (by simpa using hx))
      rw [← hg_zero]
      exact hanti hs (Set.mem_Iic.mpr le_rfl) hs
  have hφ_le : φ s ≤ s ^ 2 / 8 := by dsimp [g] at hg_nonneg; linarith
  have hEq : (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) = Real.exp (φ s) := by
    dsimp [φ]
    rw [Real.exp_add, Real.exp_log (hden_pos s)]
    have hexp : Real.exp (-s * p) * (p * Real.exp s) = p * Real.exp (s * (1 - p)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 1; ring
    linarith [mul_add (Real.exp (-s * p)) (1 - p) (p * Real.exp s),
      mul_comm (Real.exp (-s * p)) (1 - p)]
  rw [hEq]
  exact Real.exp_le_exp.mpr hφ_le

lemma bernoulli_mgf_weight_le {p w s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw : |w| ≤ 1) :
    (1 - p) * Real.exp (-s * w * p) + p * Real.exp (s * w * (1 - p)) ≤ Real.exp (s ^ 2 / 8) := by
  have h1 := bernoulli_mgf_le (s := s * w) hp0 hp1
  have h2 : (s * w) ^ 2 / 8 ≤ s ^ 2 / 8 := by
    have hw2 : w ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg w]
    nlinarith [sq_nonneg s]
  calc (1 - p) * Real.exp (-s * w * p) + p * Real.exp (s * w * (1 - p))
      = (1 - p) * Real.exp (-(s * w) * p) + p * Real.exp ((s * w) * (1 - p)) := by
        have e1 : -s * w * p = -(s * w) * p := by ring
        have e2 : s * w * (1 - p) = (s * w) * (1 - p) := by ring
        rw [e1, e2]
    _ ≤ Real.exp ((s * w) ^ 2 / 8) := h1
    _ ≤ Real.exp (s ^ 2 / 8) := Real.exp_le_exp.mpr h2

def bernWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p i else 1 - p i

lemma bernWeight_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : ι → Bool) : 0 ≤ bernWeight p x := by
  apply Finset.prod_nonneg
  intro i _
  cases x i
  · simp; linarith [(hp i).2]
  · simp; exact (hp i).1

lemma sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ x : ι → Bool, bernWeight p x = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then p i else 1 - p i)
  have h1 : ∀ i : ι, (∑ b : Bool, if b then p i else 1 - p i) = 1 := fun i => by
    simp
  simp only [h1, Finset.prod_const_one] at h
  exact h.symm

lemma sum_bernWeight_exp_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p w : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hw : ∀ i, |w i| ≤ 1) (s : ℝ) :
    ∑ x : ι → Bool, bernWeight p x *
      Real.exp (s * ∑ i : ι, w i * ((if x i then (1 : ℝ) else 0) - p i)) ≤
      Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 8) := by
  have hprod : ∑ x : ι → Bool, bernWeight p x *
      Real.exp (s * ∑ i : ι, w i * ((if x i then (1 : ℝ) else 0) - p i)) =
      ∏ i : ι, ((1 - p i) * Real.exp (-s * w i * p i) +
        p i * Real.exp (s * w i * (1 - p i))) := by
    have hrewrite : ∀ x : ι → Bool,
        bernWeight p x *
          Real.exp (s * ∑ i : ι, w i * ((if x i then (1 : ℝ) else 0) - p i)) =
        ∏ i : ι, ((if x i then p i else 1 - p i) *
          Real.exp (s * w i * ((if x i then (1 : ℝ) else 0) - p i))) := fun x => by
      rw [bernWeight, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring_nf
    simp_rw [hrewrite]
    rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
      (if b then p i else 1 - p i) * Real.exp (s * w i * ((if b then (1 : ℝ) else 0) - p i)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, zero_sub]
    ring_nf
  rw [hprod]
  calc ∏ i : ι, ((1 - p i) * Real.exp (-s * w i * p i) +
          p i * Real.exp (s * w i * (1 - p i)))
      ≤ ∏ _i : ι, Real.exp (s ^ 2 / 8) := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ =>
          bernoulli_mgf_weight_le (hp i).1 (hp i).2 (hw i))
        have ⟨h0, h1⟩ := hp i
        positivity
    _ = Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 8) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1; ring

lemma hoeffding_upper_tail {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {p w : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hw : ∀ i, |w i| ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    {A : Finset (ι → Bool)}
    (hA : ∀ x ∈ A, t ≤ ∑ i : ι, w i * ((if x i then (1 : ℝ) else 0) - p i)) :
    ∑ x ∈ A, bernWeight p x ≤ Real.exp (-2 * t ^ 2 / (Fintype.card ι : ℝ)) := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let s : ℝ := 4 * t / (Fintype.card ι : ℝ)
  have hs : 0 ≤ s := by positivity
  have hmarkov : Real.exp (s * t) * ∑ x ∈ A, bernWeight p x ≤
      ∑ x : ι → Bool, bernWeight p x *
        Real.exp (s * ∑ i : ι, w i * ((if x i then (1 : ℝ) else 0) - p i)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (bernWeight_nonneg hp x) (Real.exp_nonneg _))
    have hxt : t ≤ ∑ i : ι, w i * ((if x i then (1 : ℝ) else 0) - p i) := hA x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt hs))
      (bernWeight_nonneg hp x)
  have hbound := hmarkov.trans (sum_bernWeight_exp_le hp hw s)
  have hpos : 0 < Real.exp (s * t) := Real.exp_pos _
  calc ∑ x ∈ A, bernWeight p x
      ≤ Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 8) / Real.exp (s * t) := by
        rw [le_div_iff₀ hpos]; linarith
    _ = Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 8 - s * t) := (Real.exp_sub _ _).symm
    _ = Real.exp (-2 * t ^ 2 / (Fintype.card ι : ℝ)) := by
        congr 1; dsimp [s]; field_simp; ring

lemma hoeffding_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {p w : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hw : ∀ i, |w i| ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    {A : Finset (ι → Bool)}
    (hA : ∀ x ∈ A, ∑ i : ι, w i * ((if x i then (1 : ℝ) else 0) - p i) ≤ -t) :
    ∑ x ∈ A, bernWeight p x ≤ Real.exp (-2 * t ^ 2 / (Fintype.card ι : ℝ)) := by
  have hw' : ∀ i, |-w i| ≤ 1 := fun i => by rw [abs_neg]; exact hw i
  refine hoeffding_upper_tail (w := fun i => -w i) hp hw' ht ?_
  intro x hx
  have h := hA x hx
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

/-! Section 3: Hoeffding randomized rounding upper bound -/

lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

lemma exists_net_hoeffding (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) (hε : 0 < ε) :
    ∃ S : Finset (Mat n), IsCutNet ε S ∧
      S.card ≤ (⌈2 * (n : ℝ) * Real.sqrt n / ε⌉₊ + 1) ^ (n ^ 2) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let q : ℕ := ⌈2 * (n : ℝ) * Real.sqrt n / ε⌉₊
  have hq_ge : 2 * (n : ℝ) * Real.sqrt n / ε ≤ (q : ℝ) := Nat.le_ceil _
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
  have hq_pos : 1 ≤ q := by exact_mod_cast hq_pos_real
  let G := Fin n → Fin n → Fin (q + 1)
  let Φ : G → Mat n := fun z i j => ((z i j : ℕ) : ℝ) / (q : ℝ)
  refine ⟨Finset.univ.image Φ, ⟨?_, ?_⟩, ?_⟩
  · intro B hB i j
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
    dsimp [Φ]
    positivity
  · intro A hA
    let k : Fin n → Fin n → ℕ := fun i j => min (q - 1) ⌊(q : ℝ) * A i j⌋₊
    have hk_le : ∀ i j, k i j ≤ q - 1 := fun i j => min_le_left _ _
    have hk_lo : ∀ i j, (k i j : ℝ) ≤ (q : ℝ) * A i j := fun i j => by
      have h1 : (k i j : ℝ) ≤ (⌊(q : ℝ) * A i j⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
      exact h1.trans (Nat.floor_le (mul_nonneg hq_pos_real.le (hA i j).1))
    have hk_hi : ∀ i j, (q : ℝ) * A i j ≤ (k i j : ℝ) + 1 := fun i j => by
      dsimp [k]
      by_cases hlt : ⌊(q : ℝ) * A i j⌋₊ ≤ q - 1
      · rw [min_eq_right hlt]
        exact (Nat.lt_floor_add_one _).le
      · have hge : q - 1 ≤ ⌊(q : ℝ) * A i j⌋₊ := by omega
        rw [min_eq_left hge]
        have hsub : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast Nat.sub_add_cancel hq_pos
        rw [hsub]
        exact mul_le_of_le_one_right hq_pos_real.le (hA i j).2
    let p : Fin n × Fin n → ℝ := fun ij => (q : ℝ) * A ij.1 ij.2 - (k ij.1 ij.2 : ℝ)
    have hp : ∀ ij, 0 ≤ p ij ∧ p ij ≤ 1 := fun ij => by
      constructor <;> dsimp [p] <;> linarith [hk_lo ij.1 ij.2, hk_hi ij.1 ij.2]
    let B : (Fin n × Fin n → Bool) → Mat n := fun x i j =>
      ((k i j + if x (i, j) then 1 else 0 : ℕ) : ℝ) / (q : ℝ)
    have hB_mem : ∀ x, B x ∈ Finset.univ.image Φ := fun x => by
      let z : G := fun i j => ⟨k i j + if x (i, j) then 1 else 0, by
        have := hk_le i j; cases x (i, j) <;> simp <;> omega⟩
      refine Finset.mem_image.mpr ⟨z, Finset.mem_univ z, ?_⟩
      funext i j
      dsimp [Φ, B, z]
    have hbad_pair : ∀ I J : Finset (Fin n),
        ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
            ε < |∑ i ∈ I, ∑ j ∈ J, (A i j - B x i j)|),
          bernWeight p x ≤ 2 * Real.exp (-8 * (n : ℝ)) := fun I J => by
      let w : Fin n × Fin n → ℝ := fun ij => if ij.1 ∈ I ∧ ij.2 ∈ J then 1 else 0
      have hw : ∀ ij, |w ij| ≤ 1 := fun ij => by
        dsimp [w]; split_ifs <;> norm_num
      have hsum_eq : ∀ x : Fin n × Fin n → Bool,
          ∑ i ∈ I, ∑ j ∈ J, (B x i j - A i j) =
            (1 / (q : ℝ)) * ∑ ij : Fin n × Fin n, w ij * ((if x ij then (1 : ℝ) else 0) - p ij) := fun x => by
        have hterm : ∀ i j, B x i j - A i j =
            (1 / (q : ℝ)) * (((if x (i, j) then (1 : ℝ) else 0) - p (i, j))) := fun i j => by
          dsimp [B, p]
          cases x (i, j)
          · simp; field_simp; try ring
          · simp; field_simp; try ring
        have h1 : ∑ ij : Fin n × Fin n, w ij * ((if x ij then (1 : ℝ) else 0) - p ij) =
            ∑ i ∈ I, ∑ j ∈ J, ((if x (i, j) then (1 : ℝ) else 0) - p (i, j)) := by
          rw [Fintype.sum_prod_type]
          simp only [w]
          rw [← Finset.sum_subset (Finset.subset_univ I)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun j hj => by simp [hi, hj]
            · intro j _ hj; simp [hj]
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => by simp [hi]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hterm i j
      let t : ℝ := (q : ℝ) * ε
      have ht : 0 ≤ t := by positivity
      let U := Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
        t < ∑ ij : Fin n × Fin n, w ij * ((if x ij then (1 : ℝ) else 0) - p ij))
      let L := Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
        ∑ ij : Fin n × Fin n, w ij * ((if x ij then (1 : ℝ) else 0) - p ij) < -t)
      have hsub : Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
          ε < |∑ i ∈ I, ∑ j ∈ J, (A i j - B x i j)|) ⊆ U ∪ L := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have habs : ε < |∑ i ∈ I, ∑ j ∈ J, (B x i j - A i j)| := by
          have hneg : ∑ i ∈ I, ∑ j ∈ J, (A i j - B x i j) =
              -(∑ i ∈ I, ∑ j ∈ J, (B x i j - A i j)) := by
            simp
          rwa [hneg, abs_neg] at hx
        rw [hsum_eq x, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (q : ℝ)),
          one_div, inv_mul_eq_div, lt_div_iff₀ hq_pos_real, mul_comm ε (q : ℝ)] at habs
        rw [Finset.mem_union]
        rcases lt_abs.mp habs with hpos | hneg
        · left; simp [U, t, hpos]
        · right; simp [L, t]; linarith
      have hcard_eq : (Fintype.card (Fin n × Fin n) : ℝ) = (n : ℝ) ^ 2 := by
        simp [sq]
      have hexp_le : -2 * t ^ 2 / (Fintype.card (Fin n × Fin n) : ℝ) ≤ -8 * (n : ℝ) := by
        rw [hcard_eq]
        have hqe : 2 * (n : ℝ) * Real.sqrt n ≤ t := by
          dsimp [t]
          rwa [div_le_iff₀ hε] at hq_ge
        have hsq : 4 * (n : ℝ) ^ 3 ≤ t ^ 2 := by
          have h1 : (2 * (n : ℝ) * Real.sqrt n) ^ 2 ≤ t ^ 2 :=
            pow_le_pow_left₀ (by positivity) hqe 2
          have h2 : (2 * (n : ℝ) * Real.sqrt n) ^ 2 = 4 * (n : ℝ) ^ 3 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
            ring
          linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
        nlinarith
      calc ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
              ε < |∑ i ∈ I, ∑ j ∈ J, (A i j - B x i j)|), bernWeight p x
          ≤ ∑ x ∈ U ∪ L, bernWeight p x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => bernWeight_nonneg hp x)
        _ ≤ (∑ x ∈ U, bernWeight p x) + (∑ x ∈ L, bernWeight p x) :=
            sum_union_le_sum (fun x => bernWeight_nonneg hp x)
        _ ≤ Real.exp (-2 * t ^ 2 / (Fintype.card (Fin n × Fin n) : ℝ)) +
            Real.exp (-2 * t ^ 2 / (Fintype.card (Fin n × Fin n) : ℝ)) :=
            add_le_add
              (hoeffding_upper_tail hp hw ht fun x hx => le_of_lt (Finset.mem_filter.mp hx).2)
              (hoeffding_lower_tail hp hw ht fun x hx => le_of_lt (Finset.mem_filter.mp hx).2)
        _ ≤ Real.exp (-8 * (n : ℝ)) + Real.exp (-8 * (n : ℝ)) :=
            add_le_add (Real.exp_le_exp.mpr hexp_le) (Real.exp_le_exp.mpr hexp_le)
        _ = 2 * Real.exp (-8 * (n : ℝ)) := by ring
    let Bad := Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
      ¬ cutNorm (fun i j => A i j - B x i j) ≤ ε)
    have hBad_sub : Bad ⊆ Finset.univ.biUnion (fun pIJ : Finset (Fin n) × Finset (Fin n) =>
        Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
          ε < |∑ i ∈ pIJ.1, ∑ j ∈ pIJ.2, (A i j - B x i j)|)) := by
      intro x hx
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, cutNorm_le_iff,
        not_forall, not_le] at hx
      obtain ⟨I, J, hIJ⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨(I, J), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIJ⟩⟩
    have hBad_sum : ∑ x ∈ Bad, bernWeight p x < 1 := by
      have h1 : ∑ x ∈ Bad, bernWeight p x ≤
          ∑ pIJ : Finset (Fin n) × Finset (Fin n),
            ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
              ε < |∑ i ∈ pIJ.1, ∑ j ∈ pIJ.2, (A i j - B x i j)|), bernWeight p x :=
        (Finset.sum_le_sum_of_subset_of_nonneg hBad_sub
          (fun x _ _ => bernWeight_nonneg hp x)).trans
          (sum_biUnion_le_sum (fun x => bernWeight_nonneg hp x))
      have h2 : ∑ pIJ : Finset (Fin n) × Finset (Fin n),
            ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n → Bool =>
              ε < |∑ i ∈ pIJ.1, ∑ j ∈ pIJ.2, (A i j - B x i j)|), bernWeight p x ≤
          (4 : ℝ) ^ n * (2 * Real.exp (-8 * (n : ℝ))) := by
        calc _ ≤ ∑ _pIJ : Finset (Fin n) × Finset (Fin n), (2 * Real.exp (-8 * (n : ℝ))) :=
              Finset.sum_le_sum fun pIJ _ => hbad_pair pIJ.1 pIJ.2
          _ = (Fintype.card (Finset (Fin n) × Finset (Fin n)) : ℝ) * (2 * Real.exp (-8 * (n : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (4 : ℝ) ^ n * (2 * Real.exp (-8 * (n : ℝ))) := by
              congr 1
              have hc : Fintype.card (Finset (Fin n) × Finset (Fin n)) = 4 ^ n := by
                simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
                rw [← mul_pow]
                norm_num
              exact_mod_cast hc
      have h3 : (4 : ℝ) ^ n * (2 * Real.exp (-8 * (n : ℝ))) < 1 := by
        have hexp8 : (256 : ℝ) < Real.exp 8 := by
          have h2e := exp_one_gt_two
          have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at hpow
          norm_num at hpow
          exact hpow
        have hstep : 4 * Real.exp (-8) < 1 / 4 := by
          rw [Real.exp_neg]
          rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 8)]
          linarith
        have hrew : (4 : ℝ) ^ n * (2 * Real.exp (-8 * (n : ℝ))) = 2 * (4 * Real.exp (-8)) ^ n := by
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
        rw [hrew]
        have hpow_le : (4 * Real.exp (-8)) ^ n ≤ (1 / 4 : ℝ) ^ n :=
          pow_le_pow_left₀ (by positivity) hstep.le n
        have hpow_lt : (1 / 4 : ℝ) ^ n ≤ 1 / 4 := by
          calc (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
            _ = 1 / 4 := pow_one _
        linarith
      exact lt_of_le_of_lt (h1.trans h2) h3
    have hex_good : ∃ x : Fin n × Fin n → Bool, x ∉ Bad := by
      by_contra hall
      push Not at hall
      have hBad_eq : Bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hBad_eq, sum_bernWeight] at hBad_sum
      exact lt_irrefl 1 hBad_sum
    obtain ⟨x, hx⟩ := hex_good
    have hgood : cutNorm (fun i j => A i j - B x i j) ≤ ε := by
      simpa [Bad] using hx
    exact ⟨B x, hB_mem x, hgood⟩
  · calc (Finset.univ.image Φ).card ≤ (Finset.univ : Finset G).card := Finset.card_image_le
      _ = Fintype.card G := Finset.card_univ
      _ = (q + 1) ^ (n ^ 2) := by
          simp [G, pow_two, pow_mul]

/-! Section 4: Clamped Frieze-Kannan upper bound -/

def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  dsimp [clamp01]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma sq_sub_clamp01_le {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (a - clamp01 x) ^ 2 ≤ (a - x) ^ 2 := by
  dsimp [clamp01]
  rcases le_total x 0 with hx0 | hx0
  · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0]
    nlinarith
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx0]
    · rw [min_eq_left hx1, max_eq_right zero_le_one]
      nlinarith

abbrev FKStep (n : ℕ) := Bool × Finset (Fin n) × Finset (Fin n)

def fkApply {n : ℕ} (η : ℝ) (B : Mat n) : Option (FKStep n) → Mat n
  | none => B
  | some (b, I, J) =>
      fun i j => clamp01 (B i j + if i ∈ I ∧ j ∈ J then (if b then η else -η) else 0)

def fkRun {n : ℕ} (η : ℝ) : (m : ℕ) → (Fin m → Option (FKStep n)) → Mat n
  | 0, _ => fun _ _ => (1 / 2 : ℝ)
  | m + 1, f => fkApply η (fkRun η m (fun i => f i.castSucc)) (f (Fin.last m))

lemma fkRun_nonneg {n : ℕ} (η : ℝ) :
    ∀ (m : ℕ) (f : Fin m → Option (FKStep n)) (i j : Fin n), 0 ≤ fkRun η m f i j
  | 0, _, _, _ => by dsimp [fkRun]; norm_num
  | m + 1, f, i, j => by
      dsimp [fkRun]
      cases h : f (Fin.last m) with
      | none => exact fkRun_nonneg η m _ i j
      | some st =>
          rcases st with ⟨b, I, J⟩
          exact (clamp01_mem _).1

def fkSnoc {n m : ℕ} (f : Fin m → Option (FKStep n)) (x : Option (FKStep n)) :
    Fin (m + 1) → Option (FKStep n) :=
  fun i => if h : (i : ℕ) < m then f ⟨i, h⟩ else x

lemma fkRun_fkSnoc {n m : ℕ} (η : ℝ) (f : Fin m → Option (FKStep n)) (x : Option (FKStep n)) :
    fkRun η (m + 1) (fkSnoc f x) = fkApply η (fkRun η m f) x := by
  dsimp [fkRun]
  have hlast : fkSnoc f x (Fin.last m) = x := by simp [fkSnoc]
  have hcast : (fun i : Fin m => fkSnoc f x i.castSucc) = f := by
    funext i; simp [fkSnoc, i.isLt]
  rw [hlast, hcast]

lemma fkRun_progress {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (A : Mat n) (hA : inCube A) :
    ∀ m : ℕ, ∃ f : Fin m → Option (FKStep n),
      cutNorm (fun i j => A i j - fkRun (ε / (n : ℝ) ^ 2) m f i j) ≤ ε ∨
      (∑ i : Fin n, ∑ j : Fin n, (A i j - fkRun (ε / (n : ℝ) ^ 2) m f i j) ^ 2) +
        (m : ℝ) * (ε ^ 2 / (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 / 4 := by
  let η : ℝ := ε / (n : ℝ) ^ 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro m
  induction m with
  | zero =>
      refine ⟨Fin.elim0, Or.inr ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, fkRun]
      calc ∑ i : Fin n, ∑ j : Fin n, (A i j - (1 / 2 : ℝ)) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have ⟨h0, h1⟩ := hA i j
            nlinarith
        _ = (n : ℝ) ^ 2 / 4 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  | succ m ih =>
      obtain ⟨f, hcut | henergy⟩ := ih
      · refine ⟨fkSnoc f none, Or.inl ?_⟩
        rw [fkRun_fkSnoc]
        exact hcut
      · let B := fkRun η m f
        by_cases hcut : cutNorm (fun i j => A i j - B i j) ≤ ε
        · refine ⟨fkSnoc f none, Or.inl ?_⟩
          rw [fkRun_fkSnoc]
          exact hcut
        · rw [cutNorm_le_iff] at hcut
          push Not at hcut
          obtain ⟨I, J, hIJ⟩ := hcut
          let S_IJ : ℝ := ∑ i ∈ I, ∑ j ∈ J, (A i j - B i j)
          let b : Bool := decide (0 ≤ S_IJ)
          let s : ℝ := if b then 1 else -1
          have hs_mul : ε < s * S_IJ := by
            dsimp [s, b, S_IJ] at hIJ ⊢
            by_cases h0 : 0 ≤ ∑ i ∈ I, ∑ j ∈ J, (A i j - B i j)
            · simp only [h0, decide_true, ↓reduceIte, one_mul]
              rwa [abs_of_nonneg h0] at hIJ
            · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
              rwa [abs_of_neg (lt_of_not_ge h0)] at hIJ
          have hs_sq : s ^ 2 = 1 := by dsimp [s]; cases b <;> norm_num
          let st : Option (FKStep n) := some (b, I, J)
          refine ⟨fkSnoc f st, Or.inr ?_⟩
          rw [fkRun_fkSnoc]
          let δ : Fin n → Fin n → ℝ := fun i j => if i ∈ I ∧ j ∈ J then s * η else 0
          have hclamp : ∀ i j, (A i j - fkApply η B st i j) ^ 2 ≤ (A i j - (B i j + δ i j)) ^ 2 := by
            intro i j
            have hstep : fkApply η B st i j = clamp01 (B i j + δ i j) := by
              dsimp [fkApply, st, δ, s]
              cases b <;> simp
            rw [hstep]
            exact sq_sub_clamp01_le (hA i j).1 (hA i j).2
          have hexpand : ∑ i : Fin n, ∑ j : Fin n, (A i j - (B i j + δ i j)) ^ 2 =
              (∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) ^ 2) -
              2 * s * η * S_IJ + η ^ 2 * ((I.card : ℝ) * (J.card : ℝ)) := by
            have hpt : ∀ i j, (A i j - (B i j + δ i j)) ^ 2 =
                (A i j - B i j) ^ 2 - 2 * δ i j * (A i j - B i j) + (δ i j) ^ 2 := fun i j => by ring
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            have hmid : ∑ i : Fin n, ∑ j : Fin n, 2 * δ i j * (A i j - B i j) = 2 * s * η * S_IJ := by
              dsimp [δ, S_IJ]
              rw [Finset.mul_sum]
              rw [← Finset.sum_subset (Finset.subset_univ I)]
              · refine Finset.sum_congr rfl fun i hi => ?_
                rw [Finset.mul_sum]
                rw [← Finset.sum_subset (Finset.subset_univ J)]
                · refine Finset.sum_congr rfl fun j hj => by
                    simp only [hi, hj, and_self, ↓reduceIte]; ring
                · intro j _ hj; simp [hj]
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ => by simp [hi]
            have hsq : ∑ i : Fin n, ∑ j : Fin n, (δ i j) ^ 2 =
                η ^ 2 * ((I.card : ℝ) * (J.card : ℝ)) := by
              dsimp [δ]
              rw [← Finset.sum_subset (Finset.subset_univ I)]
              · calc ∑ i ∈ I, ∑ j : Fin n, (if i ∈ I ∧ j ∈ J then s * η else 0) ^ 2
                    = ∑ i ∈ I, ∑ j ∈ J, η ^ 2 := by
                      refine Finset.sum_congr rfl fun i hi => ?_
                      rw [← Finset.sum_subset (Finset.subset_univ J)]
                      · refine Finset.sum_congr rfl fun j hj => by
                          simp [hi, hj, mul_pow, hs_sq]
                      · intro j _ hj; simp [hj]
                  _ = η ^ 2 * ((I.card : ℝ) * (J.card : ℝ)) := by
                      simp [Finset.sum_const, nsmul_eq_mul]; ring
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ => by simp [hi]
            rw [hmid, hsq]
          have hcard_le : (I.card : ℝ) * (J.card : ℝ) ≤ (n : ℝ) ^ 2 := by
            have hI : (I.card : ℝ) ≤ n := by exact_mod_cast (show I.card ≤ n by simpa using Finset.card_le_univ I)
            have hJ : (J.card : ℝ) ≤ n := by exact_mod_cast (show J.card ≤ n by simpa using Finset.card_le_univ J)
            nlinarith
          have hη_pos : 0 < η := by dsimp [η]; positivity
          have hdrop : ∑ i : Fin n, ∑ j : Fin n, (A i j - fkApply η B st i j) ^ 2 ≤
              (∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) ^ 2) - ε ^ 2 / (n : ℝ) ^ 2 := by
            calc ∑ i : Fin n, ∑ j : Fin n, (A i j - fkApply η B st i j) ^ 2
                ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j - (B i j + δ i j)) ^ 2 :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hclamp i j
              _ = (∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) ^ 2) -
                  2 * s * η * S_IJ + η ^ 2 * ((I.card : ℝ) * (J.card : ℝ)) := hexpand
              _ ≤ (∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) ^ 2) -
                  2 * η * ε + η ^ 2 * (n : ℝ) ^ 2 := by
                  have h1 : 2 * η * ε ≤ 2 * s * η * S_IJ := by
                    have := mul_le_mul_of_nonneg_left hs_mul.le (by positivity : 0 ≤ 2 * η)
                    linarith
                  have h2 : η ^ 2 * ((I.card : ℝ) * (J.card : ℝ)) ≤ η ^ 2 * (n : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_left hcard_le (sq_nonneg η)
                  linarith
              _ = (∑ i : Fin n, ∑ j : Fin n, (A i j - B i j) ^ 2) - ε ^ 2 / (n : ℝ) ^ 2 := by
                  dsimp [η]; field_simp; ring
          push_cast
          linarith

lemma exists_net_frieze_kannan (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) (hε : 0 < ε) :
    ∃ S : Finset (Mat n), IsCutNet ε S ∧
      S.card ≤ (1 + 2 ^ (2 * n + 1)) ^ (⌊(n : ℝ) ^ 4 / (4 * ε ^ 2)⌋₊ + 1) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let K : ℕ := ⌊(n : ℝ) ^ 4 / (4 * ε ^ 2)⌋₊ + 1
  let η : ℝ := ε / (n : ℝ) ^ 2
  refine ⟨Finset.univ.image (fkRun η K), ⟨?_, ?_⟩, ?_⟩
  · intro B hB i j
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB
    exact fkRun_nonneg η K f i j
  · intro A hA
    obtain ⟨f, hcut | henergy⟩ := fkRun_progress hn hε A hA K
    · exact ⟨fkRun η K f, Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩, hcut⟩
    · exfalso
      have hK_gt : (n : ℝ) ^ 4 / (4 * ε ^ 2) < (K : ℝ) := by
        dsimp [K]; exact_mod_cast Nat.lt_floor_add_one _
      have hterm : (n : ℝ) ^ 2 / 4 < (K : ℝ) * (ε ^ 2 / (n : ℝ) ^ 2) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2)] at hK_gt
        have hmul : (n : ℝ) ^ 2 / 4 * (n : ℝ) ^ 2 < (K : ℝ) * (ε ^ 2 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
          have h1 : (n : ℝ) ^ 2 / 4 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 / 4 := by ring
          have h2 : (K : ℝ) * (ε ^ 2 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = (K : ℝ) * ε ^ 2 := by
            field_simp
          rw [h1, h2]
          linarith
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j - fkRun η K f i j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
  · calc (Finset.univ.image (fkRun η K)).card
        ≤ (Finset.univ : Finset (Fin K → Option (FKStep n))).card := Finset.card_image_le
      _ = Fintype.card (Fin K → Option (FKStep n)) := Finset.card_univ
      _ = (1 + 2 ^ (2 * n + 1)) ^ K := by
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
            Fintype.card_bool, Fintype.card_finset]
          congr 1
          ring_nf

/-! Section 5: Elementary Khintchine and Littlewood 4/3 inequality -/

def rSign (b : Bool) : ℝ := if b then 1 else -1

lemma rSign_not (b : Bool) : rSign (!b) = -rSign b := by
  cases b <;> simp [rSign]

lemma rSign_sq (b : Bool) : rSign b ^ 2 = 1 := by
  cases b <;> simp [rSign]

lemma sum_rademacher_moments {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (s : Finset ι) :
    (∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 2 =
      (2 : ℝ) ^ (Fintype.card ι) * ∑ b ∈ s, (v b) ^ 2) ∧
    (∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 4 ≤
      3 * (2 : ℝ) ^ (Fintype.card ι) * (∑ b ∈ s, (v b) ^ 2) ^ 2) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      obtain ⟨ih2, ih4⟩ := ih
      let flip : (ι → Bool) → (ι → Bool) := fun σ => Function.update σ a (!σ a)
      have hflip_inv : Function.Involutive flip := fun σ => by
        funext b
        dsimp [flip]
        by_cases hba : b = a
        · subst hba; simp
        · simp [hba]
      have hflip_sum : ∀ σ, ∑ b ∈ s, v b * rSign (flip σ b) = ∑ b ∈ s, v b * rSign (σ b) := fun σ => by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hba : b ≠ a := fun h => ha (h ▸ hb)
        simp [flip, hba]
      have hflip_a : ∀ σ, rSign (flip σ a) = -rSign (σ a) := fun σ => by
        simp [flip, rSign_not]
      have hcard : (∑ _σ : ι → Bool, (1 : ℝ)) = (2 : ℝ) ^ (Fintype.card ι) := by
        simp [Finset.sum_const, Fintype.card_bool]
      have h2_eq : 2 * ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 2 =
          2 * ((∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 2) +
            (2 : ℝ) ^ (Fintype.card ι) * (v a) ^ 2) := by
        have hinv : ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (flip σ b)) ^ 2 =
            ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 2 :=
          Fintype.sum_equiv hflip_inv.toPerm _ _ (fun _ => rfl)
        calc 2 * ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 2
            = (∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 2) +
              (∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (flip σ b)) ^ 2) := by
                rw [hinv]; ring
          _ = ∑ σ : ι → Bool, ((v a * rSign (σ a) + ∑ b ∈ s, v b * rSign (σ b)) ^ 2 +
                (-v a * rSign (σ a) + ∑ b ∈ s, v b * rSign (σ b)) ^ 2) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun σ _ => ?_
                rw [Finset.sum_insert ha, Finset.sum_insert ha, hflip_sum, hflip_a]
                ring
          _ = ∑ σ : ι → Bool, (2 * (∑ b ∈ s, v b * rSign (σ b)) ^ 2 + 2 * (v a) ^ 2) := by
                refine Finset.sum_congr rfl fun σ _ => ?_
                have hsq := rSign_sq (σ a)
                linear_combination 2 * (v a) ^ 2 * hsq
          _ = 2 * ((∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 2) +
                (2 : ℝ) ^ (Fintype.card ι) * (v a) ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fun, Fintype.card_bool]
                simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                ring
      have h4_eq : 2 * ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 4 =
          2 * ((∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 4) +
            6 * (v a) ^ 2 * (∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 2) +
            (2 : ℝ) ^ (Fintype.card ι) * (v a) ^ 4) := by
        have hinv : ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (flip σ b)) ^ 4 =
            ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 4 :=
          Fintype.sum_equiv hflip_inv.toPerm _ _ (fun _ => rfl)
        calc 2 * ∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 4
            = (∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (σ b)) ^ 4) +
              (∑ σ : ι → Bool, (∑ b ∈ insert a s, v b * rSign (flip σ b)) ^ 4) := by
                rw [hinv]; ring
          _ = ∑ σ : ι → Bool, ((v a * rSign (σ a) + ∑ b ∈ s, v b * rSign (σ b)) ^ 4 +
                (-v a * rSign (σ a) + ∑ b ∈ s, v b * rSign (σ b)) ^ 4) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun σ _ => ?_
                rw [Finset.sum_insert ha, Finset.sum_insert ha, hflip_sum, hflip_a]
                ring
          _ = ∑ σ : ι → Bool, (2 * (∑ b ∈ s, v b * rSign (σ b)) ^ 4 +
                12 * (v a) ^ 2 * (∑ b ∈ s, v b * rSign (σ b)) ^ 2 + 2 * (v a) ^ 4) := by
                refine Finset.sum_congr rfl fun σ _ => ?_
                have hsq := rSign_sq (σ a)
                have hq : rSign (σ a) ^ 4 = 1 := by
                  calc rSign (σ a) ^ 4 = (rSign (σ a) ^ 2) ^ 2 := by ring
                    _ = 1 := by rw [hsq]; ring
                linear_combination 2 * (v a) ^ 4 * hq +
                  12 * (v a) ^ 2 * (∑ b ∈ s, v b * rSign (σ b)) ^ 2 * hsq
          _ = 2 * ((∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 4) +
                6 * (v a) ^ 2 * (∑ σ : ι → Bool, (∑ b ∈ s, v b * rSign (σ b)) ^ 2) +
                (2 : ℝ) ^ (Fintype.card ι) * (v a) ^ 4) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fun, Fintype.card_bool]
                simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                ring
      constructor
      · rw [Finset.sum_insert ha]
        linarith
      · rw [Finset.sum_insert ha]
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι) := by positivity
        nlinarith [sq_nonneg (v a ^ 2)]

lemma khintchine_l1_ge {k : ℕ} (v : Fin k → ℝ) :
    (2 : ℝ) ^ k * Real.sqrt (∑ b : Fin k, (v b) ^ 2) ≤
      Real.sqrt 3 * ∑ σ : Fin k → Bool, |∑ b : Fin k, v b * rSign (σ b)| := by
  let M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  let S2 : ℝ := ∑ b : Fin k, (v b) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  by_cases hS2z : S2 = 0
  · change M * Real.sqrt S2 ≤ _
    rw [hS2z, Real.sqrt_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2_nn (Ne.symm hS2z)
  let Z : (Fin k → Bool) → ℝ := fun σ => ∑ b : Fin k, v b * rSign (σ b)
  obtain ⟨hm2, hm4⟩ := sum_rademacher_moments v Finset.univ
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  rw [hcard] at hm2 hm4
  let A1 : ℝ := ∑ σ : Fin k → Bool, |Z σ|
  let A2 : ℝ := ∑ σ : Fin k → Bool, (Z σ) ^ 2
  let A3 : ℝ := ∑ σ : Fin k → Bool, |Z σ| ^ 3
  let A4 : ℝ := ∑ σ : Fin k → Bool, (Z σ) ^ 4
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2_eq : A2 = M * S2 := hm2
  have hA4_le : A4 ≤ 3 * M * S2 ^ 2 := hm4
  have hcs1 : A2 ^ 2 ≤ A1 * A3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool))
      (fun σ => Real.sqrt |Z σ|) (fun σ => |Z σ| * Real.sqrt |Z σ|)
    have hlhs : ∑ σ : Fin k → Bool, Real.sqrt |Z σ| * (|Z σ| * Real.sqrt |Z σ|) = A2 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsq : Real.sqrt |Z σ| * Real.sqrt |Z σ| = |Z σ| := Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |Z σ| * (|Z σ| * Real.sqrt |Z σ|)
          = |Z σ| * (Real.sqrt |Z σ| * Real.sqrt |Z σ|) := by ring
        _ = |Z σ| * |Z σ| := by rw [hsq]
        _ = (Z σ) ^ 2 := by rw [← sq, sq_abs]
    have hr1 : ∑ σ : Fin k → Bool, (Real.sqrt |Z σ|) ^ 2 = A1 :=
      Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (abs_nonneg _)
    have hr2 : ∑ σ : Fin k → Bool, (|Z σ| * Real.sqrt |Z σ|) ^ 2 = A3 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rw [hlhs, hr1, hr2] at h
    exact h
  have hcs2 : A3 ^ 2 ≤ A2 * A4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool))
      (fun σ => |Z σ|) (fun σ => (Z σ) ^ 2)
    have hlhs : ∑ σ : Fin k → Bool, |Z σ| * (Z σ) ^ 2 = A3 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← sq_abs (Z σ)]; ring
    have hr1 : ∑ σ : Fin k → Bool, |Z σ| ^ 2 = A2 :=
      Finset.sum_congr rfl fun σ _ => sq_abs _
    have hr2 : ∑ σ : Fin k → Bool, ((Z σ) ^ 2) ^ 2 = A4 :=
      Finset.sum_congr rfl fun σ _ => by ring
    rw [hlhs, hr1, hr2] at h
    exact h
  have hcomb : A2 ^ 4 ≤ A1 ^ 2 * (A2 * A4) := by
    calc A2 ^ 4 = (A2 ^ 2) ^ 2 := by ring
      _ ≤ (A1 * A3) ^ 2 := pow_le_pow_left₀ (sq_nonneg A2) hcs1 2
      _ = A1 ^ 2 * A3 ^ 2 := mul_pow _ _ _
      _ ≤ A1 ^ 2 * (A2 * A4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg A1)
  have hM2S2 : M ^ 2 * S2 ≤ 3 * A1 ^ 2 := by
    have h1 : (M * S2) ^ 4 ≤ A1 ^ 2 * ((M * S2) * (3 * M * S2 ^ 2)) := by
      calc (M * S2) ^ 4 = A2 ^ 4 := by rw [hA2_eq]
        _ ≤ A1 ^ 2 * (A2 * A4) := hcomb
        _ ≤ A1 ^ 2 * (A2 * (3 * M * S2 ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA4_le (by rw [hA2_eq]; positivity))
              (sq_nonneg A1)
        _ = A1 ^ 2 * ((M * S2) * (3 * M * S2 ^ 2)) := by rw [hA2_eq]
    have hpos : 0 < M ^ 2 * S2 ^ 3 := by positivity
    nlinarith
  have hsq : (M * Real.sqrt S2) ^ 2 ≤ (Real.sqrt 3 * A1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS2_nn, Real.sq_sqrt (by norm_num)]
    exact hM2S2
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle

def rectCutNorm {n k : ℕ} (Z : Fin n → Fin k → ℝ) : ℝ :=
  sSup (Set.range fun p : Finset (Fin n) × Finset (Fin k) =>
    |∑ i ∈ p.1, ∑ b ∈ p.2, Z i b|)

lemma rectCutNorm_le_iff {n k : ℕ} {Z : Fin n → Fin k → ℝ} {ε : ℝ} :
    rectCutNorm Z ≤ ε ↔ ∀ I : Finset (Fin n), ∀ J : Finset (Fin k),
      |∑ i ∈ I, ∑ b ∈ J, Z i b| ≤ ε := by
  unfold rectCutNorm
  rw [csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  constructor
  · intro h I J; exact h _ ⟨(I, J), rfl⟩
  · rintro h _ ⟨⟨I, J⟩, rfl⟩; exact h I J

lemma abs_rect_sum_le_rectCutNorm {n k : ℕ} (Z : Fin n → Fin k → ℝ)
    (I : Finset (Fin n)) (J : Finset (Fin k)) :
    |∑ i ∈ I, ∑ b ∈ J, Z i b| ≤ rectCutNorm Z :=
  le_csSup (Set.finite_range _).bddAbove ⟨(I, J), rfl⟩

lemma rectCutNorm_nonneg {n k : ℕ} (Z : Fin n → Fin k → ℝ) : 0 ≤ rectCutNorm Z := by
  have h := abs_rect_sum_le_rectCutNorm Z ∅ ∅
  simpa using h

lemma sum_abs_sign_le_four_rectCutNorm {n k : ℕ} (Z : Fin n → Fin k → ℝ) (σ : Fin k → Bool) :
    ∑ i : Fin n, |∑ b : Fin k, Z i b * rSign (σ b)| ≤ 4 * rectCutNorm Z := by
  classical
  let Ip : Finset (Fin n) := Finset.univ.filter (fun i => 0 ≤ ∑ b : Fin k, Z i b * rSign (σ b))
  let Im : Finset (Fin n) := Finset.univ.filter (fun i => ¬ 0 ≤ ∑ b : Fin k, Z i b * rSign (σ b))
  let Jp : Finset (Fin k) := Finset.univ.filter (fun b => σ b = true)
  let Jm : Finset (Fin k) := Finset.univ.filter (fun b => ¬ σ b = true)
  have hrow : ∀ i : Fin n, ∑ b : Fin k, Z i b * rSign (σ b) =
      (∑ b ∈ Jp, Z i b) - (∑ b ∈ Jm, Z i b) := fun i => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin k => σ b = true)]
    have hp : ∑ b ∈ Jp, Z i b * rSign (σ b) = ∑ b ∈ Jp, Z i b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbt : σ b = true := (Finset.mem_filter.mp hb).2
      simp [rSign, hbt]
    have hm : ∑ b ∈ Jm, Z i b * rSign (σ b) = -(∑ b ∈ Jm, Z i b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbf : σ b = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hb).2
      simp [rSign, hbf]
    change (∑ b ∈ Jp, Z i b * rSign (σ b)) + (∑ b ∈ Jm, Z i b * rSign (σ b)) = _
    rw [hp, hm]; ring
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n => 0 ≤ ∑ b : Fin k, Z i b * rSign (σ b))]
  have h1 : ∑ i ∈ Ip, |∑ b : Fin k, Z i b * rSign (σ b)| =
      (∑ i ∈ Ip, ∑ b ∈ Jp, Z i b) - (∑ i ∈ Ip, ∑ b ∈ Jm, Z i b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [abs_of_nonneg (Finset.mem_filter.mp hi).2, hrow i]
  have h2 : ∑ i ∈ Im, |∑ b : Fin k, Z i b * rSign (σ b)| =
      (∑ i ∈ Im, ∑ b ∈ Jm, Z i b) - (∑ i ∈ Im, ∑ b ∈ Jp, Z i b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2), hrow i]
    ring
  change (∑ i ∈ Ip, |∑ b : Fin k, Z i b * rSign (σ b)|) +
    (∑ i ∈ Im, |∑ b : Fin k, Z i b * rSign (σ b)|) ≤ 4 * rectCutNorm Z
  rw [h1, h2]
  have b1 := abs_rect_sum_le_rectCutNorm Z Ip Jp
  have b2 := abs_rect_sum_le_rectCutNorm Z Ip Jm
  have b3 := abs_rect_sum_le_rectCutNorm Z Im Jm
  have b4 := abs_rect_sum_le_rectCutNorm Z Im Jp
  linarith [le_abs_self (∑ i ∈ Ip, ∑ b ∈ Jp, Z i b),
    neg_le_abs (∑ i ∈ Ip, ∑ b ∈ Jm, Z i b),
    le_abs_self (∑ i ∈ Im, ∑ b ∈ Jm, Z i b),
    neg_le_abs (∑ i ∈ Im, ∑ b ∈ Jp, Z i b)]

lemma sum_row_l2_le_rectCutNorm {n k : ℕ} (Z : Fin n → Fin k → ℝ) :
    ∑ i : Fin n, Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) ≤
      4 * Real.sqrt 3 * rectCutNorm Z := by
  have hM : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsum : (2 : ℝ) ^ k * ∑ i : Fin n, Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) ≤
      Real.sqrt 3 * ((2 : ℝ) ^ k * (4 * rectCutNorm Z)) := by
    calc (2 : ℝ) ^ k * ∑ i : Fin n, Real.sqrt (∑ b : Fin k, (Z i b) ^ 2)
        = ∑ i : Fin n, (2 : ℝ) ^ k * Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, (Real.sqrt 3 * ∑ σ : Fin k → Bool, |∑ b : Fin k, Z i b * rSign (σ b)|) :=
          Finset.sum_le_sum fun i _ => khintchine_l1_ge (Z i)
      _ = Real.sqrt 3 * ∑ σ : Fin k → Bool, ∑ i : Fin n, |∑ b : Fin k, Z i b * rSign (σ b)| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ Real.sqrt 3 * ∑ _σ : Fin k → Bool, (4 * rectCutNorm Z) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun σ _ => sum_abs_sign_le_four_rectCutNorm Z σ)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt 3 * ((2 : ℝ) ^ k * (4 * rectCutNorm Z)) := by
          simp [Finset.sum_const, Fintype.card_bool]
  have h2 : (2 : ℝ) ^ k * ∑ i : Fin n, Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) ≤
      (2 : ℝ) ^ k * (4 * Real.sqrt 3 * rectCutNorm Z) := by linarith
  exact le_of_mul_le_mul_left h2 hM

lemma cutNorm_eq_rectCutNorm {n : ℕ} (Z : Mat n) : cutNorm Z = rectCutNorm Z := rfl

lemma cutNorm_transpose {n : ℕ} (Z : Mat n) :
    cutNorm (fun j i => Z i j) = cutNorm Z := by
  apply le_antisymm <;> rw [cutNorm_le_iff] <;> intro I J
  · have h := abs_rect_sum_le_cutNorm Z J I
    rwa [Finset.sum_comm]
  · have h := abs_rect_sum_le_cutNorm (fun j i => Z i j) J I
    rwa [Finset.sum_comm]

def pow43 (x : ℝ) : ℝ := (x ^ 4) ^ ((1 : ℝ) / 3)

lemma pow43_nonneg (x : ℝ) : 0 ≤ pow43 x :=
  Real.rpow_nonneg (by positivity) _

lemma pow43_zero : pow43 0 = 0 := by
  dsimp [pow43]
  rw [zero_pow (by norm_num), Real.zero_rpow (by norm_num)]

lemma pow43_cube {x : ℝ} (_hx : 0 ≤ x) : (pow43 x) ^ 3 = x ^ 4 := by
  dsimp [pow43]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma pow43_mul {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    pow43 (x * y) = pow43 x * pow43 y := by
  dsimp [pow43]
  rw [mul_pow, Real.mul_rpow (by positivity) (by positivity)]

lemma pow43_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : pow43 x ≤ pow43 y := by
  dsimp [pow43]
  exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hx hxy 4) (by norm_num)

lemma nat_le_pow43 {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) ≤ pow43 (m : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ 3 ≤ (pow43 (m : ℝ)) ^ 3 := by
    rw [pow43_cube (by positivity)]
    have hpow3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    nlinarith [show (m : ℝ) ^ 4 = (m : ℝ) ^ 3 * (m : ℝ) by ring]
  by_contra hlt
  push Not at hlt
  have h2 : (pow43 (m : ℝ)) ^ 3 < (m : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hlt (pow43_nonneg _) (by norm_num)
  linarith

lemma am_gm_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
  have h : u ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) =
      (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 := by ring
  nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]

lemma littlewood_four_thirds {n : ℕ} (Z : Mat n) :
    ∑ i : Fin n, ∑ j : Fin n, pow43 |Z i j| ≤ pow43 (4 * Real.sqrt 3 * cutNorm Z) := by
  let M : ℝ := 4 * Real.sqrt 3 * cutNorm Z
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (cutNorm_nonneg Z)
  let r : Fin n → ℝ := fun i => Real.sqrt (∑ j : Fin n, (Z i j) ^ 2)
  let c : Fin n → ℝ := fun j => Real.sqrt (∑ i : Fin n, (Z i j) ^ 2)
  have hr_sum : ∑ i : Fin n, r i ≤ M := sum_row_l2_le_rectCutNorm Z
  have hc_sum : ∑ j : Fin n, c j ≤ M := by
    have h := sum_row_l2_le_rectCutNorm (fun j i => Z i j)
    rwa [← cutNorm_eq_rectCutNorm, cutNorm_transpose] at h
  by_cases hMz : M = 0
  · have hZ0 : ∀ i j, Z i j = 0 := fun i j => by
      have hri0 : r i = 0 := by
        have hle : r i ≤ ∑ i' : Fin n, r i' :=
          Finset.single_le_sum (f := r) (fun i' _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
        linarith [Real.sqrt_nonneg (∑ j' : Fin n, (Z i j') ^ 2)]
      have hsq0 : ∑ j' : Fin n, (Z i j') ^ 2 = 0 := by
        have := congrArg (· ^ 2) hri0
        simpa [r, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using this
      have hterm0 : (Z i j) ^ 2 = 0 := by
        have hle : (Z i j) ^ 2 ≤ ∑ j' : Fin n, (Z i j') ^ 2 :=
          Finset.single_le_sum (f := fun j' => (Z i j') ^ 2) (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
        linarith [sq_nonneg (Z i j)]
      exact sq_eq_zero_iff.mp hterm0
    simp [hZ0, pow43_zero]
    exact pow43_nonneg _
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hMz)
  have hterm : ∀ i j : Fin n,
      3 * pow43 (|Z i j| / M) ≤
        (if r i = 0 then 0 else (Z i j) ^ 2 / (r i * M)) +
        (if c j = 0 then 0 else (Z i j) ^ 2 / (c j * M)) +
        (r i * c j) / M ^ 2 := fun i j => by
    by_cases hzij : Z i j = 0
    · rw [hzij, abs_zero, zero_div, pow43_zero, mul_zero]
      have hr_nn : 0 ≤ r i := Real.sqrt_nonneg _
      have hc_nn : 0 ≤ c j := Real.sqrt_nonneg _
      split_ifs <;> positivity
    · have hri_pos : 0 < r i := by
        apply Real.sqrt_pos.mpr
        have hpos : 0 < (Z i j) ^ 2 := sq_pos_of_ne_zero hzij
        exact lt_of_lt_of_le hpos
          (Finset.single_le_sum (f := fun j' => (Z i j') ^ 2) (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
      have hcj_pos : 0 < c j := by
        apply Real.sqrt_pos.mpr
        have hpos : 0 < (Z i j) ^ 2 := sq_pos_of_ne_zero hzij
        exact lt_of_lt_of_le hpos
          (Finset.single_le_sum (f := fun i' => (Z i' j) ^ 2) (fun i' _ => sq_nonneg _) (Finset.mem_univ i))
      rw [if_neg hri_pos.ne', if_neg hcj_pos.ne']
      let u := ((Z i j) ^ 2 / (r i * M)) ^ ((1 : ℝ) / 3)
      let v := ((Z i j) ^ 2 / (c j * M)) ^ ((1 : ℝ) / 3)
      let w := ((r i * c j) / M ^ 2) ^ ((1 : ℝ) / 3)
      have hu3 : u ^ 3 = (Z i j) ^ 2 / (r i * M) := by
        dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hv3 : v ^ 3 = (Z i j) ^ 2 / (c j * M) := by
        dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hw3 : w ^ 3 = (r i * c j) / M ^ 2 := by
        dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have huvw : u * v * w = pow43 (|Z i j| / M) := by
        have hcube : (u * v * w) ^ 3 = (pow43 (|Z i j| / M)) ^ 3 := by
          rw [mul_pow, mul_pow, hu3, hv3, hw3, pow43_cube (by positivity), div_pow,
            show |Z i j| ^ 4 = ((Z i j) ^ 2) ^ 2 by
              rw [show |Z i j| ^ 4 = (|Z i j| ^ 2) ^ 2 by ring, sq_abs]]
          field_simp
        have hnn1 : 0 ≤ u * v * w := by positivity
        have hnn2 : 0 ≤ pow43 (|Z i j| / M) := pow43_nonneg _
        exact le_antisymm
          (le_of_not_gt fun hgt => ne_of_lt (pow_lt_pow_left₀ hgt hnn2 (by norm_num)) hcube.symm)
          (le_of_not_gt fun hlt => ne_of_lt (pow_lt_pow_left₀ hlt hnn1 (by norm_num)) hcube)
      rw [← huvw, ← hu3, ← hv3, ← hw3]
      exact am_gm_three (by positivity) (by positivity) (by positivity)
  have hsum1 : ∑ i : Fin n, ∑ j : Fin n, (if r i = 0 then 0 else (Z i j) ^ 2 / (r i * M)) ≤ 1 := by
    calc ∑ i : Fin n, ∑ j : Fin n, (if r i = 0 then 0 else (Z i j) ^ 2 / (r i * M))
        = ∑ i : Fin n, r i / M := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hri : r i = 0
          · simp [hri]
          · simp only [hri, ↓reduceIte, ← Finset.sum_div]
            have hsq : ∑ j : Fin n, (Z i j) ^ 2 = (r i) ^ 2 :=
              (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
            rw [hsq]
            field_simp
      _ = (∑ i : Fin n, r i) / M := (Finset.sum_div _ _ _).symm
      _ ≤ M / M := div_le_div_of_nonneg_right hr_sum hM_pos.le
      _ = 1 := div_self hM_pos.ne'
  have hsum2 : ∑ i : Fin n, ∑ j : Fin n, (if c j = 0 then 0 else (Z i j) ^ 2 / (c j * M)) ≤ 1 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, (if c j = 0 then 0 else (Z i j) ^ 2 / (c j * M))
        = ∑ j : Fin n, c j / M := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hcj : c j = 0
          · simp [hcj]
          · simp only [hcj, ↓reduceIte, ← Finset.sum_div]
            have hsq : ∑ i : Fin n, (Z i j) ^ 2 = (c j) ^ 2 :=
              (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
            rw [hsq]
            field_simp
      _ = (∑ j : Fin n, c j) / M := (Finset.sum_div _ _ _).symm
      _ ≤ M / M := div_le_div_of_nonneg_right hc_sum hM_pos.le
      _ = 1 := div_self hM_pos.ne'
  have hsum3 : ∑ i : Fin n, ∑ j : Fin n, (r i * c j) / M ^ 2 ≤ 1 := by
    have heq : ∑ i : Fin n, ∑ j : Fin n, (r i * c j) / M ^ 2 =
        ((∑ i : Fin n, r i) * (∑ j : Fin n, c j)) / M ^ 2 := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [heq, div_le_one (by positivity)]
    have hr_nn : 0 ≤ ∑ i : Fin n, r i := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hc_nn : 0 ≤ ∑ j : Fin n, c j := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    nlinarith
  have htot : ∑ i : Fin n, ∑ j : Fin n, pow43 (|Z i j| / M) ≤ 1 := by
    have h3 : ∑ i : Fin n, ∑ j : Fin n, 3 * pow43 (|Z i j| / M) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((if r i = 0 then 0 else (Z i j) ^ 2 / (r i * M)) +
           (if c j = 0 then 0 else (Z i j) ^ 2 / (c j * M)) +
           (r i * c j) / M ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h3
    linarith
  have hscale : ∑ i : Fin n, ∑ j : Fin n, pow43 |Z i j| =
      pow43 M * ∑ i : Fin n, ∑ j : Fin n, pow43 (|Z i j| / M) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow43_mul hM_pos.le (by positivity), mul_div_cancel₀ _ hM_pos.ne']
  rw [hscale]
  calc pow43 M * ∑ i : Fin n, ∑ j : Fin n, pow43 (|Z i j| / M)
      ≤ pow43 M * 1 := mul_le_mul_of_nonneg_left htot (pow43_nonneg M)
    _ = pow43 M := mul_one _

/-! Section 6: Discrete Laplace lower bound via Littlewood 4/3 -/

lemma sum_exp_pow43_le {m L : ℕ} {t : ℝ} (ht : 0 ≤ t) (hL_pos : 1 ≤ L)
    (htL : 1 ≤ t * pow43 (L : ℝ)) (y : Fin (m + 1)) :
    ∑ a : Fin (m + 1), Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|) ≤ 1 + 4 * (L : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := exp_one_gt_two.le
  have htail : ∀ M : ℕ, ∑ d ∈ Finset.Icc 1 M, Real.exp (-t * pow43 (d : ℝ)) ≤ 2 * (L : ℝ) := by
    intro M
    let B := (Finset.range (M + 1)).biUnion (fun k => Finset.Icc (k * L + 1) ((k + 1) * L))
    have hsub : Finset.Icc 1 M ⊆ B := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      refine Finset.mem_biUnion.mpr ⟨(d - 1) / L, ?_, ?_⟩
      · rw [Finset.mem_range]
        have : (d - 1) / L ≤ d - 1 := Nat.div_le_self _ _
        omega
      · rw [Finset.mem_Icc]
        have h1 := Nat.div_add_mod (d - 1) L
        have h2 := Nat.mod_lt (d - 1) (by omega : 0 < L)
        have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd.1
        constructor
        · rw [mul_comm]; omega
        · rw [add_mul, one_mul, mul_comm ((d - 1) / L) L]; omega
    have hblock : ∀ k : ℕ,
        ∑ d ∈ Finset.Icc (k * L + 1) ((k + 1) * L), Real.exp (-t * pow43 (d : ℝ)) ≤
          (L : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
      have hcard_b : (Finset.Icc (k * L + 1) ((k + 1) * L)).card = L := by
        rw [Nat.card_Icc, add_mul, one_mul]; omega
      calc ∑ d ∈ Finset.Icc (k * L + 1) ((k + 1) * L), Real.exp (-t * pow43 (d : ℝ))
          ≤ ∑ _d ∈ Finset.Icc (k * L + 1) ((k + 1) * L), (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_Icc] at hd
            cases k with
            | zero =>
                simp only [pow_zero]
                exact Real.exp_le_one_iff.mpr (by nlinarith [pow43_nonneg (d : ℝ)])
            | succ k' =>
                have hk_pos : 1 ≤ k' + 1 := Nat.succ_pos _
                have hd_ge : ((k' + 1 : ℕ) : ℝ) * (L : ℝ) ≤ (d : ℝ) := by
                  exact_mod_cast (show (k' + 1) * L ≤ d by omega)
                have hpow_ge : ((k' + 1 : ℕ) : ℝ) ≤ t * pow43 (d : ℝ) := by
                  have h1 : pow43 (((k' + 1 : ℕ) : ℝ) * (L : ℝ)) ≤ pow43 (d : ℝ) :=
                    pow43_mono (by positivity) hd_ge
                  rw [pow43_mul (by positivity) (by positivity)] at h1
                  have h2 := nat_le_pow43 hk_pos
                  calc ((k' + 1 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
                    _ ≤ pow43 ((k' + 1 : ℕ) : ℝ) * (t * pow43 (L : ℝ)) :=
                        mul_le_mul h2 htL zero_le_one (pow43_nonneg _)
                    _ = t * (pow43 ((k' + 1 : ℕ) : ℝ) * pow43 (L : ℝ)) := by ring
                    _ ≤ t * pow43 (d : ℝ) := mul_le_mul_of_nonneg_left h1 ht
                calc Real.exp (-t * pow43 (d : ℝ))
                    ≤ Real.exp (-((k' + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
                  _ = (Real.exp 1)⁻¹ ^ (k' + 1) := by
                      rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul, mul_one]
                  _ ≤ (1 / 2 : ℝ) ^ (k' + 1) := by
                      refine pow_le_pow_left₀ (by positivity) ?_ _
                      rw [one_div]
                      exact inv_anti₀ (by norm_num) h2e
        _ = (L : ℝ) * (1 / 2 : ℝ) ^ k := by
            rw [Finset.sum_const, hcard_b, nsmul_eq_mul]
    have hgeom : ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have h := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (M + 1)
      rw [h]
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
      have hrew : ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by ring
      linarith
    calc ∑ d ∈ Finset.Icc 1 M, Real.exp (-t * pow43 (d : ℝ))
        ≤ ∑ d ∈ B, Real.exp (-t * pow43 (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.exp_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            ∑ d ∈ Finset.Icc (k * L + 1) ((k + 1) * L), Real.exp (-t * pow43 (d : ℝ)) :=
          sum_biUnion_le_sum (fun _ => Real.exp_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (M + 1), (L : ℝ) * (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => hblock k
      _ = (L : ℝ) * ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (L : ℝ) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * (L : ℝ) := by ring
  let S0 : Finset (Fin (m + 1)) := {y}
  let Spos : Finset (Fin (m + 1)) := Finset.univ.filter (fun a => (y : ℕ) < (a : ℕ))
  let Sneg : Finset (Fin (m + 1)) := Finset.univ.filter (fun a => (a : ℕ) < (y : ℕ))
  have hpart : (Finset.univ : Finset (Fin (m + 1))) ⊆ S0 ∪ (Spos ∪ Sneg) := by
    intro a _
    rcases lt_trichotomy (a : ℕ) (y : ℕ) with h | h | h
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext h))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hS0 : ∑ a ∈ S0, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|) = 1 := by
    simp [S0, pow43_zero]
  have hSpos : ∑ a ∈ Spos, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|) ≤
      ∑ d ∈ Finset.Icc 1 m, Real.exp (-t * pow43 (d : ℝ)) := by
    let g : Fin (m + 1) → ℕ := fun a => (a : ℕ) - (y : ℕ)
    have hinj : Set.InjOn g (Spos : Set (Fin (m + 1))) := by
      intro a ha b hb hab
      have ha' : (y : ℕ) < (a : ℕ) := (Finset.mem_filter.mp ha).2
      have hb' : (y : ℕ) < (b : ℕ) := (Finset.mem_filter.mp hb).2
      dsimp [g] at hab
      exact Fin.ext (by omega)
    have hsub : Spos.image g ⊆ Finset.Icc 1 m := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      have ha' : (y : ℕ) < (a : ℕ) := (Finset.mem_filter.mp ha).2
      have ha_lt : (a : ℕ) ≤ m := Nat.lt_succ_iff.mp a.isLt
      rw [Finset.mem_Icc]
      dsimp [g]; omega
    have hrew : ∑ a ∈ Spos, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|) =
        ∑ d ∈ Spos.image g, Real.exp (-t * pow43 (d : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : (y : ℕ) < (a : ℕ) := (Finset.mem_filter.mp ha).2
      have hcast : ((g a : ℕ) : ℝ) = (a : ℝ) - (y : ℝ) := by
        dsimp [g]; exact Nat.cast_sub ha'.le
      have hpos : (0 : ℝ) ≤ (a : ℝ) - (y : ℝ) := by
        have : (y : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha'.le
        linarith
      rw [hcast, abs_of_nonneg hpos]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.exp_nonneg _)
  have hSneg : ∑ a ∈ Sneg, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|) ≤
      ∑ d ∈ Finset.Icc 1 m, Real.exp (-t * pow43 (d : ℝ)) := by
    let g : Fin (m + 1) → ℕ := fun a => (y : ℕ) - (a : ℕ)
    have hinj : Set.InjOn g (Sneg : Set (Fin (m + 1))) := by
      intro a ha b hb hab
      have ha' : (a : ℕ) < (y : ℕ) := (Finset.mem_filter.mp ha).2
      have hb' : (b : ℕ) < (y : ℕ) := (Finset.mem_filter.mp hb).2
      dsimp [g] at hab
      exact Fin.ext (by omega)
    have hsub : Sneg.image g ⊆ Finset.Icc 1 m := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      have ha' : (a : ℕ) < (y : ℕ) := (Finset.mem_filter.mp ha).2
      have hy_lt : (y : ℕ) ≤ m := Nat.lt_succ_iff.mp y.isLt
      rw [Finset.mem_Icc]
      dsimp [g]; omega
    have hrew : ∑ a ∈ Sneg, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|) =
        ∑ d ∈ Sneg.image g, Real.exp (-t * pow43 (d : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : (a : ℕ) < (y : ℕ) := (Finset.mem_filter.mp ha).2
      have hcast : ((g a : ℕ) : ℝ) = (y : ℝ) - (a : ℝ) := by
        dsimp [g]; exact Nat.cast_sub ha'.le
      have hneg : (a : ℝ) - (y : ℝ) ≤ 0 := by
        have : (a : ℝ) ≤ (y : ℝ) := by exact_mod_cast ha'.le
        linarith
      rw [hcast, abs_of_nonpos hneg, neg_sub]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.exp_nonneg _)
  calc ∑ a : Fin (m + 1), Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|)
      ≤ ∑ a ∈ S0 ∪ (Spos ∪ Sneg), Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => Real.exp_nonneg _)
    _ ≤ (∑ a ∈ S0, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|)) +
        (∑ a ∈ Spos ∪ Sneg, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|)) :=
        sum_union_le_sum (fun _ => Real.exp_nonneg _)
    _ ≤ (∑ a ∈ S0, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|)) +
        ((∑ a ∈ Spos, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|)) +
         (∑ a ∈ Sneg, Real.exp (-t * pow43 |(a : ℝ) - (y : ℝ)|))) :=
        add_le_add le_rfl (sum_union_le_sum (fun _ => Real.exp_nonneg _))
    _ ≤ 1 + (2 * (L : ℝ) + 2 * (L : ℝ)) := by
        linarith [hS0, hSpos, hSneg, htail m]
    _ = 1 + 4 * (L : ℝ) := by ring

lemma littlewood_lower_bound {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    {S : Finset (Mat n)} (hS : IsCutNet ε S) :
    ((n : ℝ) * Real.sqrt n / (155 * ε)) ^ (n ^ 2) ≤ (S.card : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnsqrt : (0 : ℝ) < (n : ℝ) * Real.sqrt n := by positivity
  let m : ℕ := ⌈10 * (n : ℝ) * Real.sqrt n / ε⌉₊
  have hm_ge : 10 * (n : ℝ) * Real.sqrt n / ε ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  let G := Fin n × Fin n → Fin (m + 1)
  let Φ : G → Mat n := fun x i j => ((x (i, j) : ℕ) : ℝ) / (m : ℝ)
  have hΦ_cube : ∀ x : G, inCube (Φ x) := fun x i j => by
    dsimp [Φ]
    have hle : ((x (i, j) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (x (i, j)).isLt
    exact ⟨by positivity, (div_le_one hm_pos_real).mpr hle⟩
  let T : Mat n → Finset G := fun B =>
    Finset.univ.filter (fun x : G => cutNorm (fun i j => Φ x i j - B i j) ≤ ε)
  have hball : ∀ B : Mat n, ((T B).card : ℝ) ≤
      (155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) ^ (n ^ 2) := fun B => by
    by_cases hne : (T B).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0' : cutNorm (fun i j => Φ x0 i j - B i j) ≤ ε := (Finset.mem_filter.mp hx0).2
      let R : ℝ := 8 * Real.sqrt 3 * (m : ℝ) * ε
      have hR_pos : 0 < R := by positivity
      have hpowR_pos : 0 < pow43 R := by
        dsimp [pow43]; positivity
      let t : ℝ := (n : ℝ) ^ 2 / pow43 R
      have ht_pos : 0 < t := by positivity
      let L : ℕ := ⌈R / ((n : ℝ) * Real.sqrt n)⌉₊
      have hL_ge : R / ((n : ℝ) * Real.sqrt n) ≤ (L : ℝ) := Nat.le_ceil _
      have hL_pos_real : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
      have hL_pos : 1 ≤ L := by exact_mod_cast hL_pos_real
      have htL : 1 ≤ t * pow43 (L : ℝ) := by
        have h1 : pow43 R / (n : ℝ) ^ 2 ≤ pow43 (L : ℝ) := by
          have h4 : (R / ((n : ℝ) * Real.sqrt n)) ^ 4 ≤ (L : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hL_ge 4
          have hden : ((n : ℝ) * Real.sqrt n) ^ 4 = (n : ℝ) ^ 6 := by
            rw [mul_pow, show (Real.sqrt n) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 by ring,
              Real.sq_sqrt hn_pos.le]
            ring
          rw [div_pow, hden] at h4
          have hcube : (pow43 R / (n : ℝ) ^ 2) ^ 3 ≤ (pow43 (L : ℝ)) ^ 3 := by
            rw [div_pow, pow43_cube hR_pos.le, pow43_cube hL_pos_real.le]
            simpa [show ((n : ℝ) ^ 2) ^ 3 = (n : ℝ) ^ 6 by ring] using h4
          by_contra hlt
          push Not at hlt
          have hlt3 : (pow43 (L : ℝ)) ^ 3 < (pow43 R / (n : ℝ) ^ 2) ^ 3 :=
            pow_lt_pow_left₀ hlt (pow43_nonneg _) (by norm_num)
          linarith
        dsimp [t]
        have hmul := mul_le_mul_of_nonneg_left h1 ht_pos.le
        have heq : (n : ℝ) ^ 2 / pow43 R * (pow43 R / (n : ℝ) ^ 2) = 1 := by
          field_simp
        linarith
      have hmem_le : ∀ x ∈ T B,
          ∑ ij : Fin n × Fin n, pow43 |((x ij : ℕ) : ℝ) - ((x0 ij : ℕ) : ℝ)| ≤ pow43 R := fun x hx => by
        have hx' : cutNorm (fun i j => Φ x i j - B i j) ≤ ε := (Finset.mem_filter.mp hx).2
        have hdiff : cutNorm (fun i j => Φ x i j - Φ x0 i j) ≤ 2 * ε := by
          calc cutNorm (fun i j => Φ x i j - Φ x0 i j)
              ≤ cutNorm (fun i j => Φ x i j - B i j) + cutNorm (fun i j => B i j - Φ x0 i j) :=
                cutNorm_sub_le_add _ B _
            _ = cutNorm (fun i j => Φ x i j - B i j) + cutNorm (fun i j => Φ x0 i j - B i j) := by
                rw [cutNorm_sub_comm B]
            _ ≤ ε + ε := add_le_add hx' hx0'
            _ = 2 * ε := by ring
        have hlit := littlewood_four_thirds (fun i j => Φ x i j - Φ x0 i j)
        have hlit2 : ∑ i : Fin n, ∑ j : Fin n, pow43 |Φ x i j - Φ x0 i j| ≤
            pow43 (8 * Real.sqrt 3 * ε) := by
          refine hlit.trans (pow43_mono (mul_nonneg (by positivity) (cutNorm_nonneg _)) ?_)
          have h1 := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 4 * Real.sqrt 3)
          linarith
        rw [Fintype.sum_prod_type]
        have hscale : ∑ i : Fin n, ∑ j : Fin n,
            pow43 |((x (i, j) : ℕ) : ℝ) - ((x0 (i, j) : ℕ) : ℝ)| =
            pow43 (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, pow43 |Φ x i j - Φ x0 i j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow43_mul hm_pos_real.le (abs_nonneg _)]
          congr 1
          dsimp [Φ]
          rw [← sub_div, abs_div, abs_of_pos hm_pos_real, mul_div_cancel₀ _ hm_pos_real.ne']
        rw [hscale]
        calc pow43 (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, pow43 |Φ x i j - Φ x0 i j|
            ≤ pow43 (m : ℝ) * pow43 (8 * Real.sqrt 3 * ε) :=
              mul_le_mul_of_nonneg_left hlit2 (pow43_nonneg _)
          _ = pow43 ((m : ℝ) * (8 * Real.sqrt 3 * ε)) := (pow43_mul hm_pos_real.le (by positivity)).symm
          _ = pow43 R := by congr 1; dsimp [R]; ring
      have hmarkov : ((T B).card : ℝ) * Real.exp (-((n : ℝ) ^ 2)) ≤
          (1 + 4 * (L : ℝ)) ^ (n ^ 2) := by
        have htR : t * pow43 R = (n : ℝ) ^ 2 := by
          dsimp [t]; field_simp
        calc ((T B).card : ℝ) * Real.exp (-((n : ℝ) ^ 2))
            = ∑ _x ∈ T B, Real.exp (-((n : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ T B, Real.exp (-t * ∑ ij : Fin n × Fin n,
                pow43 |((x ij : ℕ) : ℝ) - ((x0 ij : ℕ) : ℝ)|) := by
              refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
              have h1 := mul_le_mul_of_nonneg_left (hmem_le x hx) ht_pos.le
              linarith
          _ ≤ ∑ x : G, Real.exp (-t * ∑ ij : Fin n × Fin n,
                pow43 |((x ij : ℕ) : ℝ) - ((x0 ij : ℕ) : ℝ)|) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Real.exp_nonneg _
          _ = ∑ x : G, ∏ ij : Fin n × Fin n,
                Real.exp (-t * pow43 |((x ij : ℕ) : ℝ) - ((x0 ij : ℕ) : ℝ)|) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Real.exp_sum]
          _ = ∏ ij : Fin n × Fin n, ∑ a : Fin (m + 1),
                Real.exp (-t * pow43 |((a : ℕ) : ℝ) - ((x0 ij : ℕ) : ℝ)|) :=
              (Fintype.prod_sum (fun (ij : Fin n × Fin n) (a : Fin (m + 1)) =>
                Real.exp (-t * pow43 |((a : ℕ) : ℝ) - ((x0 ij : ℕ) : ℝ)|))).symm
          _ ≤ ∏ _ij : Fin n × Fin n, (1 + 4 * (L : ℝ)) :=
              Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
                (fun ij _ => sum_exp_pow43_le ht_pos.le hL_pos htL (x0 ij))
          _ = (1 + 4 * (L : ℝ)) ^ (n ^ 2) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
      have hcard_exp : ((T B).card : ℝ) ≤ (Real.exp 1 * (1 + 4 * (L : ℝ))) ^ (n ^ 2) := by
        have hexp_mul : Real.exp (-((n : ℝ) ^ 2)) * (Real.exp 1) ^ (n ^ 2) = 1 := by
          rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
          push_cast; simp
        have hmul := mul_le_mul_of_nonneg_right hmarkov (pow_nonneg (Real.exp_nonneg 1) (n ^ 2))
        rw [mul_assoc, hexp_mul, mul_one, ← mul_pow, mul_comm (1 + 4 * (L : ℝ))] at hmul
        exact hmul
      have hconst : Real.exp 1 * (1 + 4 * (L : ℝ)) ≤
          155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n) := by
        have hL_lt : (L : ℝ) < R / ((n : ℝ) * Real.sqrt n) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h5 : (5 : ℝ) ≤ (1 / 2) * ((m : ℝ) * ε / ((n : ℝ) * Real.sqrt n)) := by
          rw [div_le_iff₀ hε] at hm_ge
          have hrew : (1 / 2 : ℝ) * ((m : ℝ) * ε / ((n : ℝ) * Real.sqrt n)) =
              ((m : ℝ) * ε) / (2 * ((n : ℝ) * Real.sqrt n)) := by ring
          rw [hrew, le_div_iff₀ (by positivity)]
          linarith
        have hsqrt3 : Real.sqrt 3 ≤ 1.74 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have hexp1 : Real.exp 1 ≤ 2.72 := by
          have := Real.exp_one_lt_d9
          linarith
        have h4R : 4 * (R / ((n : ℝ) * Real.sqrt n)) ≤
            32 * 1.74 * ((m : ℝ) * ε / ((n : ℝ) * Real.sqrt n)) := by
          have heq : 4 * (R / ((n : ℝ) * Real.sqrt n)) =
              32 * Real.sqrt 3 * ((m : ℝ) * ε / ((n : ℝ) * Real.sqrt n)) := by
            dsimp [R]; ring
          rw [heq]
          gcongr
        have h14L : 1 + 4 * (L : ℝ) ≤ 56.18 * ((m : ℝ) * ε / ((n : ℝ) * Real.sqrt n)) := by
          linarith
        have hpos_ratio : 0 ≤ (m : ℝ) * ε / ((n : ℝ) * Real.sqrt n) := by positivity
        calc Real.exp 1 * (1 + 4 * (L : ℝ))
            ≤ 2.72 * (56.18 * ((m : ℝ) * ε / ((n : ℝ) * Real.sqrt n))) :=
              mul_le_mul hexp1 h14L (by positivity) (by norm_num)
          _ ≤ 155 * ((m : ℝ) * ε / ((n : ℝ) * Real.sqrt n)) := by nlinarith
          _ ≤ 155 * (((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) := by gcongr; linarith
          _ = 155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n) := by ring
      exact hcard_exp.trans (pow_le_pow_left₀ (by positivity) hconst (n ^ 2))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcover : (Finset.univ : Finset G) ⊆ S.biUnion T := by
    intro x _
    obtain ⟨B, hB, hclose⟩ := hS.2 (Φ x) (hΦ_cube x)
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclose⟩⟩
  have htot : ((m : ℝ) + 1) ^ (n ^ 2) ≤
      (S.card : ℝ) * (155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) ^ (n ^ 2) := by
    have hcardG : (Fintype.card G : ℝ) = ((m : ℝ) + 1) ^ (n ^ 2) := by
      simp only [G, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      rw [← sq]
      push_cast
      rfl
    rw [← hcardG, ← Finset.card_univ]
    have h1 : ((Finset.univ : Finset G).card : ℝ) ≤ ((S.biUnion T).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hcover
    have h2 : ((S.biUnion T).card : ℝ) ≤ ∑ B ∈ S, ((T B).card : ℝ) := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_biUnion_le (s := S) (t := T))
    calc ((Finset.univ : Finset G).card : ℝ)
        ≤ ∑ B ∈ S, ((T B).card : ℝ) := h1.trans h2
      _ ≤ ∑ _B ∈ S, (155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) ^ (n ^ 2) :=
          Finset.sum_le_sum fun B _ => hball B
      _ = (S.card : ℝ) * (155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) ^ (n ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hden_pos : (0 : ℝ) < (155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) ^ (n ^ 2) := by
    positivity
  have hdiv : ((m : ℝ) + 1) ^ (n ^ 2) /
      (155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) ^ (n ^ 2) ≤ (S.card : ℝ) :=
    (div_le_iff₀ hden_pos).mpr htot
  have hsimp : ((m : ℝ) + 1) ^ (n ^ 2) /
      (155 * ((m : ℝ) + 1) * ε / ((n : ℝ) * Real.sqrt n)) ^ (n ^ 2) =
      ((n : ℝ) * Real.sqrt n / (155 * ε)) ^ (n ^ 2) := by
    rw [← div_pow]
    congr 1
    field_simp
  rwa [hsimp] at hdiv

/-! Section 7: Rectangular Khintchine lower bound -/

lemma rect_khintchine_lower_bound {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hε_le : ε ≤ (n : ℝ) ^ 2 / 111) {S : Finset (Mat n)} (hS : IsCutNet ε S) :
    let k := min n ⌊(n : ℝ) ^ 4 / (12288 * ε ^ 2)⌋₊
    1 ≤ k ∧ k ≤ n ∧ Real.exp ((n * k : ℝ) / 8) ≤ (S.card : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let k : ℕ := min n ⌊(n : ℝ) ^ 4 / (12288 * ε ^ 2)⌋₊
  have hratio_ge : (1 : ℝ) ≤ (n : ℝ) ^ 4 / (12288 * ε ^ 2) := by
    rw [one_le_div (by positivity)]
    have hsq : ε ^ 2 ≤ ((n : ℝ) ^ 2 / 111) ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
    nlinarith
  have hfl_ge : 1 ≤ ⌊(n : ℝ) ^ 4 / (12288 * ε ^ 2)⌋₊ := Nat.le_floor (by simpa using hratio_ge)
  have hk_ge : 1 ≤ k := le_min hn hfl_ge
  have hk_le_n : k ≤ n := min_le_left _ _
  have hk_le_ratio : (k : ℝ) ≤ (n : ℝ) ^ 4 / (12288 * ε ^ 2) := by
    have h1 : (k : ℝ) ≤ (⌊(n : ℝ) ^ 4 / (12288 * ε ^ 2)⌋₊ : ℝ) :=
      Nat.cast_le.mpr (min_le_right n _)
    exact h1.trans (Nat.floor_le (by positivity))
  refine ⟨hk_ge, hk_le_n, ?_⟩
  let s : ℕ := n / k
  have hs_ge : 1 ≤ s := Nat.div_pos hk_le_n (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge
  have hks_le : k * s ≤ n := Nat.mul_div_le n k
  have hn_lt_2ks : (n : ℝ) < 2 * (k : ℝ) * (s : ℝ) := by
    have h1 : n < (s + 1) * k := by
      have := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
      dsimp [s]; linarith
    have h2 : (s + 1) * k ≤ 2 * k * s := by nlinarith
    exact_mod_cast lt_of_lt_of_le h1 h2
  have : Nonempty (Fin n × Fin k) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let blk : Fin k → Finset (Fin n) := fun b =>
    Finset.univ.filter (fun j : Fin n => (j : ℕ) < k * s ∧ (j : ℕ) / s = (b : ℕ))
  have hblk_card : ∀ b : Fin k, (blk b).card = s := fun b => by
    let f : Fin s → Fin n := fun t => ⟨(b : ℕ) * s + (t : ℕ), by
      have hb : (b : ℕ) + 1 ≤ k := b.isLt
      have ht : (t : ℕ) < s := t.isLt
      have : (b : ℕ) * s + (t : ℕ) < k * s := by nlinarith
      omega⟩
    have hinj : Function.Injective f := fun t1 t2 h => by
      have := congrArg Fin.val h
      dsimp [f] at this
      exact Fin.ext (by omega)
    have himg : Finset.univ.image f = blk b := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, blk, Finset.mem_filter]
      constructor
      · rintro ⟨t, rfl⟩
        dsimp [f]
        have hb : (b : ℕ) + 1 ≤ k := b.isLt
        have ht : (t : ℕ) < s := t.isLt
        refine ⟨by nlinarith, ?_⟩
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
      · rintro ⟨hj_lt, hj_div⟩
        refine ⟨⟨(j : ℕ) % s, Nat.mod_lt _ (by omega)⟩, ?_⟩
        apply Fin.ext
        dsimp [f]
        rw [← hj_div, mul_comm]
        exact Nat.div_add_mod (j : ℕ) s
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hblk_disj : ∀ b1 b2 : Fin k, b1 ≠ b2 → Disjoint (blk b1) (blk b2) := fun b1 b2 hne => by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2
    have e2 := (Finset.mem_filter.mp h2).2.2
    exact hne (Fin.ext (e1.symm.trans e2))
  let emb : (Fin n × Fin k → Bool) → Mat n := fun X i j =>
    if h : (j : ℕ) < k * s then
      if X (i, ⟨(j : ℕ) / s, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩)
      then 1 else 0
    else 0
  have hemb_cube : ∀ X, inCube (emb X) := fun X i j => by
    dsimp [emb]; split_ifs <;> norm_num
  let avg : Mat n → (Fin n → Fin k → ℝ) := fun B i b => (∑ j ∈ blk b, B i j) / (s : ℝ)
  have hcut_proj : ∀ (X : Fin n × Fin k → Bool) (B : Mat n),
      cutNorm (fun i j => emb X i j - B i j) ≤ ε →
      rectCutNorm (fun i b => (if X (i, b) then (1 : ℝ) else 0) - avg B i b) ≤ ε / (s : ℝ) := by
    intro X B hclose
    rw [rectCutNorm_le_iff]
    intro I J0
    let J : Finset (Fin n) := J0.biUnion blk
    have hsum_eq : ∑ i ∈ I, ∑ j ∈ J, (emb X i j - B i j) =
        (s : ℝ) * ∑ i ∈ I, ∑ b ∈ J0, ((if X (i, b) then (1 : ℝ) else 0) - avg B i b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_biUnion (fun b1 _ b2 _ hne => hblk_disj b1 b2 hne)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hemb_blk : ∀ j ∈ blk b, emb X i j = if X (i, b) then (1 : ℝ) else 0 := fun j hj => by
        obtain ⟨hj_lt, hj_div⟩ := (Finset.mem_filter.mp hj).2
        dsimp [emb]
        rw [dif_pos hj_lt]
        have hfin : (⟨(j : ℕ) / s, (Nat.div_lt_iff_lt_mul (by omega)).mpr hj_lt⟩ : Fin k) = b :=
          Fin.ext hj_div
        rw [hfin]
      calc ∑ j ∈ blk b, (emb X i j - B i j)
          = (∑ j ∈ blk b, emb X i j) - ∑ j ∈ blk b, B i j := Finset.sum_sub_distrib _ _
        _ = (∑ _j ∈ blk b, (if X (i, b) then (1 : ℝ) else 0)) - ∑ j ∈ blk b, B i j := by
            congr 1; exact Finset.sum_congr rfl hemb_blk
        _ = (s : ℝ) * (if X (i, b) then (1 : ℝ) else 0) - ∑ j ∈ blk b, B i j := by
            rw [Finset.sum_const, hblk_card b, nsmul_eq_mul]
        _ = (s : ℝ) * ((if X (i, b) then (1 : ℝ) else 0) - avg B i b) := by
            dsimp [avg]; field_simp
    have h1 := (abs_rect_sum_le_cutNorm (fun i j => emb X i j - B i j) I J).trans hclose
    rw [hsum_eq, abs_mul, abs_of_pos hs_pos] at h1
    exact (le_div_iff₀' hs_pos).mpr h1
  let pHalf : Fin n × Fin k → ℝ := fun _ => 1 / 2
  have hpHalf : ∀ ij, 0 ≤ pHalf ij ∧ pHalf ij ≤ 1 := fun _ => by norm_num [pHalf]
  let T : Mat n → Finset (Fin n × Fin k → Bool) := fun B =>
    Finset.univ.filter (fun X => cutNorm (fun i j => emb X i j - B i j) ≤ ε)
  have hT_weight : ∀ B : Mat n, ∑ X ∈ T B, bernWeight pHalf X ≤
      Real.exp (-((n * k : ℝ) / 8)) := fun B => by
    by_cases hne : (T B).Nonempty
    · obtain ⟨X0, hX0⟩ := hne
      have hX0' : rectCutNorm (fun i b => (if X0 (i, b) then (1 : ℝ) else 0) - avg B i b) ≤
          ε / (s : ℝ) := hcut_proj X0 B (Finset.mem_filter.mp hX0).2
      let w : Fin n × Fin k → ℝ := fun ij => if X0 ij then -1 else 1
      have hw : ∀ ij, |w ij| ≤ 1 := fun ij => by dsimp [w]; cases X0 ij <;> norm_num
      have hmem : ∀ X ∈ T B,
          ∑ ij : Fin n × Fin k, w ij * ((if X ij then (1 : ℝ) else 0) - pHalf ij) ≤
            -((n * k : ℝ) / 4) := by
        intro X hX
        have hX' : rectCutNorm (fun i b => (if X (i, b) then (1 : ℝ) else 0) - avg B i b) ≤
            ε / (s : ℝ) := hcut_proj X B (Finset.mem_filter.mp hX).2
        let Z : Fin n → Fin k → ℝ := fun i b =>
          (if X (i, b) then (1 : ℝ) else 0) - (if X0 (i, b) then (1 : ℝ) else 0)
        have hZ_cut : rectCutNorm Z ≤ 2 * ε / (s : ℝ) := by
          rw [rectCutNorm_le_iff]
          intro I J
          have hsp : ∑ i ∈ I, ∑ b ∈ J, Z i b =
              (∑ i ∈ I, ∑ b ∈ J, ((if X (i, b) then (1 : ℝ) else 0) - avg B i b)) -
              (∑ i ∈ I, ∑ b ∈ J, ((if X0 (i, b) then (1 : ℝ) else 0) - avg B i b)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => by dsimp [Z]; ring
          rw [hsp]
          have a1 := (abs_rect_sum_le_rectCutNorm _ I J).trans hX'
          have a2 := (abs_rect_sum_le_rectCutNorm _ I J).trans hX0'
          have htri := abs_sub_le
            (∑ i ∈ I, ∑ b ∈ J, ((if X (i, b) then (1 : ℝ) else 0) - avg B i b)) 0
            (∑ i ∈ I, ∑ b ∈ J, ((if X0 (i, b) then (1 : ℝ) else 0) - avg B i b))
          simp only [sub_zero, zero_sub, abs_neg] at htri
          linarith [show ε / (s : ℝ) + ε / (s : ℝ) = 2 * ε / (s : ℝ) by ring]
        have hkhin := (sum_row_l2_le_rectCutNorm Z).trans
          (mul_le_mul_of_nonneg_left hZ_cut (by positivity))
        have hham_row : ∀ i : Fin n,
            ∑ b : Fin k, (Z i b) ^ 2 ≤ Real.sqrt k * Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) := fun i => by
          have hsum_le : ∑ b : Fin k, (Z i b) ^ 2 ≤ (k : ℝ) := by
            calc ∑ b : Fin k, (Z i b) ^ 2
                ≤ ∑ _b : Fin k, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun b _ => ?_
                  dsimp [Z]; cases X (i, b) <;> cases X0 (i, b) <;> norm_num
              _ = (k : ℝ) := by simp
          have hsum_nn : 0 ≤ ∑ b : Fin k, (Z i b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          calc ∑ b : Fin k, (Z i b) ^ 2
              = Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) * Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) :=
                (Real.mul_self_sqrt hsum_nn).symm
            _ ≤ Real.sqrt k * Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum_le) (Real.sqrt_nonneg _)
        have hham_tot : ∑ i : Fin n, ∑ b : Fin k, (Z i b) ^ 2 ≤ (n : ℝ) * (k : ℝ) / 4 := by
          have h1 : ∑ i : Fin n, ∑ b : Fin k, (Z i b) ^ 2 ≤
              Real.sqrt k * (4 * Real.sqrt 3 * (2 * ε / (s : ℝ))) := by
            calc ∑ i : Fin n, ∑ b : Fin k, (Z i b) ^ 2
                ≤ ∑ i : Fin n, Real.sqrt k * Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) :=
                  Finset.sum_le_sum fun i _ => hham_row i
              _ = Real.sqrt k * ∑ i : Fin n, Real.sqrt (∑ b : Fin k, (Z i b) ^ 2) :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ Real.sqrt k * (4 * Real.sqrt 3 * (2 * ε / (s : ℝ))) :=
                  mul_le_mul_of_nonneg_left hkhin (Real.sqrt_nonneg _)
          have hinv_s : 1 / (s : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hs_pos hn_pos]
            linarith
          have h2 : Real.sqrt k * (4 * Real.sqrt 3 * (2 * ε / (s : ℝ))) ≤
              16 * Real.sqrt 3 * ε * (k : ℝ) * Real.sqrt k / (n : ℝ) := by
            have heq : Real.sqrt k * (4 * Real.sqrt 3 * (2 * ε / (s : ℝ))) =
                8 * Real.sqrt 3 * ε * Real.sqrt k * (1 / (s : ℝ)) := by ring
            rw [heq]
            have hmul := mul_le_mul_of_nonneg_left hinv_s (by positivity : 0 ≤ 8 * Real.sqrt 3 * ε * Real.sqrt k)
            linarith [show 8 * Real.sqrt 3 * ε * Real.sqrt k * (2 * (k : ℝ) / (n : ℝ)) =
              16 * Real.sqrt 3 * ε * (k : ℝ) * Real.sqrt k / (n : ℝ) by ring]
          have h3 : 16 * Real.sqrt 3 * ε * (k : ℝ) * Real.sqrt k / (n : ℝ) ≤ (n : ℝ) * (k : ℝ) / 4 := by
            rw [div_le_iff₀ hn_pos]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge
            have hsq : (64 * Real.sqrt 3 * ε * Real.sqrt k) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := by
              have hl : (64 * Real.sqrt 3 * ε * Real.sqrt k) ^ 2 = 12288 * ε ^ 2 * (k : ℝ) := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hk_pos.le]
                ring
              rw [hl]
              have hkr := (le_div_iff₀ (by positivity : (0 : ℝ) < 12288 * ε ^ 2)).mp hk_le_ratio
              nlinarith
            have hle : 64 * Real.sqrt 3 * ε * Real.sqrt k ≤ (n : ℝ) ^ 2 := by
              have hs := Real.sqrt_le_sqrt hsq
              rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hs
            nlinarith
          exact h1.trans (h2.trans h3)
        have hident : ∑ ij : Fin n × Fin k, w ij * ((if X ij then (1 : ℝ) else 0) - pHalf ij) =
            (∑ i : Fin n, ∑ b : Fin k, (Z i b) ^ 2) - (n : ℝ) * (k : ℝ) / 2 := by
          rw [Fintype.sum_prod_type]
          have hpt : ∀ i b, w (i, b) * ((if X (i, b) then (1 : ℝ) else 0) - pHalf (i, b)) =
              (Z i b) ^ 2 - 1 / 2 := fun i b => by
            dsimp [w, pHalf, Z]
            cases X (i, b) <;> cases X0 (i, b) <;> norm_num
          simp_rw [hpt, Finset.sum_sub_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hident]
        linarith
      have hhoef := hoeffding_lower_tail hpHalf hw (t := (n * k : ℝ) / 4) (by positivity) hmem
      have hcard : (Fintype.card (Fin n × Fin k) : ℝ) = (n : ℝ) * (k : ℝ) := by
        simp [Fintype.card_prod]
      have hexp_eq : -2 * ((n * k : ℝ) / 4) ^ 2 / (Fintype.card (Fin n × Fin k) : ℝ) =
          -((n * k : ℝ) / 8) := by
        rw [hcard]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge
        field_simp
        ring
      rwa [hexp_eq] at hhoef
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Real.exp_nonneg _
  have hcover : (Finset.univ : Finset (Fin n × Fin k → Bool)) ⊆ S.biUnion T := by
    intro X _
    obtain ⟨B, hB, hclose⟩ := hS.2 (emb X) (hemb_cube X)
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclose⟩⟩
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) * Real.exp (-((n * k : ℝ) / 8)) := by
    calc (1 : ℝ) = ∑ X : Fin n × Fin k → Bool, bernWeight pHalf X := (sum_bernWeight pHalf).symm
      _ ≤ ∑ X ∈ S.biUnion T, bernWeight pHalf X :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => bernWeight_nonneg hpHalf _)
      _ ≤ ∑ B ∈ S, ∑ X ∈ T B, bernWeight pHalf X :=
          sum_biUnion_le_sum (fun _ => bernWeight_nonneg hpHalf _)
      _ ≤ ∑ _B ∈ S, Real.exp (-((n * k : ℝ) / 8)) :=
          Finset.sum_le_sum fun B _ => hT_weight B
      _ = (S.card : ℝ) * Real.exp (-((n * k : ℝ) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((n * k : ℝ) / 8))
  rw [one_mul, mul_assoc (S.card : ℝ), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-! Section 8: Row-constant lower bound for `0 < ε < n^2 / 4` -/

def rowMat {n : ℕ} (u : Fin n → Bool) : Mat n :=
  fun i _ => if u i then 1 else 0

lemma rowMat_inCube {n : ℕ} (u : Fin n → Bool) : inCube (rowMat u) := fun i _ => by
  dsimp [rowMat]; cases u i <;> norm_num

lemma row_avg_cut_ineqs {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) {B : Mat n} (hB : ∀ i j, 0 ≤ B i j)
    (u : Fin n → Bool) (hclose : cutNorm (fun i j => rowMat u i j - B i j) ≤ ε) :
    let r : Fin n → ℝ := fun i => (∑ j : Fin n, B i j) / (n : ℝ)
    let r' : Fin n → ℝ := fun i => min (r i) 1
    (∀ i, 0 ≤ r' i ∧ r' i ≤ 1) ∧
    (∑ i : Fin n, (if u i then (1 : ℝ) else 0) * (1 - r' i) ≤ ε / (n : ℝ)) ∧
    (∑ i : Fin n, (if u i then (0 : ℝ) else 1) * r' i ≤ ε / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let r : Fin n → ℝ := fun i => (∑ j : Fin n, B i j) / (n : ℝ)
  let r' : Fin n → ℝ := fun i => min (r i) 1
  have hr_nn : ∀ i, 0 ≤ r i := fun i =>
    div_nonneg (Finset.sum_nonneg fun j _ => hB i j) hn_pos.le
  have hr'_mem : ∀ i, 0 ≤ r' i ∧ r' i ≤ 1 := fun i =>
    ⟨le_min (hr_nn i) zero_le_one, min_le_right _ _⟩
  refine ⟨hr'_mem, ?_, ?_⟩
  · let I1 : Finset (Fin n) := Finset.univ.filter (fun i => u i = true ∧ r i ≤ 1)
    have hsum1 : ∑ i ∈ I1, ∑ j : Fin n, (rowMat u i j - B i j) =
        (n : ℝ) * ∑ i : Fin n, (if u i then (1 : ℝ) else 0) * (1 - r' i) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ I1)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hu, hr1⟩ := (Finset.mem_filter.mp hi).2
        have hr'_eq : r' i = r i := min_eq_left hr1
        rw [Finset.sum_sub_distrib]
        simp only [rowMat, hu, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, one_mul, hr'_eq]
        dsimp [r]
        field_simp
      · intro i _ hi
        simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
        rcases hi with hu | hr1
        · have huf : u i = false := Bool.eq_false_iff.mpr hu
          simp [huf]
        · have hr'_eq : r' i = 1 := min_eq_right hr1.le
          simp [hr'_eq]
    have h1 := (abs_rect_sum_le_cutNorm (fun i j => rowMat u i j - B i j) I1 Finset.univ).trans hclose
    have h2 : ∑ i ∈ I1, ∑ j : Fin n, (rowMat u i j - B i j) ≤ ε := (le_abs_self _).trans h1
    rw [hsum1] at h2
    exact (le_div_iff₀' hn_pos).mpr h2
  · let I2 : Finset (Fin n) := Finset.univ.filter (fun i => u i = false)
    have hsum2 : (n : ℝ) * ∑ i : Fin n, (if u i then (0 : ℝ) else 1) * r' i ≤
        -(∑ i ∈ I2, ∑ j : Fin n, (rowMat u i j - B i j)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ I2)]
      · refine Finset.sum_le_sum fun i hi => ?_
        have huf : u i = false := (Finset.mem_filter.mp hi).2
        simp only [rowMat, huf, Bool.false_eq_true, ↓reduceIte, zero_sub, Finset.sum_neg_distrib,
          neg_neg, one_mul]
        have hrle : r' i ≤ r i := min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_left hrle hn_pos.le
        dsimp [r] at hmul
        rwa [mul_div_cancel₀ _ hn_pos.ne'] at hmul
      · intro i _ hi
        simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hut : u i = true := Bool.eq_true_of_not_eq_false hi
        simp [hut]
    have h1 := (abs_rect_sum_le_cutNorm (fun i j => rowMat u i j - B i j) I2 Finset.univ).trans hclose
    have h2 : -(∑ i ∈ I2, ∑ j : Fin n, (rowMat u i j - B i j)) ≤ ε := (neg_le_abs _).trans h1
    exact (le_div_iff₀' hn_pos).mpr (hsum2.trans h2)

lemma row_const_lower_bound {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hlt : ε < (n : ℝ) ^ 2 / 4)
    {S : Finset (Mat n)} (hS : IsCutNet ε S) :
    Real.exp (8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ)) ≤ (S.card : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let pHalf : Fin n → ℝ := fun _ => 1 / 2
  have hpHalf : ∀ i, 0 ≤ pHalf i ∧ pHalf i ≤ 1 := fun _ => by norm_num [pHalf]
  let T : Mat n → Finset (Fin n → Bool) := fun B =>
    Finset.univ.filter (fun u => cutNorm (fun i j => rowMat u i j - B i j) ≤ ε)
  let t : ℝ := 2 * (1 / 4 - ε / (n : ℝ) ^ 2) * (n : ℝ)
  have ht : 0 ≤ t := by
    have : ε / (n : ℝ) ^ 2 < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    dsimp [t]; nlinarith
  have hT_weight : ∀ B ∈ S, ∑ u ∈ T B, bernWeight pHalf u ≤
      Real.exp (-(8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ))) := fun B hB => by
    let r : Fin n → ℝ := fun i => (∑ j : Fin n, B i j) / (n : ℝ)
    let r' : Fin n → ℝ := fun i => min (r i) 1
    have hr'_nn : ∀ i, 0 ≤ r' i ∧ r' i ≤ 1 := fun i =>
      ⟨le_min (div_nonneg (Finset.sum_nonneg fun j _ => hS.1 B hB i j) hn_pos.le) zero_le_one,
       min_le_right _ _⟩
    let w : Fin n → ℝ := fun i => 1 - 2 * r' i
    have hw : ∀ i, |w i| ≤ 1 := fun i => by
      dsimp [w]; rw [abs_le]; constructor <;> linarith [(hr'_nn i).1, (hr'_nn i).2]
    have hmem : ∀ u ∈ T B,
        ∑ i : Fin n, w i * ((if u i then (1 : ℝ) else 0) - pHalf i) ≤ -t := by
      intro u hu
      have ⟨_, h1, h2⟩ := row_avg_cut_ineqs hn (hS.1 B hB) u (Finset.mem_filter.mp hu).2
      dsimp only at h1 h2
      have hident : ∑ i : Fin n, w i * ((if u i then (1 : ℝ) else 0) - pHalf i) =
          (∑ i : Fin n, (if u i then (1 : ℝ) else 0) * (1 - r' i)) +
          (∑ i : Fin n, (if u i then (0 : ℝ) else 1) * r' i) - (n : ℝ) / 2 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i : Fin n, w i * ((if u i then (1 : ℝ) else 0) - pHalf i) =
            ((if u i then (1 : ℝ) else 0) * (1 - r' i) +
             (if u i then (0 : ℝ) else 1) * r' i) - 1 / 2 := fun i => by
          dsimp [w, pHalf]; cases u i <;> simp <;> ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hident]
      have ht_eq : -t = 2 * ε / (n : ℝ) - (n : ℝ) / 2 := by
        dsimp [t]; field_simp; ring
      rw [ht_eq]
      dsimp [r', r]
      linarith [show ε / (n : ℝ) + ε / (n : ℝ) = 2 * ε / (n : ℝ) by ring]
    have hhoef := hoeffding_lower_tail hpHalf hw ht hmem
    have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
    have hexp_eq : -2 * t ^ 2 / (Fintype.card (Fin n) : ℝ) =
        -(8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ)) := by
      rw [hcard]; dsimp [t]; field_simp; ring
    rwa [hexp_eq] at hhoef
  have hcover : (Finset.univ : Finset (Fin n → Bool)) ⊆ S.biUnion T := by
    intro u _
    obtain ⟨B, hB, hclose⟩ := hS.2 (rowMat u) (rowMat_inCube u)
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclose⟩⟩
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) * Real.exp (-(8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ))) := by
    calc (1 : ℝ) = ∑ u : Fin n → Bool, bernWeight pHalf u := (sum_bernWeight pHalf).symm
      _ ≤ ∑ u ∈ S.biUnion T, bernWeight pHalf u :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => bernWeight_nonneg hpHalf _)
      _ ≤ ∑ B ∈ S, ∑ u ∈ T B, bernWeight pHalf u :=
          sum_biUnion_le_sum (fun _ => bernWeight_nonneg hpHalf _)
      _ ≤ ∑ _B ∈ S, Real.exp (-(8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ))) :=
          Finset.sum_le_sum fun B hB => hT_weight B hB
      _ = (S.card : ℝ) * Real.exp (-(8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right h1
    (Real.exp_nonneg (8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ)))
  rw [one_mul, mul_assoc (S.card : ℝ), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-! Section 9: Constant-matrix upper bounds for `ε ≥ n^2 / 4` and bounded regime lower bound -/

lemma cutNorm_sub_const_le {n : ℕ} (hn : 1 ≤ n) {A : Mat n} (hA : inCube A)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let p := (∑ i : Fin n, ∑ j : Fin n, A i j) / (n : ℝ) ^ 2
    cutNorm (fun i j => A i j - c) ≤ max ((1 - c) * p) (c * (1 - p)) * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let s : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j
  let p : ℝ := s / (n : ℝ) ^ 2
  have hs_eq : p * (n : ℝ) ^ 2 = s := div_mul_cancel₀ s (by positivity)
  have h1s_eq : (1 - p) * (n : ℝ) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (1 - A i j) := by
    rw [sub_mul, one_mul, hs_eq]
    have hconst : (n : ℝ) ^ 2 = ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
      simp [Finset.sum_const, sq]
    rw [hconst]
    simp_rw [Finset.sum_sub_distrib]
    dsimp [s]
  rw [cutNorm_le_iff]
  intro I J
  rw [abs_le]
  constructor
  · have hneg : ∑ i ∈ I, ∑ j ∈ J, (c - A i j) ≤ c * (1 - p) * (n : ℝ) ^ 2 := by
      calc ∑ i ∈ I, ∑ j ∈ J, (c - A i j)
          ≤ ∑ i ∈ I, ∑ j ∈ J, c * (1 - A i j) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have ⟨h0, _⟩ := hA i j
            nlinarith
        _ = c * ∑ i ∈ I, ∑ j ∈ J, (1 - A i j) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ c * ∑ i : Fin n, ∑ j : Fin n, (1 - A i j) := by
            refine mul_le_mul_of_nonneg_left ?_ hc0
            refine (Finset.sum_le_sum fun i _ =>
              Finset.sum_le_univ_sum_of_nonneg fun j => by linarith [(hA i j).2]).trans
              (Finset.sum_le_univ_sum_of_nonneg fun i =>
                Finset.sum_nonneg fun j _ => by linarith [(hA i j).2])
        _ = c * (1 - p) * (n : ℝ) ^ 2 := by rw [← h1s_eq]; ring
    have hrew : -(∑ i ∈ I, ∑ j ∈ J, (A i j - c)) = ∑ i ∈ I, ∑ j ∈ J, (c - A i j) := by
      simp
    have hmax : c * (1 - p) * (n : ℝ) ^ 2 ≤ max ((1 - c) * p) (c * (1 - p)) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hpos : ∑ i ∈ I, ∑ j ∈ J, (A i j - c) ≤ (1 - c) * p * (n : ℝ) ^ 2 := by
      calc ∑ i ∈ I, ∑ j ∈ J, (A i j - c)
          ≤ ∑ i ∈ I, ∑ j ∈ J, (1 - c) * A i j := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have ⟨_, h1⟩ := hA i j
            nlinarith
        _ = (1 - c) * ∑ i ∈ I, ∑ j ∈ J, A i j := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (1 - c) * s := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            refine (Finset.sum_le_sum fun i _ =>
              Finset.sum_le_univ_sum_of_nonneg fun j => (hA i j).1).trans
              (Finset.sum_le_univ_sum_of_nonneg fun i =>
                Finset.sum_nonneg fun j _ => (hA i j).1)
        _ = (1 - c) * p * (n : ℝ) ^ 2 := by rw [← hs_eq]; ring
    have hmax : (1 - c) * p * (n : ℝ) ^ 2 ≤ max ((1 - c) * p) (c * (1 - p)) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

lemma half_covers_near_half {n : ℕ} {A : Mat n} (hA : inCube A)
    (hnear : |(∑ i : Fin n, ∑ j : Fin n, A i j) - (n : ℝ) ^ 2 / 2| ≤ 1 / 4) :
    cutNorm (fun i j => A i j - (1 / 2 : ℝ)) ≤ (n : ℝ) ^ 2 / 4 := by
  let s : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j
  rw [abs_le] at hnear
  rw [cutNorm_le_iff]
  intro I J
  let k : ℕ := I.card * J.card
  by_cases hk : 2 * k ≤ n ^ 2
  · have hk_real : (I.card : ℝ) * (J.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have : (2 : ℝ) * ((I.card : ℝ) * (J.card : ℝ)) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast hk
      linarith
    calc |∑ i ∈ I, ∑ j ∈ J, (A i j - (1 / 2 : ℝ))|
        ≤ ∑ i ∈ I, |∑ j ∈ J, (A i j - (1 / 2 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_le]; constructor <;> linarith [(hA i j).1, (hA i j).2]
      _ = (I.card : ℝ) * (J.card : ℝ) / 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (n : ℝ) ^ 2 / 4 := by linarith
  · have hk_gt : n ^ 2 + 1 ≤ 2 * k := by omega
    have hk_real : (n : ℝ) ^ 2 / 4 + 1 / 4 ≤ (I.card : ℝ) * (J.card : ℝ) / 2 := by
      have : (n : ℝ) ^ 2 + 1 ≤ 2 * ((I.card : ℝ) * (J.card : ℝ)) := by
        exact_mod_cast hk_gt
      linarith
    have hsum_A : ∑ i ∈ I, ∑ j ∈ J, A i j ≤ s :=
      (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_univ_sum_of_nonneg fun j => (hA i j).1).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i =>
          Finset.sum_nonneg fun j _ => (hA i j).1)
    have hsum_1A : ∑ i ∈ I, ∑ j ∈ J, (1 - A i j) ≤ (n : ℝ) ^ 2 - s := by
      have htot : ∑ i : Fin n, ∑ j : Fin n, (1 - A i j) = (n : ℝ) ^ 2 - s := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← sq]
        rfl
      rw [← htot]
      exact (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_univ_sum_of_nonneg fun j => by linarith [(hA i j).2]).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i =>
          Finset.sum_nonneg fun j _ => by linarith [(hA i j).2])
    have hhalf : ∑ _i ∈ I, ∑ _j ∈ J, (1 / 2 : ℝ) = (I.card : ℝ) * (J.card : ℝ) / 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [abs_le]
    constructor
    · have hrew : -(∑ i ∈ I, ∑ j ∈ J, (A i j - (1 / 2 : ℝ))) =
          (∑ i ∈ I, ∑ j ∈ J, (1 - A i j)) - (∑ _i ∈ I, ∑ _j ∈ J, (1 / 2 : ℝ)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    · have hrew : ∑ i ∈ I, ∑ j ∈ J, (A i j - (1 / 2 : ℝ)) =
          (∑ i ∈ I, ∑ j ∈ J, A i j) - (∑ _i ∈ I, ∑ _j ∈ J, (1 / 2 : ℝ)) := by
        simp_rw [Finset.sum_sub_distrib]
      linarith

lemma critical_interval_cover {m : ℕ} (hm : 1 ≤ m) : ∀ (p : ℝ),
    0 ≤ p → p ≤ 1 / 2 - 1 / (4 * (m : ℝ) + 2) →
    ∃ k ∈ Finset.Icc 1 m,
      1 / 2 - 1 / (4 * (k : ℝ) - 2) ≤ p ∧ p ≤ 1 / 2 - 1 / (4 * (k : ℝ) + 2) := by
  induction m, hm using Nat.le_induction with
  | base =>
      intro p hp0 hp1
      refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_, hp1⟩
      norm_num; exact hp0
  | succ m hm ih =>
      intro p hp0 hp1
      by_cases hle : p ≤ 1 / 2 - 1 / (4 * (m : ℝ) + 2)
      · obtain ⟨k, hk, h1, h2⟩ := ih p hp0 hle
        refine ⟨k, ?_, h1, h2⟩
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · push Not at hle
        refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_, hp1⟩
        push_cast
        have heq : 4 * ((m : ℝ) + 1) - 2 = 4 * (m : ℝ) + 2 := by ring
        rw [heq]
        exact hle.le

lemma critical_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    coveringNumber n ((n : ℝ) ^ 2 / 4) ≤ 2 * n ^ 2 + 1 := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let constMat : ℝ → Mat n := fun c _ _ => c
  let S0 : Finset (Mat n) := {constMat (1 / 2)}
  let S1 : Finset (Mat n) := (Finset.Icc 1 (n ^ 2)).image (fun k : ℕ => constMat (1 / 2 - 1 / (4 * (k : ℝ))))
  let S2 : Finset (Mat n) := (Finset.Icc 1 (n ^ 2)).image (fun k : ℕ => constMat (1 / 2 + 1 / (4 * (k : ℝ))))
  let S : Finset (Mat n) := S0 ∪ (S1 ∪ S2)
  have hS_net : IsCutNet ((n : ℝ) ^ 2 / 4) S := by
    refine ⟨?_, ?_⟩
    · intro B hB i j
      simp only [S, S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Icc] at hB
      rcases hB with rfl | ⟨k, ⟨hk1, _⟩, rfl⟩ | ⟨k, ⟨hk1, _⟩, rfl⟩
      · dsimp [constMat]; norm_num
      · dsimp [constMat]
        have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · dsimp [constMat]
        have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        positivity
    · intro A hA
      let s : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j
      let p : ℝ := s / (n : ℝ) ^ 2
      have hp0 : 0 ≤ p := div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hA i j).1) (by positivity)
      have hp1 : p ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc s ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hA i j).2
          _ = (n : ℝ) ^ 2 := by simp [Finset.sum_const, sq]
      by_cases hnear : |s - (n : ℝ) ^ 2 / 2| ≤ 1 / 4
      · refine ⟨constMat (1 / 2), Finset.mem_union_left _ (Finset.mem_singleton_self _), ?_⟩
        exact half_covers_near_half hA hnear
      · push Not at hnear
        have hgap : 1 / (4 * (n : ℝ) ^ 2) < |p - 1 / 2| := by
          have heq : p - 1 / 2 = (s - (n : ℝ) ^ 2 / 2) / (n : ℝ) ^ 2 := by
            dsimp [p]; field_simp
          rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hn_pos]
        have hn2 : 1 ≤ n ^ 2 := by nlinarith
        rcases lt_or_ge p (1 / 2) with hplt | hpge
        · have hp_le : p ≤ 1 / 2 - 1 / (4 * ((n ^ 2 : ℕ) : ℝ) + 2) := by
            rw [abs_of_neg (by linarith)] at hgap
            have h1 : 1 / (4 * (n : ℝ) ^ 2 + 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            push_cast; linarith
          obtain ⟨k, hk, hlo, hhi⟩ := critical_interval_cover hn2 p hp0 hp_le
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          let c : ℝ := 1 / 2 - 1 / (4 * (k : ℝ))
          have hc0 : 0 ≤ c := by
            dsimp [c]; rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
          have hc1 : c ≤ 1 := by dsimp [c]; linarith [show (0 : ℝ) < 1 / (4 * (k : ℝ)) by positivity]
          refine ⟨constMat c, Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ?_⟩
          refine (cutNorm_sub_const_le hn hA hc0 hc1).trans ?_
          have hmax : max ((1 - c) * p) (c * (1 - p)) ≤ 1 / 4 := by
            refine max_le ?_ ?_
            · have hpos : 0 ≤ 1 - c := by linarith
              calc (1 - c) * p ≤ (1 - c) * (1 / 2 - 1 / (4 * (k : ℝ) + 2)) :=
                    mul_le_mul_of_nonneg_left hhi hpos
                _ = 1 / 4 := by dsimp [c]; field_simp; ring
            · calc c * (1 - p) ≤ c * (1 - (1 / 2 - 1 / (4 * (k : ℝ) - 2))) :=
                    mul_le_mul_of_nonneg_left (by linarith) hc0
                _ = 1 / 4 := by
                    dsimp [c]
                    have hne : 4 * (k : ℝ) - 2 ≠ 0 := by linarith
                    field_simp; ring
          have hmul := mul_le_mul_of_nonneg_right hmax (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
          linarith
        · have h1p_le : 1 - p ≤ 1 / 2 - 1 / (4 * ((n ^ 2 : ℕ) : ℝ) + 2) := by
            rw [abs_of_nonneg (by linarith)] at hgap
            have h1 : 1 / (4 * (n : ℝ) ^ 2 + 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            push_cast; linarith
          obtain ⟨k, hk, hlo, hhi⟩ := critical_interval_cover hn2 (1 - p) (by linarith) h1p_le
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          let c : ℝ := 1 / 2 + 1 / (4 * (k : ℝ))
          have hc0 : 0 ≤ c := by dsimp [c]; positivity
          have hc1 : c ≤ 1 := by
            dsimp [c]; have : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          refine ⟨constMat c, Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ?_⟩
          refine (cutNorm_sub_const_le hn hA hc0 hc1).trans ?_
          have hmax : max ((1 - c) * p) (c * (1 - p)) ≤ 1 / 4 := by
            refine max_le ?_ ?_
            · have hpos : 0 ≤ 1 - c := by linarith
              calc (1 - c) * p ≤ (1 - c) * (1 - (1 / 2 - 1 / (4 * (k : ℝ) - 2))) :=
                    mul_le_mul_of_nonneg_left (by linarith) hpos
                _ = 1 / 4 := by
                    dsimp [c]
                    have hne : 4 * (k : ℝ) - 2 ≠ 0 := by linarith
                    field_simp; ring
            · calc c * (1 - p) ≤ c * (1 / 2 - 1 / (4 * (k : ℝ) + 2)) :=
                    mul_le_mul_of_nonneg_left hhi hc0
                _ = 1 / 4 := by dsimp [c]; field_simp; ring
          have hmul := mul_le_mul_of_nonneg_right hmax (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
          linarith
  calc coveringNumber n ((n : ℝ) ^ 2 / 4) ≤ S.card := coveringNumber_le_of_net hS_net
    _ ≤ S0.card + (S1 ∪ S2).card := Finset.card_union_le _ _
    _ ≤ S0.card + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 1 + (n ^ 2 + n ^ 2) := by
        have c0 : S0.card = 1 := Finset.card_singleton _
        have c1 : S1.card ≤ n ^ 2 := Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
        have c2 : S2.card ≤ n ^ 2 := Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
        omega
    _ = 2 * n ^ 2 + 1 := by ring

lemma arctan_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    0 < Real.arctan (2 * Real.sqrt η) ∧
    Real.arctan (2 * Real.sqrt η) < Real.pi / 4 ∧
    Real.tan (Real.arctan (2 * Real.sqrt η)) = 2 * Real.sqrt η := by
  have h1 : 2 * Real.sqrt η < 1 := by
    have : Real.sqrt η < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hη1
    linarith
  have hpos : 0 < Real.arctan (2 * Real.sqrt η) := Real.arctan_pos.mpr (by positivity)
  have hlt : Real.arctan (2 * Real.sqrt η) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono h1
  exact ⟨hpos, hlt, Real.tan_arctan _⟩

lemma tan_param_bounds {η θ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hlo : -(Real.pi / 2) + Real.arctan (2 * Real.sqrt η) ≤ θ)
    (hhi : θ ≤ Real.pi / 2 - Real.arctan (2 * Real.sqrt η)) :
    0 ≤ 1 / 2 + Real.sqrt η * Real.tan θ ∧ 1 / 2 + Real.sqrt η * Real.tan θ ≤ 1 := by
  obtain ⟨hα0, hα4, htanα⟩ := arctan_bounds hη0 hη1
  let α := Real.arctan (2 * Real.sqrt η)
  have hθ_lo : -(Real.pi / 2) < θ := by linarith
  have hθ_hi : θ < Real.pi / 2 := by linarith
  have htan_hi : Real.tan (Real.pi / 2 - α) = 1 / (2 * Real.sqrt η) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      ← inv_div, ← Real.tan_eq_sin_div_cos, htanα, one_div]
  have htan_lo : Real.tan (-(Real.pi / 2) + α) = -(1 / (2 * Real.sqrt η)) := by
    rw [show -(Real.pi / 2) + α = -(Real.pi / 2 - α) by ring, Real.tan_neg, htan_hi]
  have hle1 : Real.tan θ ≤ 1 / (2 * Real.sqrt η) := by
    rw [← htan_hi]
    exact Real.strictMonoOn_tan.monotoneOn ⟨hθ_lo, hθ_hi⟩ ⟨by linarith, by linarith⟩ hhi
  have hge1 : -(1 / (2 * Real.sqrt η)) ≤ Real.tan θ := by
    rw [← htan_lo]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨hθ_lo, hθ_hi⟩ hlo
  have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  constructor
  · have := mul_le_mul_of_nonneg_left hge1 hsqrt_pos.le
    have hsimp : Real.sqrt η * -(1 / (2 * Real.sqrt η)) = -(1 / 2) := by field_simp
    linarith
  · have := mul_le_mul_of_nonneg_left hle1 hsqrt_pos.le
    have hsimp : Real.sqrt η * (1 / (2 * Real.sqrt η)) = 1 / 2 := by field_simp
    linarith

lemma arctan_of_unit {η p : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -(Real.pi / 2) + Real.arctan (2 * Real.sqrt η) ≤ Real.arctan ((p - 1 / 2) / Real.sqrt η) ∧
    Real.arctan ((p - 1 / 2) / Real.sqrt η) ≤ Real.pi / 2 - Real.arctan (2 * Real.sqrt η) ∧
    1 / 2 + Real.sqrt η * Real.tan (Real.arctan ((p - 1 / 2) / Real.sqrt η)) = p := by
  obtain ⟨hα0, hα4, htanα⟩ := arctan_bounds hη0 hη1
  let α := Real.arctan (2 * Real.sqrt η)
  let θ := Real.arctan ((p - 1 / 2) / Real.sqrt η)
  have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  have htan_hi : Real.tan (Real.pi / 2 - α) = 1 / (2 * Real.sqrt η) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      ← inv_div, ← Real.tan_eq_sin_div_cos, htanα, one_div]
  have htan_lo : Real.tan (-(Real.pi / 2) + α) = -(1 / (2 * Real.sqrt η)) := by
    rw [show -(Real.pi / 2) + α = -(Real.pi / 2 - α) by ring, Real.tan_neg, htan_hi]
  have hhi_eq : Real.arctan (1 / (2 * Real.sqrt η)) = Real.pi / 2 - α := by
    rw [← htan_hi, Real.arctan_tan (by linarith) (by linarith)]
  have hlo_eq : Real.arctan (-(1 / (2 * Real.sqrt η))) = -(Real.pi / 2) + α := by
    rw [← htan_lo, Real.arctan_tan (by linarith) (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hlo_eq]
    apply Real.arctan_strictMono.monotone
    rw [show -(1 / (2 * Real.sqrt η)) = (0 - 1 / 2) / Real.sqrt η by ring]
    exact div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
  · rw [← hhi_eq]
    apply Real.arctan_strictMono.monotone
    rw [show 1 / (2 * Real.sqrt η) = (1 - 1 / 2) / Real.sqrt η by ring]
    exact div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
  · rw [Real.tan_arctan, mul_div_cancel₀ _ hsqrt_pos.ne']
    ring

lemma tan_cover_iff {η θ φ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hθlo : -(Real.pi / 2) + Real.arctan (2 * Real.sqrt η) ≤ θ)
    (hθhi : θ ≤ Real.pi / 2 - Real.arctan (2 * Real.sqrt η))
    (hφlo : -(Real.pi / 2) + Real.arctan (2 * Real.sqrt η) ≤ φ)
    (hφhi : φ ≤ Real.pi / 2 - Real.arctan (2 * Real.sqrt η)) :
    ((1 - (1 / 2 + Real.sqrt η * Real.tan φ)) * (1 / 2 + Real.sqrt η * Real.tan θ) ≤ 1 / 4 + η ↔
      θ - φ ≤ Real.arctan (2 * Real.sqrt η)) ∧
    ((1 / 2 + Real.sqrt η * Real.tan φ) * (1 - (1 / 2 + Real.sqrt η * Real.tan θ)) ≤ 1 / 4 + η ↔
      φ - θ ≤ Real.arctan (2 * Real.sqrt η)) := by
  obtain ⟨hα0, hα4, htanα⟩ := arctan_bounds hη0 hη1
  let α := Real.arctan (2 * Real.sqrt η)
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη0.le
  have hsinα : Real.sin α = 2 * Real.sqrt η * Real.cos α := by
    have h1 := htanα
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hcosα.ne'] at h1
    exact h1
  have hkey : ∀ (a b : ℝ),
      -(Real.pi / 2) + α ≤ a → a ≤ Real.pi / 2 - α →
      -(Real.pi / 2) + α ≤ b → b ≤ Real.pi / 2 - α →
      ((1 - (1 / 2 + Real.sqrt η * Real.tan b)) * (1 / 2 + Real.sqrt η * Real.tan a) ≤ 1 / 4 + η ↔
        a - b ≤ α) := by
    intro a b halo hahi hblo hbhi
    have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hid : (1 - (1 / 2 + Real.sqrt η * Real.tan b)) * (1 / 2 + Real.sqrt η * Real.tan a) -
        (1 / 4 + η) =
        Real.sqrt η * Real.sin (a - b - α) / (2 * Real.cos a * Real.cos b * Real.cos α) := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
        Real.sin_sub (a - b) α, Real.sin_sub a b, Real.cos_sub a b, hsinα]
      field_simp [hca.ne', hcb.ne', hcosα.ne']
      ring_nf
      rw [hsq]
      ring
    have hden_pos : 0 < 2 * Real.cos a * Real.cos b * Real.cos α := by positivity
    rw [← sub_nonpos, hid, div_nonpos_iff]
    have hsin_iff : Real.sin (a - b - α) ≤ 0 ↔ a - b ≤ α := by
      constructor
      · intro hle
        by_contra hgt
        push Not at hgt
        have hpos : 0 < Real.sin (a - b - α) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
      · intro hle
        have hneg_ge : 0 ≤ -(a - b - α) := by linarith
        have hneg_lt : -(a - b - α) < Real.pi := by linarith
        have hsin_nn : 0 ≤ Real.sin (-(a - b - α)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hneg_ge hneg_lt.le
        rw [Real.sin_neg] at hsin_nn
        linarith
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact hsin_iff.mp (nonpos_of_mul_nonpos_right h1 hsqrt_pos)
    · intro hle
      right
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le (hsin_iff.mpr hle), hden_pos.le⟩
  refine ⟨hkey θ φ hθlo hθhi hφlo hφhi, ?_⟩
  have hsym := hkey (-θ) (-φ) (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [Real.tan_neg] at hsym
  convert hsym using 1
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

lemma bounded_regime_upper_bound {n : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) ^ 2 / 4 < ε) (hhi : ε < (n : ℝ) ^ 2 / 2) :
    let η := ε / (n : ℝ) ^ 2 - 1 / 4
    coveringNumber n ε ≤ ⌈Real.pi / (2 * Real.arctan (2 * Real.sqrt η)) - 1⌉₊ := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let η : ℝ := ε / (n : ℝ) ^ 2 - 1 / 4
  have hη0 : 0 < η := by
    dsimp [η]; rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have hη1 : η < 1 / 4 := by
    dsimp [η]; rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨hα0, hα4, _⟩ := arctan_bounds hη0 hη1
  let α : ℝ := Real.arctan (2 * Real.sqrt η)
  let K : ℕ := ⌈Real.pi / (2 * α) - 1⌉₊
  have hK_ge_real : Real.pi / (2 * α) - 1 ≤ (K : ℝ) := Nat.le_ceil _
  have hpi_gt : 1 < Real.pi / (2 * α) - 1 := by
    have : 2 < Real.pi / (2 * α) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_lt_of_le hpi_gt hK_ge_real
    exact_mod_cast this.le
  let φ : Fin K → ℝ := fun m =>
    min (Real.pi / 2 - α) (-(Real.pi / 2) + 2 * α + 2 * (m : ℝ) * α)
  have hφ_mem : ∀ m : Fin K, -(Real.pi / 2) + α ≤ φ m ∧ φ m ≤ Real.pi / 2 - α := fun m => by
    dsimp [φ]
    refine ⟨le_min (by linarith) ?_, min_le_left _ _⟩
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith
  let c : Fin K → ℝ := fun m => 1 / 2 + Real.sqrt η * Real.tan (φ m)
  let constMat : Fin K → Mat n := fun m _ _ => c m
  let S : Finset (Mat n) := Finset.univ.image constMat
  have hS_net : IsCutNet ε S := by
    refine ⟨?_, ?_⟩
    · intro B hB i j
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hB
      exact (tan_param_bounds hη0 hη1 (hφ_mem m).1 (hφ_mem m).2).1
    · intro A hA
      let p : ℝ := (∑ i : Fin n, ∑ j : Fin n, A i j) / (n : ℝ) ^ 2
      have hp0 : 0 ≤ p := div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hA i j).1) (by positivity)
      have hp1 : p ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc ∑ i : Fin n, ∑ j : Fin n, A i j
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hA i j).2
          _ = (n : ℝ) ^ 2 := by simp [Finset.sum_const, sq]
      obtain ⟨hθlo, hθhi, hθeq⟩ := arctan_of_unit hη0 hη1 hp0 hp1
      let θ : ℝ := Real.arctan ((p - 1 / 2) / Real.sqrt η)
      let idx : ℕ := min (K - 1) ⌊(θ - (-(Real.pi / 2) + α)) / (2 * α)⌋₊
      have hidx_lt : idx < K := by
        have : idx ≤ K - 1 := min_le_left _ _
        omega
      let m : Fin K := ⟨idx, hidx_lt⟩
      have hclose_ang : θ - φ m ≤ α ∧ φ m - θ ≤ α := by
        have hK_cov : Real.pi / 2 - α ≤ -(Real.pi / 2) + α + 2 * (K : ℝ) * α := by
          have h1 : Real.pi / (2 * α) ≤ (K : ℝ) + 1 := by linarith
          rw [div_le_iff₀ (by positivity)] at h1
          linarith
        dsimp [φ, m, idx]
        by_cases hfl : ⌊(θ - (-(Real.pi / 2) + α)) / (2 * α)⌋₊ ≤ K - 1
        · rw [min_eq_right hfl]
          set q := ⌊(θ - (-(Real.pi / 2) + α)) / (2 * α)⌋₊
          have hq_lo : (q : ℝ) * (2 * α) ≤ θ - (-(Real.pi / 2) + α) := by
            have := Nat.floor_le (div_nonneg (by linarith) (by positivity) :
              0 ≤ (θ - (-(Real.pi / 2) + α)) / (2 * α))
            exact (le_div_iff₀ (by positivity)).mp this
          have hq_hi : θ - (-(Real.pi / 2) + α) < ((q : ℝ) + 1) * (2 * α) := by
            have := Nat.lt_floor_add_one ((θ - (-(Real.pi / 2) + α)) / (2 * α))
            exact (div_lt_iff₀ (by positivity)).mp this
          rcases le_total (Real.pi / 2 - α) (-(Real.pi / 2) + 2 * α + 2 * (q : ℝ) * α) with hmin | hmin
          · rw [min_eq_left hmin]
            constructor <;> linarith
          · rw [min_eq_right hmin]
            constructor <;> linarith
        · have hge : K - 1 ≤ ⌊(θ - (-(Real.pi / 2) + α)) / (2 * α)⌋₊ := by omega
          rw [min_eq_left hge]
          have hsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hK_pos
          rw [hsub]
          have hθ_ge : ((K : ℝ) - 1) * (2 * α) ≤ θ - (-(Real.pi / 2) + α) := by
            have h1 : ((K - 1 : ℕ) : ℝ) ≤ (⌊(θ - (-(Real.pi / 2) + α)) / (2 * α)⌋₊ : ℝ) := by
              exact_mod_cast hge
            rw [hsub] at h1
            have h2 := h1.trans (Nat.floor_le (div_nonneg (by linarith) (by positivity)))
            exact (le_div_iff₀ (by positivity)).mp h2
          rcases le_total (Real.pi / 2 - α) (-(Real.pi / 2) + 2 * α + 2 * ((K : ℝ) - 1) * α) with hmin | hmin
          · rw [min_eq_left hmin]
            constructor <;> linarith
          · rw [min_eq_right hmin]
            constructor <;> linarith
      have hc_mem := tan_param_bounds hη0 hη1 (hφ_mem m).1 (hφ_mem m).2
      have ⟨h1, h2⟩ := tan_cover_iff hη0 hη1 hθlo hθhi (hφ_mem m).1 (hφ_mem m).2
      have hmax : max ((1 - c m) * p) (c m * (1 - p)) ≤ 1 / 4 + η := by
        rw [← hθeq]
        exact max_le (h1.mpr hclose_ang.1) (h2.mpr hclose_ang.2)
      refine ⟨constMat m, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩, ?_⟩
      refine (cutNorm_sub_const_le hn hA hc_mem.1 hc_mem.2).trans ?_
      have hmul := mul_le_mul_of_nonneg_right hmax (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      have heq : (1 / 4 + η) * (n : ℝ) ^ 2 = ε := by dsimp [η]; field_simp; ring
      linarith
  calc coveringNumber n ε ≤ S.card := coveringNumber_le_of_net hS_net
    _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
    _ = K := by simp

lemma sorted_interval_cover_length {r : ℝ} (hr : 0 < r) :
    ∀ (l : List ℝ), l.Pairwise (· ≤ ·) →
      ∀ (a b : ℝ), a ≤ b →
      (∀ x : ℝ, a ≤ x → x ≤ b → ∃ y ∈ l, |x - y| ≤ r) →
      b - a ≤ (l.length : ℝ) * (2 * r) := by
  intro l
  induction l with
  | nil =>
      intro _ a b hab hcov
      obtain ⟨y, hy, _⟩ := hcov a le_rfl hab
      simp at hy
  | cons y ys ih =>
      intro hpw a b hab hcov
      have hys_pw : ys.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hy_le : ∀ z ∈ ys, y ≤ z := (List.pairwise_cons.mp hpw).1
      by_cases h1 : y + r < a
      · have hcov' : ∀ x, a ≤ x → x ≤ b → ∃ z ∈ ys, |x - z| ≤ r := fun x hax hxb => by
          obtain ⟨z, hz, hxz⟩ := hcov x hax hxb
          rcases List.mem_cons.mp hz with rfl | hmem
          · rw [abs_le] at hxz; linarith
          · exact ⟨z, hmem, hxz⟩
        have hih := ih hys_pw a b hab hcov'
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith
      · push Not at h1
        have hya : y - r ≤ a := by
          obtain ⟨z, hz, haz⟩ := hcov a le_rfl hab
          rw [abs_le] at haz
          rcases List.mem_cons.mp hz with rfl | hmem
          · linarith
          · linarith [hy_le z hmem]
        by_cases h2 : b ≤ y + r
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          nlinarith
        · push Not at h2
          let a' := y + r
          have hcov_open : ∀ x, a' < x → x ≤ b → ∃ z ∈ ys, |x - z| ≤ r := fun x hax hxb => by
            obtain ⟨z, hz, hxz⟩ := hcov x (by linarith) hxb
            rcases List.mem_cons.mp hz with rfl | hmem
            · rw [abs_le] at hxz; linarith
            · exact ⟨z, hmem, hxz⟩
          have hcov' : ∀ x, a' ≤ x → x ≤ b → ∃ z ∈ ys, |x - z| ≤ r := fun x hax hxb => by
            rcases eq_or_lt_of_le hax with rfl | hlt
            · cases ys with
              | nil =>
                  obtain ⟨z, hz, _⟩ := hcov_open b h2 le_rfl
                  simp at hz
              | cons w ws =>
                  have hw_le : ∀ u ∈ ws, w ≤ u := (List.pairwise_cons.mp hys_pw).1
                  have hw1 : w - r ≤ a' := by
                    by_contra hgt
                    push Not at hgt
                    let mid := min b ((a' + (w - r)) / 2)
                    have hmid_gt : a' < mid := lt_min h2 (by linarith)
                    have hmid_le : mid ≤ b := min_le_left _ _
                    have hmid_lt : mid < w - r := (min_le_right _ _).trans_lt (by linarith)
                    obtain ⟨z, hz, hmz⟩ := hcov_open mid hmid_gt hmid_le
                    rw [abs_le] at hmz
                    rcases List.mem_cons.mp hz with rfl | hmem
                    · linarith
                    · linarith [hw_le z hmem]
                  have hw2 : a' ≤ w + r := by
                    have := hy_le w (List.mem_cons_self ..)
                    linarith
                  exact ⟨w, List.mem_cons_self .., abs_le.mpr ⟨by linarith, by linarith⟩⟩
            · exact hcov_open x hlt hxb
          have hih := ih hys_pw a' b h2.le hcov'
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          nlinarith

lemma exists_uncovered_point {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r) (F : Finset ℝ)
    (hsmall : (F.card : ℝ) * (2 * r) < b - a) :
    ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ ∀ y ∈ F, r < |x - y| := by
  by_contra hall
  push Not at hall
  let l := F.sort (· ≤ ·)
  have hpw : l.Pairwise (· ≤ ·) := Finset.pairwise_sort F (· ≤ ·)
  have hlen : l.length = F.card := Finset.length_sort _
  have hcov : ∀ x, a ≤ x → x ≤ b → ∃ y ∈ l, |x - y| ≤ r := fun x hax hxb => by
    obtain ⟨y, hy, hxy⟩ := hall x hax hxb
    exact ⟨y, (Finset.mem_sort _).mpr hy, hxy⟩
  have hle := sorted_interval_cover_length hr l hpw a b hab hcov
  rw [hlen] at hle
  linarith

lemma bounded_regime_lower_bound {n : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) ^ 2 / 4 < ε) (hhi : ε < (n : ℝ) ^ 2 / 2)
    {S : Finset (Mat n)} (hS : IsCutNet ε S) :
    let η := ε / (n : ℝ) ^ 2 - 1 / 4
    min (Real.exp (2 * η ^ 2 * (n : ℝ)))
        (Real.pi / (2 * Real.arctan (2 * Real.sqrt (2 * η))) - 1) ≤ (S.card : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let η : ℝ := ε / (n : ℝ) ^ 2 - 1 / 4
  have hη0 : 0 < η := by
    dsimp [η]; rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  dsimp only
  by_contra hlt
  push Not at hlt
  have hlt1 : (S.card : ℝ) < Real.exp (2 * η ^ 2 * (n : ℝ)) := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : (S.card : ℝ) < Real.pi / (2 * Real.arctan (2 * Real.sqrt (2 * η))) - 1 :=
    lt_of_lt_of_le hlt (min_le_right _ _)
  have hcard2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast two_le_card_of_net hn hhi hS
  have h2η_lt : 2 * η < 1 / 4 := by
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ 2 * Real.sqrt (2 * η) := by
      have : 1 / 2 ≤ Real.sqrt (2 * η) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      linarith
    have hα : Real.pi / 4 ≤ Real.arctan (2 * Real.sqrt (2 * η)) := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono.monotone h1
    have hdiv : Real.pi / (2 * Real.arctan (2 * Real.sqrt (2 * η))) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨hα0, hα4, _⟩ := arctan_bounds (by positivity : 0 < 2 * η) h2η_lt
  let α' : ℝ := Real.arctan (2 * Real.sqrt (2 * η))
  let pPrime : Mat n → ℝ := fun B =>
    (∑ i : Fin n, min ((∑ j : Fin n, B i j) / (n : ℝ)) 1) / (n : ℝ)
  have hpPrime_mem : ∀ B ∈ S, 0 ≤ pPrime B ∧ pPrime B ≤ 1 := fun B hB => by
    dsimp [pPrime]
    constructor
    · refine div_nonneg (Finset.sum_nonneg fun i _ => le_min ?_ zero_le_one) hn_pos.le
      exact div_nonneg (Finset.sum_nonneg fun j _ => hS.1 B hB i j) hn_pos.le
    · rw [div_le_one hn_pos]
      calc ∑ i : Fin n, min ((∑ j : Fin n, B i j) / (n : ℝ)) 1
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = (n : ℝ) := by simp
  let φB : Mat n → ℝ := fun B => Real.arctan ((pPrime B - 1 / 2) / Real.sqrt (2 * η))
  let F : Finset ℝ := S.image φB
  have hF_small : (F.card : ℝ) * (2 * α') < (Real.pi / 2 - α') - (-(Real.pi / 2) + α') := by
    have hF_le : (F.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hlt2' : (S.card : ℝ) * (2 * α') < Real.pi - 2 * α' := by
      have : (S.card : ℝ) + 1 < Real.pi / (2 * α') := by linarith
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    nlinarith
  obtain ⟨θ, hθlo, hθhi, hθfar⟩ :=
    exists_uncovered_point (a := -(Real.pi / 2) + α') (b := Real.pi / 2 - α') (by linarith) hα0 F hF_small
  let pStar : ℝ := 1 / 2 + Real.sqrt (2 * η) * Real.tan θ
  have hpStar_mem := tan_param_bounds (by positivity : 0 < 2 * η) h2η_lt hθlo hθhi
  let pVec : Fin n → ℝ := fun _ => pStar
  have hpVec : ∀ i, 0 ≤ pVec i ∧ pVec i ≤ 1 := fun _ => hpStar_mem
  let T : Mat n → Finset (Fin n → Bool) := fun B =>
    Finset.univ.filter (fun u => cutNorm (fun i j => rowMat u i j - B i j) ≤ ε)
  have hT_weight : ∀ B ∈ S, ∑ u ∈ T B, bernWeight pVec u ≤
      Real.exp (-(2 * η ^ 2 * (n : ℝ))) := fun B hB => by
    let r : Fin n → ℝ := fun i => (∑ j : Fin n, B i j) / (n : ℝ)
    let r' : Fin n → ℝ := fun i => min (r i) 1
    have hr'_mem : ∀ i, 0 ≤ r' i ∧ r' i ≤ 1 := fun i =>
      ⟨le_min (div_nonneg (Finset.sum_nonneg fun j _ => hS.1 B hB i j) hn_pos.le) zero_le_one,
       min_le_right _ _⟩
    obtain ⟨hφlo, hφhi, hφeq⟩ := arctan_of_unit (by positivity : 0 < 2 * η) h2η_lt
      (hpPrime_mem B hB).1 (hpPrime_mem B hB).2
    have hfar : α' < |θ - φB B| := hθfar (φB B) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
    have ⟨hiff1, hiff2⟩ := tan_cover_iff (by positivity : 0 < 2 * η) h2η_lt hθlo hθhi hφlo hφhi
    have hsum_r' : ∑ i : Fin n, r' i = pPrime B * (n : ℝ) := by
      dsimp [pPrime, r', r]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
    have hsum_1r' : ∑ i : Fin n, (1 - r' i) = (1 - pPrime B) * (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_r']
      ring
    have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
    have hexp_eq : -2 * (η * (n : ℝ)) ^ 2 / (Fintype.card (Fin n) : ℝ) =
        -(2 * η ^ 2 * (n : ℝ)) := by
      rw [hcard]; field_simp
    rcases lt_abs.mp hfar with hgt | hgt
    · have hfail : 1 / 4 + 2 * η < (1 - pPrime B) * pStar := by
        rw [← hφeq]
        by_contra hle; push Not at hle
        exact not_le_of_gt hgt (hiff1.mp hle)
      let w : Fin n → ℝ := fun i => 1 - r' i
      have hw : ∀ i, |w i| ≤ 1 := fun i => by
        dsimp [w]; rw [abs_le]; constructor <;> linarith [(hr'_mem i).1, (hr'_mem i).2]
      have hmem : ∀ u ∈ T B,
          ∑ i : Fin n, w i * ((if u i then (1 : ℝ) else 0) - pVec i) ≤ -(η * (n : ℝ)) := by
        intro u hu
        have ⟨_, h1, _⟩ := row_avg_cut_ineqs hn (hS.1 B hB) u (Finset.mem_filter.mp hu).2
        dsimp only at h1
        have hident : ∑ i : Fin n, w i * ((if u i then (1 : ℝ) else 0) - pVec i) =
            (∑ i : Fin n, (if u i then (1 : ℝ) else 0) * (1 - r' i)) -
            (1 - pPrime B) * pStar * (n : ℝ) := by
          have hpt : ∀ i, w i * ((if u i then (1 : ℝ) else 0) - pVec i) =
              (if u i then (1 : ℝ) else 0) * (1 - r' i) - pStar * (1 - r' i) := fun i => by
            dsimp [w, pVec]; ring
          simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_1r']
          ring
        rw [hident]
        have hε_eq : ε / (n : ℝ) = (1 / 4 + η) * (n : ℝ) := by
          dsimp [η]; field_simp; ring
        have hmul : (1 / 4 + 2 * η) * (n : ℝ) < (1 - pPrime B) * pStar * (n : ℝ) :=
          mul_lt_mul_of_pos_right hfail hn_pos
        dsimp [r', r]
        linarith
      have hhoef := hoeffding_lower_tail hpVec hw (t := η * (n : ℝ)) (by positivity) hmem
      rwa [hexp_eq] at hhoef
    · have hgt' : α' < φB B - θ := by linarith
      have hfail : 1 / 4 + 2 * η < pPrime B * (1 - pStar) := by
        rw [← hφeq]
        by_contra hle; push Not at hle
        exact not_le_of_gt hgt' (hiff2.mp hle)
      let w : Fin n → ℝ := fun i => -r' i
      have hw : ∀ i, |w i| ≤ 1 := fun i => by
        dsimp [w]; rw [abs_neg, abs_of_nonneg (hr'_mem i).1]; exact (hr'_mem i).2
      have hmem : ∀ u ∈ T B,
          ∑ i : Fin n, w i * ((if u i then (1 : ℝ) else 0) - pVec i) ≤ -(η * (n : ℝ)) := by
        intro u hu
        have ⟨_, _, h2⟩ := row_avg_cut_ineqs hn (hS.1 B hB) u (Finset.mem_filter.mp hu).2
        dsimp only at h2
        have hident : ∑ i : Fin n, w i * ((if u i then (1 : ℝ) else 0) - pVec i) =
            (∑ i : Fin n, (if u i then (0 : ℝ) else 1) * r' i) -
            pPrime B * (1 - pStar) * (n : ℝ) := by
          have hpt : ∀ i, w i * ((if u i then (1 : ℝ) else 0) - pVec i) =
              (if u i then (0 : ℝ) else 1) * r' i - (1 - pStar) * r' i := fun i => by
            dsimp [w, pVec]; cases u i <;> simp <;> ring
          simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_r']
          ring
        rw [hident]
        have hε_eq : ε / (n : ℝ) = (1 / 4 + η) * (n : ℝ) := by
          dsimp [η]; field_simp; ring
        have hmul : (1 / 4 + 2 * η) * (n : ℝ) < pPrime B * (1 - pStar) * (n : ℝ) :=
          mul_lt_mul_of_pos_right hfail hn_pos
        dsimp [r', r]
        linarith
      have hhoef := hoeffding_lower_tail hpVec hw (t := η * (n : ℝ)) (by positivity) hmem
      rwa [hexp_eq] at hhoef
  have hcover : (Finset.univ : Finset (Fin n → Bool)) ⊆ S.biUnion T := by
    intro u _
    obtain ⟨B, hB, hclose⟩ := hS.2 (rowMat u) (rowMat_inCube u)
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclose⟩⟩
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) * Real.exp (-(2 * η ^ 2 * (n : ℝ))) := by
    calc (1 : ℝ) = ∑ u : Fin n → Bool, bernWeight pVec u := (sum_bernWeight pVec).symm
      _ ≤ ∑ u ∈ S.biUnion T, bernWeight pVec u :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => bernWeight_nonneg hpVec _)
      _ ≤ ∑ B ∈ S, ∑ u ∈ T B, bernWeight pVec u :=
          sum_biUnion_le_sum (fun _ => bernWeight_nonneg hpVec _)
      _ ≤ ∑ _B ∈ S, Real.exp (-(2 * η ^ 2 * (n : ℝ))) :=
          Finset.sum_le_sum fun B hB => hT_weight B hB
      _ = (S.card : ℝ) * Real.exp (-(2 * η ^ 2 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (2 * η ^ 2 * (n : ℝ)))
  rw [one_mul, mul_assoc (S.card : ℝ), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  linarith

/-! Section 10: Combining all regimes into the main theorem -/

lemma exp_regime_lower {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε4 : ε < (n : ℝ) ^ 2 / 4) :
    (1 / 1000000 : ℝ) * (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 * rate n ε ≤
      Real.log (coveringNumber n ε : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnsqrt : (0 : ℝ) < (n : ℝ) * Real.sqrt n := by positivity
  obtain ⟨S0, hS0, _⟩ := exists_net_hoeffding n ε hn hε
  obtain ⟨⟨Smin, hSmin, hSmin_card⟩, _⟩ := isLeast_coveringNumber_of_exists ⟨S0, hS0⟩
  have h1m4_le : (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 ≤ 1 := by
    have hpos : 0 < 4 * ε / (n : ℝ) ^ 2 := by positivity
    have hlt1 : 4 * ε / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hrate_nn : 0 ≤ rate n ε := by
    dsimp [rate]
    refine le_min ?_ (by positivity)
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    have : 0 < (n : ℝ) * Real.sqrt n / ε := by positivity
    linarith
  · -- Lower bound
    by_cases hcase1 : ε ≤ (n : ℝ) * Real.sqrt n / 310
    · let x : ℝ := (n : ℝ) * Real.sqrt n / ε
      have hx : 310 ≤ x := by
        dsimp [x]; rw [le_div_iff₀ hε]; linarith
      have hlit := littlewood_lower_bound hn hε hSmin
      rw [hSmin_card] at hlit
      have hx155 : 2 ≤ x / 155 := by linarith
      have hlog_ge : (n : ℝ) ^ 2 * Real.log (x / 155) ≤ Real.log (coveringNumber n ε : ℝ) := by
        have hpos_base : 0 < x / 155 := by linarith
        have h1 := Real.log_le_log (pow_pos hpos_base (n ^ 2)) (by
          simpa [x, div_div, mul_comm (155 : ℝ)] using hlit)
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hpow9 : 2 + x ≤ (x / 155) ^ 9 := by
        have h28 : (2 : ℝ) ^ 8 ≤ (x / 155) ^ 8 := pow_le_pow_left₀ (by norm_num) hx155 8
        have h29 : (2 : ℝ) ^ 8 * (x / 155) ≤ (x / 155) ^ 9 := by
          rw [show (x / 155) ^ 9 = (x / 155) ^ 8 * (x / 155) by ring]
          exact mul_le_mul_of_nonneg_right h28 (by linarith)
        norm_num at h29
        linarith
      have hlog_cmp : Real.log (2 + x) ≤ 9 * Real.log (x / 155) := by
        have h1 := Real.log_le_log (by linarith) hpow9
        rw [Real.log_pow] at h1
        norm_num at h1
        exact h1
      have hrate_le : rate n ε ≤ (n : ℝ) ^ 2 * Real.log (2 + x) := min_le_left _ _
      have h9 : (1 / 9 : ℝ) * rate n ε ≤ Real.log (coveringNumber n ε : ℝ) := by
        nlinarith [sq_nonneg (n : ℝ)]
      have hc : (1 / 1000000 : ℝ) * (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 * rate n ε ≤ (1 / 9 : ℝ) * rate n ε := by
        nlinarith
      exact hc.trans h9
    · push Not at hcase1
      by_cases hcase2 : ε ≤ (n : ℝ) ^ 2 / 111
      · obtain ⟨hk1, hkn, hkhin⟩ := rect_khintchine_lower_bound hn hε hcase2 hSmin
        rw [hSmin_card] at hkhin
        set k := min n ⌊(n : ℝ) ^ 4 / (12288 * ε ^ 2)⌋₊
        have hlog_ge : (n * k : ℝ) / 8 ≤ Real.log (coveringNumber n ε : ℝ) := by
          have h1 := Real.log_le_log (Real.exp_pos _) hkhin
          rwa [Real.log_exp] at h1
        rcases min_cases n ⌊(n : ℝ) ^ 4 / (12288 * ε ^ 2)⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
        · have hk_eq : k = n := heq
          have hrate_le : rate n ε ≤ (n : ℝ) ^ 2 * 9 := by
            have h1 : rate n ε ≤ (n : ℝ) ^ 2 * Real.log (2 + (n : ℝ) * Real.sqrt n / ε) := min_le_left _ _
            have h2 : (n : ℝ) * Real.sqrt n / ε < 310 := by
              rw [div_lt_iff₀ hε]; linarith
            have h3 : Real.log (2 + (n : ℝ) * Real.sqrt n / ε) ≤ 9 := by
              have hlt312 : 2 + (n : ℝ) * Real.sqrt n / ε < Real.exp 9 := by
                have h2e := exp_one_gt_two
                have hpow : (2 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
                  pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
                rw [← Real.exp_nat_mul] at hpow
                norm_num at hpow
                linarith
              have := Real.log_le_log (by positivity) hlt312.le
              rwa [Real.log_exp] at this
            exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          rw [hk_eq] at hlog_ge
          have h72 : (1 / 72 : ℝ) * rate n ε ≤ Real.log (coveringNumber n ε : ℝ) := by
            nlinarith
          have hc : (1 / 1000000 : ℝ) * (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 * rate n ε ≤ (1 / 72 : ℝ) * rate n ε := by
            nlinarith
          exact hc.trans h72
        · have hratio_ge : (1 : ℝ) ≤ (n : ℝ) ^ 4 / (12288 * ε ^ 2) := by
            rw [one_le_div (by positivity)]
            have hsq : ε ^ 2 ≤ ((n : ℝ) ^ 2 / 111) ^ 2 := pow_le_pow_left₀ hε.le hcase2 2
            nlinarith
          have hk_half : (n : ℝ) ^ 4 / (24576 * ε ^ 2) ≤ (k : ℝ) := by
            have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hk_eq : k = ⌊(n : ℝ) ^ 4 / (12288 * ε ^ 2)⌋₊ := heq
            have hlt_add : (n : ℝ) ^ 4 / (12288 * ε ^ 2) < (k : ℝ) + 1 := by
              rw [hk_eq]; exact Nat.lt_floor_add_one _
            linarith [show (n : ℝ) ^ 4 / (24576 * ε ^ 2) = ((n : ℝ) ^ 4 / (12288 * ε ^ 2)) / 2 by ring]
          have hrate_le : rate n ε ≤ (n : ℝ) ^ 5 / ε ^ 2 := min_le_right _ _
          have hbound : (1 / 196608 : ℝ) * rate n ε ≤ (n * k : ℝ) / 8 := by
            have hmul := mul_le_mul_of_nonneg_left hk_half hn_pos.le
            have hrew : (n : ℝ) * ((n : ℝ) ^ 4 / (24576 * ε ^ 2)) / 8 =
                (1 / 196608 : ℝ) * ((n : ℝ) ^ 5 / ε ^ 2) := by ring
            nlinarith
          have hc : (1 / 1000000 : ℝ) * (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 * rate n ε ≤
              (1 / 196608 : ℝ) * rate n ε := by
            nlinarith
          exact hc.trans (hbound.trans hlog_ge)
      · push Not at hcase2
        have hrow := row_const_lower_bound hn hε4 hSmin
        rw [hSmin_card] at hrow
        have hlog_ge : 8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ) ≤
            Real.log (coveringNumber n ε : ℝ) := by
          have h1 := Real.log_le_log (Real.exp_pos _) hrow
          rwa [Real.log_exp] at h1
        have hrate_le : rate n ε ≤ 12321 * (n : ℝ) := by
          have h1 : rate n ε ≤ (n : ℝ) ^ 5 / ε ^ 2 := min_le_right _ _
          have hsq : ((n : ℝ) ^ 2 / 111) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hcase2.le 2
          have h2 : (n : ℝ) ^ 5 / ε ^ 2 ≤ 12321 * (n : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          exact h1.trans h2
        have heq_sq : 8 * (1 / 4 - ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ) =
            (1 / 2 : ℝ) * (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 * (n : ℝ) := by ring
        rw [heq_sq] at hlog_ge
        have hsq_nn : 0 ≤ (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 := sq_nonneg _
        nlinarith
lemma exp_regime_upper {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε4 : ε < (n : ℝ) ^ 2 / 4) :
    Real.log (coveringNumber n ε : ℝ) ≤ 4 * rate n ε := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨S0, hS0, _⟩ := exists_net_hoeffding n ε hn hε
  obtain ⟨⟨Smin, hSmin, hSmin_card⟩, _⟩ := isLeast_coveringNumber_of_exists ⟨S0, hS0⟩
  have hN_pos : (0 : ℝ) < (coveringNumber n ε : ℝ) := by
    have : 1 ≤ coveringNumber n ε := by rw [← hSmin_card]; exact one_le_card_of_net hSmin
    exact_mod_cast this
  · -- Upper bound
    by_cases hsmall : ε ≤ (n : ℝ) * Real.sqrt n
    · obtain ⟨S, hS, hcard⟩ := exists_net_hoeffding n ε hn hε
      have hN_le : (coveringNumber n ε : ℝ) ≤ (⌈2 * (n : ℝ) * Real.sqrt n / ε⌉₊ + 1 : ℝ) ^ (n ^ 2) := by
        exact_mod_cast (coveringNumber_le_of_net hS).trans hcard
      let x : ℝ := (n : ℝ) * Real.sqrt n / ε
      have h2x : 2 * (n : ℝ) * Real.sqrt n / ε = 2 * x := by dsimp [x]; ring
      rw [h2x] at hN_le
      have hx_ge1 : 1 ≤ x := by dsimp [x]; rw [one_le_div hε]; exact hsmall
      have hbase_le : (⌈2 * x⌉₊ : ℝ) + 1 ≤ (2 + x) ^ 2 := by
        have hceil : (⌈2 * x⌉₊ : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by positivity)
        nlinarith
      have hN_le2 : (coveringNumber n ε : ℝ) ≤ ((2 + x) ^ 2) ^ (n ^ 2) :=
        hN_le.trans (pow_le_pow_left₀ (by positivity) hbase_le (n ^ 2))
      have hlog_le : Real.log (coveringNumber n ε : ℝ) ≤ 2 * (n : ℝ) ^ 2 * Real.log (2 + x) := by
        have h1 := Real.log_le_log hN_pos hN_le2
        rw [Real.log_pow, Real.log_pow] at h1
        push_cast at h1
        linarith
      have hcmp : (n : ℝ) ^ 2 * Real.log (2 + x) ≤ 2 * rate n ε := by
        dsimp [rate]
        have hlog_x : Real.log (2 + x) ≤ 2 * x ^ 2 := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + x)
          nlinarith
        have hx2 : (n : ℝ) ^ 2 * x ^ 2 = (n : ℝ) ^ 5 / ε ^ 2 := by
          dsimp [x]
          rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          ring
        have h2 : (n : ℝ) ^ 2 * Real.log (2 + x) ≤ 2 * ((n : ℝ) ^ 5 / ε ^ 2) := by
          rw [← hx2]
          nlinarith [sq_nonneg (n : ℝ)]
        have hlog_nn : 0 ≤ (n : ℝ) ^ 2 * Real.log (2 + x) :=
          mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
        rcases min_cases ((n : ℝ) ^ 2 * Real.log (2 + x)) ((n : ℝ) ^ 5 / ε ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith
        · rw [hm]; exact h2
      linarith
    · push Not at hsmall
      obtain ⟨S, hS, hcard⟩ := exists_net_frieze_kannan n ε hn hε
      let K : ℕ := ⌊(n : ℝ) ^ 4 / (4 * ε ^ 2)⌋₊ + 1
      have hN_le_nat : coveringNumber n ε ≤ (1 + 2 ^ (2 * n + 1)) ^ K :=
        (coveringNumber_le_of_net hS).trans hcard
      have hN_le : (coveringNumber n ε : ℝ) ≤ ((1 + 2 ^ (2 * n + 1) : ℕ) : ℝ) ^ K := by
        exact_mod_cast hN_le_nat
      have hbase_le : ((1 + 2 ^ (2 * n + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * n + 2) := by
        have hnat : 1 + 2 ^ (2 * n + 1) ≤ 2 ^ (2 * n + 2) := by
          have h1 : 1 ≤ 2 ^ (2 * n + 1) := Nat.one_le_two_pow
          rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ]
          omega
        exact_mod_cast hnat
      have hN_le2 : (coveringNumber n ε : ℝ) ≤ (2 : ℝ) ^ ((2 * n + 2) * K) := by
        calc (coveringNumber n ε : ℝ) ≤ ((1 + 2 ^ (2 * n + 1) : ℕ) : ℝ) ^ K := hN_le
          _ ≤ ((2 : ℝ) ^ (2 * n + 2)) ^ K := pow_le_pow_left₀ (by positivity) hbase_le K
          _ = (2 : ℝ) ^ ((2 * n + 2) * K) := (pow_mul _ _ _).symm
      have hlog_le : Real.log (coveringNumber n ε : ℝ) ≤
          ((2 * n + 2 : ℕ) : ℝ) * (K : ℝ) * Real.log 2 := by
        have h1 := Real.log_le_log hN_pos hN_le2
        rw [Real.log_pow] at h1
        push_cast at h1 ⊢
        linarith
      have hratio_gt : (4 : ℝ) < (n : ℝ) ^ 4 / (4 * ε ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have hsq : ε ^ 2 < ((n : ℝ) ^ 2 / 4) ^ 2 := pow_lt_pow_left₀ hε4 hε.le (by norm_num)
        nlinarith
      have hK_le : (K : ℝ) ≤ (n : ℝ) ^ 4 / (2 * ε ^ 2) := by
        have hfl : (⌊(n : ℝ) ^ 4 / (4 * ε ^ 2)⌋₊ : ℝ) ≤ (n : ℝ) ^ 4 / (4 * ε ^ 2) :=
          Nat.floor_le (by positivity)
        dsimp [K]; push_cast
        have : (n : ℝ) ^ 4 / (2 * ε ^ 2) = 2 * ((n : ℝ) ^ 4 / (4 * ε ^ 2)) := by ring
        linarith
      have h2n2 : ((2 * n + 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by push_cast; linarith
      have hlog_le2 : Real.log (coveringNumber n ε : ℝ) ≤
          2 * Real.log 2 * ((n : ℝ) ^ 5 / ε ^ 2) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc Real.log (coveringNumber n ε : ℝ)
            ≤ ((2 * n + 2 : ℕ) : ℝ) * (K : ℝ) * Real.log 2 := hlog_le
          _ ≤ (4 * (n : ℝ)) * ((n : ℝ) ^ 4 / (2 * ε ^ 2)) * Real.log 2 := by gcongr
          _ = 2 * Real.log 2 * ((n : ℝ) ^ 5 / ε ^ 2) := by ring
      have hcmp : Real.log 2 * ((n : ℝ) ^ 5 / ε ^ 2) ≤ rate n ε := by
        dsimp [rate]
        refine le_min ?_ ?_
        · have hx_lt : (n : ℝ) ^ 5 / ε ^ 2 < (n : ℝ) ^ 2 := by
            rw [div_lt_iff₀ (by positivity)]
            have hsq : ((n : ℝ) * Real.sqrt n) ^ 2 < ε ^ 2 :=
              pow_lt_pow_left₀ hsmall (by positivity) (by norm_num)
            have hnsq : ((n : ℝ) * Real.sqrt n) ^ 2 = (n : ℝ) ^ 3 := by
              rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
            nlinarith [sq_nonneg (n : ℝ)]
          have hlog_ge2 : Real.log 2 ≤ Real.log (2 + (n : ℝ) * Real.sqrt n / ε) :=
            Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) < (n : ℝ) * Real.sqrt n / ε by positivity])
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          calc Real.log 2 * ((n : ℝ) ^ 5 / ε ^ 2)
              ≤ Real.log 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hx_lt.le hlog2_pos.le
            _ = (n : ℝ) ^ 2 * Real.log 2 := mul_comm _ _
            _ ≤ (n : ℝ) ^ 2 * Real.log (2 + (n : ℝ) * Real.sqrt n / ε) :=
                mul_le_mul_of_nonneg_left hlog_ge2 (by positivity)
        · have hlog2_le : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          exact mul_le_of_le_one_left (by positivity) hlog2_le
      have hrate_nn : 0 ≤ rate n ε :=
        le_trans (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) hcmp
      have h2eq : 2 * Real.log 2 * ((n : ℝ) ^ 5 / ε ^ 2) =
          2 * (Real.log 2 * ((n : ℝ) ^ 5 / ε ^ 2)) := by ring
      linarith

lemma result : type_of% @OMA.S_mo_53542_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n ε hn hε
    obtain ⟨S, hS, _⟩ := exists_net_hoeffding n ε hn hε
    exact isLeast_coveringNumber_of_exists ⟨S, hS⟩
  · refine ⟨1 / 1000000, 4, by norm_num, by norm_num, ?_⟩
    intro n ε hn hε hε4
    exact ⟨exp_regime_lower hn hε hε4, exp_regime_upper hn hε hε4⟩
  · intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hε : 0 < (n : ℝ) ^ 2 / 4 := by positivity
    obtain ⟨S0, hS0, _⟩ := exists_net_hoeffding n ((n : ℝ) ^ 2 / 4) hn hε
    obtain ⟨⟨Smin, hSmin, hcard⟩, _⟩ := isLeast_coveringNumber_of_exists ⟨S0, hS0⟩
    refine ⟨?_, critical_upper_bound hn⟩
    rw [← hcard]
    exact two_le_card_of_net hn (by nlinarith) hSmin
  · intro n ε hn hlo hhi
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hε : 0 < ε := lt_trans (by positivity) hlo
    obtain ⟨S0, hS0, _⟩ := exists_net_hoeffding n ε hn hε
    obtain ⟨⟨Smin, hSmin, hcard⟩, _⟩ := isLeast_coveringNumber_of_exists ⟨S0, hS0⟩
    refine ⟨?_, bounded_regime_upper_bound hn hlo hhi, ?_⟩
    · rw [← hcard]; exact two_le_card_of_net hn hhi hSmin
    · rw [← hcard]; exact bounded_regime_lower_bound hn hlo hhi hSmin
  · intro n ε _ hge
    exact coveringNumber_eq_one_of_ge hge

end

end OMA.P_mo_53542_c3

theorem OMA.solution : type_of% @OMA.S_mo_53542_c3.main := OMA.P_mo_53542_c3.result

