import OMAStatements.S_mo_44807_c3

/-! The conjugate configurations used for the tame obstruction are from mo-44807-c2. -/

open OMA.S_mo_44807_c3 Matrix MvPolynomial
namespace OMA.P_mo_44807_c3

noncomputable section
variable {F : Type*} [Field F]

lemma four_identity (R : Four F) : fourAction 1 1 R = R := by
  ext i j
  simp [fourAction]

lemma four_comp (g h : (Matrix (Fin 2) (Fin 2) F)ˣ) (s t : Fin 4 → Fˣ) (R : Four F) :
    fourAction g s (fourAction h t R) = fourAction (g * h) (t * s) R := by
  ext i j
  simp only [fourAction, Matrix.of_apply, Units.val_mul, Pi.mul_apply, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  ring

def fourPull (g : (Matrix (Fin 2) (Fin 2) F)ˣ) (s : Fin 4 → Fˣ)
    (a : Coord 4 1 2) : MvPolynomial (Coord 4 1 2) F :=
  (C (g.val a.1 0) * X (0,a.2) + C (g.val a.1 1) * X (1,a.2)) * C (s a.2.1).val

lemma four_pull_eval (g : (Matrix (Fin 2) (Fin 2) F)ˣ) (s : Fin 4 → Fˣ)
    (R : Four F) (p : MvPolynomial (Coord 4 1 2) F) :
    value (bind₁ (fourPull g s) p) R = value p (fourAction g s R) := by
  unfold value
  change MvPolynomial.eval _ (MvPolynomial.eval₂ C (fourPull g s) p) = _
  rw [← MvPolynomial.eval_assoc]
  apply congrArg (fun f => MvPolynomial.eval f p)
  funext a
  simp [fourPull, fourAction, Matrix.mul_apply, Fin.sum_univ_two, Function.comp_apply]

lemma template_mem_piece (c : Fin 4 → Fin 5) {U : Set F} {t : F} (ht : t ∈ U) :
    template c t ∈ piece c U := by
  intro p hp
  simpa only [four_identity] using hp t ht 1 1

lemma piece_stable (c : Fin 4 → Fin 5) (U : Set F) (g s) (R : Four F)
    (hR : R ∈ piece c U) : fourAction g s R ∈ piece c U := by
  intro p hp
  rw [← four_pull_eval]
  apply hR
  intro t ht a b
  rw [four_pull_eval, four_comp]
  exact hp t ht _ _

lemma piece_invariant (c : Fin 4 → Fin 5) (U : Set F) : fourInvariant (piece c U) := by
  intro g s R
  refine ⟨piece_stable c U g s R, fun h => ?_⟩
  have hh := piece_stable c U g⁻¹ s⁻¹ _ h
  rwa [four_comp, inv_mul_cancel, mul_inv_cancel, four_identity] at hh

lemma algebraic_iUnion {ι : Type*} [Fintype ι] (S : ι → Set (Four F))
    (hS : ∀ i, algebraic (S i)) : algebraic (⋃ i, S i) := by
  classical
  choose P hP using hS
  refine ⟨{p | ∃ q : ι → MvPolynomial (Coord 4 1 2) F,
    (∀ i, q i ∈ P i) ∧ p = ∏ i, q i}, ?_⟩
  ext R
  constructor
  · intro h p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨q, hq, rfl⟩ := hp
    rw [hP i] at hi
    have e : value (q i) R = 0 := hi _ (hq i)
    unfold value at e ⊢
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) e
  · intro h
    by_contra hn
    have ex (i : ι) : ∃ p ∈ P i, value p R ≠ 0 := by
      have hi : R ∉ OMA.S_mo_44807_c3.zeroLocus (P i) := fun hr => hn (Set.mem_iUnion.mpr ⟨i, (hP i).symm ▸ hr⟩)
      change ¬ (∀ p, p ∈ P i → value p R = 0) at hi
      push Not at hi
      exact hi
    choose q hq hnq using ex
    have e := h _ ⟨q, hq, rfl⟩
    unfold value at e hnq
    rw [map_prod] at e
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hnq i) e

def polynomialPalette (c : Fin 5) (i : Fin 2) : Polynomial F :=
  (![![0,0], ![1,0], ![0,1], ![1,1], ![1,Polynomial.X]] c) i

lemma eval_polynomialPalette (t : F) (c : Fin 5) (i : Fin 2) :
    Polynomial.eval t (polynomialPalette c i) = palette t c i := by
  fin_cases c <;> fin_cases i <;> simp [polynomialPalette, palette]

lemma template_eval (c : Fin 4 → Fin 5) (t : F) (p : MvPolynomial (Coord 4 1 2) F) :
    (MvPolynomial.eval₂ Polynomial.C (fun a => polynomialPalette (c a.2.1) a.1) p).eval t =
      value p (template c t) := by
  change Polynomial.evalRingHom t _ = _
  rw [MvPolynomial.hom_eval₂]
  have e : (Polynomial.evalRingHom t).comp (Polynomial.C : F →+* Polynomial F) = RingHom.id F := by
    ext a
    simp
  rw [e, eval₂_id]
  apply congrArg (fun f => MvPolynomial.eval f p)
  funext a
  exact eval_polynomialPalette t (c a.2.1) a.1

lemma parameter_set (S : Set (Four F)) (h : algebraic S) (c : Fin 4 → Fin 5) :
    {t | template c t ∈ S}.Finite ∨ {t | template c t ∈ S} = Set.univ := by
  classical
  obtain ⟨P, rfl⟩ := h
  by_cases e : ∀ t : F, template c t ∈ OMA.S_mo_44807_c3.zeroLocus P
  · right
    exact Set.eq_univ_of_forall e
  left
  push Not at e
  obtain ⟨t, ht⟩ := e
  have ex : ∃ p ∈ P, value p (template c t) ≠ 0 := by
    change ¬ (∀ p, p ∈ P → value p (template c t) = 0) at ht
    push Not at ht
    exact ht
  obtain ⟨p, hp, hpne⟩ := ex
  let q := MvPolynomial.eval₂ Polynomial.C (fun a => polynomialPalette (c a.2.1) a.1) p
  have hq : q ≠ 0 := by
    intro e
    apply hpne
    rw [← template_eval]
    change q.eval t = 0
    rw [e, Polynomial.eval_zero]
  exact (Polynomial.finite_setOfPred_isRoot hq).subset (fun x hx =>
    (template_eval c x p).trans (hx p hp))


def twoCols (v w : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![v 0, w 0; v 1, w 1]

lemma twoCols_det (v w : Fin 2 → F) :
    (twoCols v w).det = v 0 * w 1 - v 1 * w 0 := by
  simp [twoCols, Matrix.det_fin_two, mul_comm]

lemma twoCols_coord (v w z : Fin 2 → F) (j : Fin 2) :
    (twoCols v w *ᵥ z) j = v j * z 0 + w j * z 1 := by
  fin_cases j <;> simp [twoCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma eq_smul_of_bracket_zero (v w : Fin 2 → F) (hv : v ≠ 0)
    (e : v 0 * w 1 - v 1 * w 0 = 0) : ∃ a : F, w = a • v := by
  have e' := sub_eq_zero.mp e
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro hn
      apply hv
      funext j
      fin_cases j
      · exact h
      · exact hn
    refine ⟨w 1 / v 1, ?_⟩
    funext j
    fin_cases j
    · change w 0 = (w 1 / v 1) * v 0
      simpa [h, h1, eq_comm] using e'
    · exact (div_mul_cancel₀ _ h1).symm
  · refine ⟨w 0 / v 0, ?_⟩
    funext j
    fin_cases j
    · exact (div_mul_cancel₀ _ h).symm
    · change w 1 = (w 0 / v 0) * v 1
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff h).2 (by simpa [mul_comm] using e')

def col4 (R : Four F) (j : Fin 4) : Fin 2 → F := fun i => R i (j,0)

lemma col4_mul (g : Matrix (Fin 2) (Fin 2) F) (R : Four F) (j : Fin 4) :
    col4 (g * R) j = g *ᵥ col4 R j := by
  rfl

lemma basis_col_coords (g : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (R : Four F) (j : Fin 4) (a b : F)
    (h : col4 R j = g.val *ᵥ ![a,b]) :
    col4 (g⁻¹.val * R) j = ![a,b] := by
  rw [col4_mul, h, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

def nonaxis (R : Four F) (j : Fin 4) : Prop := R 0 (j,0) ≠ 0 ∧ R 1 (j,0) ≠ 0

lemma two_axis_columns (R : Four F) :
    ∃ g : (Matrix (Fin 2) (Fin 2) F)ˣ, ∃ j k : Fin 4,
      j ≠ k ∧ ¬ nonaxis (g⁻¹.val * R) j ∧ ¬ nonaxis (g⁻¹.val * R) k := by
  classical
  by_cases h : ∃ j, col4 R j ≠ 0
  · obtain ⟨j, hj⟩ := h
    let v := col4 R j
    by_cases hpair : ∃ k, (twoCols v (col4 R k)).det ≠ 0
    · obtain ⟨k, hk⟩ := hpair
      let w := col4 R k
      let g := Matrix.nonsingInvUnit (twoCols v w) (isUnit_iff_ne_zero.mpr hk)
      have e0 := basis_col_coords g R j 1 0 (by
        funext a
        change v a = (twoCols v w *ᵥ ![1,0]) a
        simp [twoCols_coord])
      have e1 := basis_col_coords g R k 0 1 (by
        funext a
        change w a = (twoCols v w *ᵥ ![0,1]) a
        simp [twoCols_coord])
      refine ⟨g, j, k, ?_, ?_, ?_⟩
      · intro e
        subst k
        simp [twoCols_det, v, mul_comm] at hk
      · exact fun h => h.2 (congrFun e0 1)
      · exact fun h => h.1 (congrFun e1 0)
    · let w : Fin 2 → F := if v 0 = 0 then ![1,0] else ![0,1]
      have hdet : (twoCols v w).det ≠ 0 := by
        by_cases h0 : v 0 = 0
        · have h1 : v 1 ≠ 0 := by
            intro h1
            apply hj
            funext i
            fin_cases i
            · exact h0
            · exact h1
          simp [twoCols_det, w, h0, h1]
        · simp [twoCols_det, w, h0]
      let g := Matrix.nonsingInvUnit (twoCols v w) (isUnit_iff_ne_zero.mpr hdet)
      have ea (k : Fin 4) : ¬ nonaxis (g⁻¹.val * R) k := by
        have he : (twoCols v (col4 R k)).det = 0 := by
          by_contra hn
          exact hpair ⟨k, hn⟩
        have hh := eq_smul_of_bracket_zero v (col4 R k) hj (by simpa [twoCols_det] using he)
        obtain ⟨a, ha⟩ := hh
        have eh := basis_col_coords g R k a 0 (by
          rw [ha]
          funext i
          change a * v i = (twoCols v w *ᵥ ![a,0]) i
          simp [twoCols_coord, mul_comm])
        exact fun hn => hn.2 (congrFun eh 1)
      exact ⟨g, 0, 1, by decide, ea 0, ea 1⟩
  · have hz (j : Fin 4) : col4 R j = 0 := by
      by_contra hn
      exact h ⟨j, hn⟩
    refine ⟨1, 0, 1, by decide, ?_, ?_⟩
    · intro h0
      apply h0.1
      simpa [col4] using congrFun (hz 0) 0
    · intro h1
      apply h1.1
      simpa [col4] using congrFun (hz 1) 0

def slope (R : Four F) (j : Fin 4) : F := R 1 (j,0) / R 0 (j,0)

lemma two_slopes (R : Four F) (j k : Fin 4) (hjk : j ≠ k)
    (hj : ¬ nonaxis R j) (hk : ¬ nonaxis R k) :
    ∃ a b : F, a ≠ 0 ∧ ∀ l, nonaxis R l → slope R l = a ∨ slope R l = b := by
  classical
  by_cases h : ∃ l, nonaxis R l
  · obtain ⟨i, hi⟩ := h
    have hn : slope R i ≠ 0 := div_ne_zero hi.2 hi.1
    by_cases h' : ∃ l, nonaxis R l ∧ l ≠ i
    · obtain ⟨m, hm, hmi⟩ := h'
      refine ⟨slope R i, slope R m, hn, fun l hl => ?_⟩
      have e : l = i ∨ l = m := by
        by_contra hh
        push Not at hh
        have ij : i ≠ j := fun h => hj (h ▸ hi)
        have ik : i ≠ k := fun h => hk (h ▸ hi)
        have mj : m ≠ j := fun h => hj (h ▸ hm)
        have mk : m ≠ k := fun h => hk (h ▸ hm)
        have lj : l ≠ j := fun h => hj (h ▸ hl)
        have lk : l ≠ k := fun h => hk (h ▸ hl)
        omega
      exact e.imp (congrArg (slope R)) (congrArg (slope R))
    · refine ⟨slope R i, slope R i, hn, fun l hl => Or.inl ?_⟩
      congr 1
      by_contra he
      exact h' ⟨l, hl, he⟩
  · exact ⟨1, 1, one_ne_zero, fun l hl => False.elim (h ⟨l, hl⟩)⟩

lemma column_palette (R : Four F) (a b : F) (ha : a ≠ 0) (j : Fin 4)
    (hs : nonaxis R j → slope R j = a ∨ slope R j = b) :
    ∃ c : Fin 5, ∃ s : Fˣ, ∀ i : Fin 2,
      R i (j,0) = (if i = 0 then 1 else a) * palette (b / a) c i * s.val := by
  by_cases h0 : R 0 (j,0) = 0
  · by_cases h1 : R 1 (j,0) = 0
    · refine ⟨0, 1, ?_⟩
      intro i
      fin_cases i <;> simp [palette, h0, h1]
    · refine ⟨2, Units.mk0 (R 1 (j,0) / a) (div_ne_zero h1 ha), ?_⟩
      intro i
      fin_cases i <;> simp [palette, h0]
      field_simp
  · by_cases h1 : R 1 (j,0) = 0
    · refine ⟨1, Units.mk0 (R 0 (j,0)) h0, ?_⟩
      intro i
      fin_cases i <;> simp [palette, h1]
    · rcases hs ⟨h0,h1⟩ with e | e
      · refine ⟨3, Units.mk0 (R 0 (j,0)) h0, ?_⟩
        intro i
        fin_cases i <;> simp [palette]
        exact (div_eq_iff h0).mp e
      · refine ⟨4, Units.mk0 (R 0 (j,0)) h0, ?_⟩
        intro i
        fin_cases i <;> simp [palette]
        rw [← mul_div_assoc, mul_comm a b, mul_div_cancel_right₀ _ ha]
        exact (div_eq_iff h0).mp e

lemma normal_form (R : Four F) :
    ∃ c t g s, R = fourAction g s (template c t) := by
  classical
  obtain ⟨g,j,k,hjk,hj,hk⟩ := two_axis_columns R
  let W := g⁻¹.val * R
  obtain ⟨a,b,ha,hs⟩ := two_slopes W j k hjk hj hk
  choose c s h using fun l => column_palette W a b ha l (hs l)
  let D := Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : F) else a)
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simpa using isUnit_iff_ne_zero.mpr ha
  let d := Matrix.nonsingInvUnit D hD
  have hw : W = fourAction d s (template c (b / a)) := by
    ext i ⟨l,r⟩
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    change _ = (D * template c (b / a)) i (l,0) * (s l).val
    simpa [D, template] using h l i
  refine ⟨c, b / a, g * d, s, ?_⟩
  have ee := congrArg (fourAction g 1) hw
  rw [four_comp, mul_one] at ee
  have eW : fourAction g 1 W = R := by
    ext i l
    simp [fourAction, W, ← Matrix.mul_assoc]
  exact eW ▸ ee

lemma classify (S : Set (Four F)) :
    (algebraic S ∧ fourInvariant S) ↔
      ∃ U : (Fin 4 → Fin 5) → Set F,
        (∀ c, (U c).Finite ∨ U c = Set.univ) ∧ S = ⋃ c, piece c (U c) := by
  classical
  constructor
  · intro ⟨hS,hI⟩
    refine ⟨fun c => {t | template c t ∈ S}, parameter_set S hS, ?_⟩
    ext R
    constructor
    · intro hR
      obtain ⟨c,t,g,s,rfl⟩ := normal_form R
      exact Set.mem_iUnion.mpr ⟨c, piece_stable c _ g s _ (template_mem_piece c
        ((hI g s _).mpr hR))⟩
    · intro hR
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hR
      obtain ⟨P,hP⟩ := hS
      rw [hP]
      intro p hp
      apply hc
      intro t ht g s
      have e := (hI g s _).mp ht
      rw [hP] at e
      exact e p hp
  · rintro ⟨U,_,rfl⟩
    refine ⟨algebraic_iUnion _ (fun _ => ⟨_,rfl⟩), ?_⟩
    intro g s R
    simp only [Set.mem_iUnion]
    exact exists_congr (fun c => piece_invariant c (U c) g s R)

end
end OMA.P_mo_44807_c3

open OMA.S_mo_44807_c3 Matrix
namespace OMA.P_mo_44807_c3
noncomputable section

abbrev Dynkin := Rep ℚ 3 2 3
abbrev Leaf := Fin 3 × Fin 2
abbrev Ax := Axis 3 2 3

def dynA : Dynkin :=
  Matrix.of fun i j =>
    match j.1.val, j.2.val with
    | 0, 0 | 1, 0 | 2, 0 => if i.val = 0 then 1 else 0
    | 0, 1 => if i.val = 1 then 1 else 0
    | 1, 1 => if i.val = 2 then 1 else 0
    | _, _ => if i.val = 0 then 0 else 1

def dynB : Dynkin :=
  Matrix.of fun i j =>
    match j.1.val, j.2.val with
    | 2, 0 => if i.val = 1 then 1 else 0
    | 2, 1 => if i.val = 2 then 1 else 0
    | _, _ => dynA i j

def constraintPattern {K : Type*} [Ring K] (R : Matrix (Fin 3) Leaf K) :
    Matrix Leaf Leaf K :=
  Matrix.of fun i j => if j.1 = 0 then R i.1 j else
    if j.1 = (if i.2 = 0 then 1 else 2) then -R i.1 j else 0

def dynPoly : MvPolynomial (Coord 3 2 3) ℚ :=
  (constraintPattern (Matrix.of fun i j => MvPolynomial.X (i,j))).det

def dynSet : Set Dynkin := {R | (constraintPattern R).det = 0}

lemma dyn_algebraic : algebraic dynSet := by
  refine ⟨{dynPoly}, ?_⟩
  ext R
  change _ ↔ ∀ p ∈ ({dynPoly} : Set _), value p R = 0
  simp only [Set.mem_singleton_iff, forall_eq]
  have he : value dynPoly R = (constraintPattern R).det := by
    unfold value dynPoly
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, constraintPattern, Matrix.of_apply]
    split_ifs <;> simp_all
  exact he.symm ▸ Iff.rfl

def arrow (R : Dynkin) (j : Fin 3) : Matrix (Fin 3) (Fin 2) ℚ :=
  Matrix.of fun i b => R i (j,b)

def send (R : Dynkin) (w : Leaf → ℚ) (j : Fin 3) : Fin 3 → ℚ :=
  arrow R j *ᵥ (fun b => w (j,b))

def agrees (R : Dynkin) (w : Leaf → ℚ) : Prop :=
  send R w 0 = send R w 1 ∧ send R w 0 = send R w 2

lemma constraint_apply (R : Dynkin) (w : Leaf → ℚ) (i : Fin 3) (b : Fin 2) :
    (constraintPattern R *ᵥ w) (i,b) =
      send R w 0 i - send R w (if b = 0 then 1 else 2) i := by
  fin_cases b <;>
    simp [constraintPattern, send, arrow, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

lemma constraint_zero (R : Dynkin) (w : Leaf → ℚ) :
    constraintPattern R *ᵥ w = 0 ↔ agrees R w := by
  constructor
  · intro h
    constructor <;> funext i
    · simpa [constraint_apply, sub_eq_zero] using congrFun h (i,0)
    · simpa [constraint_apply, sub_eq_zero] using congrFun h (i,1)
  · rintro ⟨h1,h2⟩
    funext ⟨i,b⟩
    fin_cases b
    · simp [constraint_apply, h1]
    · simp [constraint_apply, h2]

lemma dyn_nonmem (R : Dynkin) :
    R ∉ dynSet ↔ ∀ w, agrees R w → w = 0 := by
  change (constraintPattern R).det ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj w hw
    apply hinj
    rw [(constraint_zero R w).mpr hw, Matrix.mulVec_zero]
  · intro hn a b hab
    have h : constraintPattern R *ᵥ (a - b) = 0 := by
      rw [Matrix.mulVec_sub, hab, sub_self]
    exact sub_eq_zero.mp (hn _ ((constraint_zero R _).mp h))

def inputChange (u : Fin 3 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (w : Leaf → ℚ) : Leaf → ℚ :=
  fun j => ((u j.1).val *ᵥ fun b => w (j.1,b)) j.2

lemma input_inverse (u : Fin 3 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (w : Leaf → ℚ) :
    inputChange u⁻¹ (inputChange u w) = w := by
  funext ⟨j,b⟩
  change (((u j)⁻¹).val *ᵥ ((u j).val *ᵥ fun c => w (j,c))) b = _
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

lemma input_zero (u : Fin 3 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : inputChange u 0 = 0 := by
  funext ⟨j,b⟩
  fin_cases b <;> simp [inputChange]

lemma arrow_change (g u) (R : Dynkin) (j : Fin 3) :
    arrow (changeBasis g u R) j = g.val * arrow R j * (u j).val := by
  ext i b
  simp [arrow, changeBasis, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

lemma agrees_change (g u) (R : Dynkin) (w : Leaf → ℚ) :
    agrees (changeBasis g u R) w ↔ agrees R (inputChange u w) := by
  have hg : Function.Injective (fun v => g.val *ᵥ v) :=
    Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit
  have e (j : Fin 3) :
      send (changeBasis g u R) w j = g.val *ᵥ send R (inputChange u w) j := by
    simp only [send, arrow_change, inputChange, ← Matrix.mulVec_mulVec]
  simp only [agrees, e, hg.eq_iff]

lemma dyn_invariant : invariant dynSet := by
  intro g u R
  apply not_iff_not.mp
  rw [dyn_nonmem, dyn_nonmem]
  constructor
  · intro h w hw
    have hz := h _ ((agrees_change g u R w).mp hw)
    rw [← input_inverse u w, hz, input_zero]
  · intro h w hw
    have e := input_inverse u⁻¹ w
    simp only [inv_inv] at e
    have hz := h _ ((agrees_change g u R _).mpr (e.symm ▸ hw))
    rw [← e, hz, input_zero]

lemma dynA_mem : dynA ∈ dynSet := by
  by_contra h
  let w : Leaf → ℚ := fun j => if j.2 = 0 then 1 else 0
  have hw : agrees dynA w := by
    constructor <;> funext i <;> fin_cases i <;>
      norm_num [send, arrow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dynA, w]
  have hn := (dyn_nonmem dynA).mp h w hw
  have e := congrFun hn (0,0)
  norm_num [w] at e

lemma dynB_nonmem : dynB ∉ dynSet := by
  apply (dyn_nonmem dynB).mpr
  rintro w ⟨h1,h2⟩
  have h10 := congrFun h1 0
  have h11 := congrFun h1 1
  have h12 := congrFun h1 2
  have h20 := congrFun h2 0
  have h21 := congrFun h2 1
  have h22 := congrFun h2 2
  norm_num [send, arrow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dynB, dynA,
    show (2 : Fin 3).val ≠ 0 by decide] at h10 h11 h12 h20 h21 h22
  simp (disch := decide) [show (2 : Fin 3) ≠ 0 by decide] at h12 h22
  funext ⟨j,b⟩
  fin_cases j <;> fin_cases b
  · exact h20
  · exact h11
  · exact h10.symm.trans h20
  · exact h12.symm
  · exact h21.symm.trans h11
  · exact h22.symm

def center (v : Fin 3 → ℚ) : Ax → ℚ := Sum.elim (fun _ => 0) v
def leaf (j : Leaf) : Ax → ℚ := Sum.elim (fun k => if k = j then 1 else 0) (fun _ => 0)
def basis3 (i : Fin 3) : Fin 3 → ℚ := fun k => if k = i then 1 else 0

lemma path_col_leaf (X Y : Finset (Vertex 3)) (hy : none ∈ Y) (R : Dynkin) (j : Leaf) :
    (pathMatrix X Y R).col (.inl j) =
      if some j.1 ∈ X then (if some j.1 ∈ Y then leaf j else 0) + center (R.col j) else 0 := by
  funext i
  rcases i with l | k
  · by_cases he : l = j
    · subst l
      by_cases hx : some j.1 ∈ X <;> by_cases h : some j.1 ∈ Y <;>
        simp [pathMatrix, Matrix.col, vertex, pathEntry, hx, h, leaf, center]
    · by_cases hx : some j.1 ∈ X <;> by_cases h : some j.1 ∈ Y <;>
        simp [pathMatrix, Matrix.col, vertex, pathEntry, hx, h, he, leaf, center]
  · by_cases hx : some j.1 ∈ X <;> by_cases h : some j.1 ∈ Y <;>
      simp [pathMatrix, Matrix.col, vertex, pathEntry, hx, h, hy, leaf, center]

lemma path_col_center (X Y : Finset (Vertex 3)) (hy : none ∈ Y) (R : Dynkin) (j : Fin 3) :
    (pathMatrix X Y R).col (.inr j) = if none ∈ X then center (basis3 j) else 0 := by
  funext i
  cases i <;> by_cases h : none ∈ X <;>
    simp [pathMatrix, Matrix.col, vertex, pathEntry, h, hy, center, basis3]

lemma center_all {V : Submodule ℚ (Ax → ℚ)}
    (h : ∀ i, center (basis3 i) ∈ V) (v : Fin 3 → ℚ) : center v ∈ V := by
  have e : center v = ∑ i : Fin 3, v i • center (basis3 i) := by
    funext i
    rcases i with j | i
    · simp [center]
    · fin_cases i <;> norm_num [center, basis3, Fin.sum_univ_three]
  rw [e]
  exact Submodule.sum_mem V (fun i _ => V.smul_mem _ (h i))

abbrev spanCols (M : Matrix Ax Ax ℚ) := Submodule.span ℚ (Set.range M.col)

lemma center_of_pivot {X Y : Finset (Vertex 3)} (hx : none ∈ X) (hy : none ∈ Y)
    (v : Fin 3 → ℚ) : center v ∈ spanCols (pathMatrix X Y dynA) := by
  apply center_all _ v
  intro i
  have h := Submodule.subset_span (R := ℚ) (Set.mem_range_self (.inr i :
    Ax) : (pathMatrix X Y dynA).col (.inr i) ∈ Set.range (pathMatrix X Y dynA).col)
  rwa [path_col_center X Y hy, if_pos hx] at h

lemma center_of_leaf {X Y : Finset (Vertex 3)} (hy : none ∈ Y)
    {j : Fin 3} (hx : some j ∈ X) (hn : some j ∉ Y) (b : Fin 2) :
    center (dynA.col (j,b)) ∈ spanCols (pathMatrix X Y dynA) := by
  have h := Submodule.subset_span (R := ℚ) (Set.mem_range_self (.inl (j,b) :
    Ax) : (pathMatrix X Y dynA).col (.inl (j,b)) ∈ Set.range (pathMatrix X Y dynA).col)
  simpa [path_col_leaf X Y hy, hx, hn] using h

lemma A20 : dynA.col (2,0) = basis3 0 := by
  funext i
  fin_cases i <;> norm_num [dynA, basis3, Matrix.col]

lemma A21 : dynA.col (2,1) = basis3 1 + basis3 2 := by
  funext i
  fin_cases i <;> norm_num [dynA, basis3, Matrix.col] <;> decide

lemma A01 : dynA.col (0,1) = basis3 1 := by
  funext i
  fin_cases i <;> norm_num [dynA, basis3, Matrix.col]

lemma A11 : dynA.col (1,1) = basis3 2 := by
  funext i
  fin_cases i <;> norm_num [dynA, basis3, Matrix.col] <;> decide

lemma center_sub (v w : Fin 3 → ℚ) : center v - center w = center (v - w) := by
  funext i
  cases i <;> simp [center]

lemma center_split {X Y : Finset (Vertex 3)} (hy : none ∈ Y)
    (h2x : some 2 ∈ X) (h2y : some 2 ∉ Y)
    {j : Fin 3} (hj : j ≠ 2) (hjx : some j ∈ X) (hjy : some j ∉ Y)
    (v : Fin 3 → ℚ) : center v ∈ spanCols (pathMatrix X Y dynA) := by
  let V := spanCols (pathMatrix X Y dynA)
  have h0 := center_of_leaf hy h2x h2y 0
  have h1 := center_of_leaf hy h2x h2y 1
  have he := center_of_leaf hy hjx hjy 1
  rw [A20] at h0
  rw [A21] at h1
  have e : center (basis3 1) ∈ V ∧ center (basis3 2) ∈ V := by
    fin_cases j
    · change center (dynA.col (0,1)) ∈ V at he
      rw [A01] at he
      refine ⟨he, ?_⟩
      have h := V.sub_mem h1 he
      rwa [center_sub, add_sub_cancel_left] at h
    · change center (dynA.col (1,1)) ∈ V at he
      rw [A11] at he
      refine ⟨?_, he⟩
      have h := V.sub_mem h1 he
      rwa [center_sub, add_sub_cancel_right] at h
    · exact (hj rfl).elim
  apply center_all _ v
  intro i
  fin_cases i
  · exact h0
  · exact e.1
  · exact e.2

def centerLinear : (Ax → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := v (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def align (D : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) : (Ax → ℚ) →ₗ[ℚ] (Ax → ℚ) where
  toFun v := Sum.elim (fun j => v (.inl j))
    (fun i => D (centerLinear v) i +
      ∑ j : Leaf, v (.inl j) * (dynB i j - D (dynA.col j) i))
  map_add' v w := by
    funext i
    cases i with
    | inl j => rfl
    | inr i =>
      simp [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
  map_smul' a v := by
    funext i
    cases i with
    | inl j => rfl
    | inr i =>
      simp [map_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

lemma align_center (D : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (v : Fin 3 → ℚ) :
    align D (center v) = center (D v) := by
  funext i
  have e : centerLinear (center v) = v := rfl
  cases i with
  | inl j => rfl
  | inr i =>
    change D (centerLinear (center v)) i + (∑ j : Leaf, 0 * _) = D v i
    simp [e]

lemma align_pivot (D : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (j : Leaf) :
    align D (leaf j + center (dynA.col j)) = leaf j + center (dynB.col j) := by
  funext i
  cases i with
  | inl l => rfl
  | inr k =>
    have e : centerLinear (leaf j + center (dynA.col j)) = dynA.col j := by
      funext i
      simp [centerLinear, leaf, center]
    have ep (l : Leaf) : (leaf j + center (dynA.col j)) (.inl l) =
        if l = j then 1 else 0 := by simp [leaf, center]
    change D (centerLinear (leaf j + center (dynA.col j))) k +
      (∑ l : Leaf, (leaf j + center (dynA.col j)) (.inl l) * (dynB k l - D (dynA.col l) k)) =
        0 + dynB k j
    simp only [e, ep, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]
    ring

def repair : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![0, v 0, v 1]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' a v := by
    funext i
    fin_cases i <;> simp

lemma repair_col (b : Fin 2) : repair (dynA.col (2,b)) = dynB.col (2,b) := by
  funext i
  fin_cases b <;> fin_cases i <;> norm_num [repair, dynA, dynB, Matrix.col]

lemma shared_col (j : Leaf) (h : j.1 ≠ 2) : dynA.col j = dynB.col j := by
  rcases j with ⟨j,b⟩
  funext i
  fin_cases j <;> fin_cases b <;> fin_cases i <;>
    norm_num [dynA, dynB, Matrix.col] at h ⊢ <;> exact (h rfl).elim

lemma rank_le_of_columns (A B : Matrix Ax Ax ℚ)
    (D : (Ax → ℚ) →ₗ[ℚ] (Ax → ℚ)) (h : ∀ j, B.col j ∈ (spanCols A).map D) :
    B.rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (Submodule.finrank_map_le D (spanCols A))
  rintro _ ⟨j,rfl⟩
  exact h j

lemma dyn_rank (X Y : Finset (Vertex 3)) :
    (pathMatrix X Y dynB).rank ≤ (pathMatrix X Y dynA).rank := by
  classical
  by_cases hy : none ∈ Y
  swap
  · have e : pathMatrix X Y dynB = pathMatrix X Y dynA := by
      ext i j
      cases i <;> cases j <;> simp [pathMatrix, vertex, pathEntry, hy]
    rw [e]
  let active : Fin 3 → Prop := fun i => some i ∈ X ∧ some i ∉ Y
  let sole : Prop := none ∉ X ∧ active 2 ∧ ∀ i, active i → i = 2
  let D : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) := if sole then repair else LinearMap.id
  let V := spanCols (pathMatrix X Y dynA)
  have colA (j : Ax) : (pathMatrix X Y dynA).col j ∈ V :=
    Submodule.subset_span (Set.mem_range_self j)
  have hmap (v : Ax → ℚ) (h : v ∈ V) : align D v ∈ V.map (align D) :=
    Submodule.mem_map.mpr ⟨v,h,rfl⟩
  apply rank_le_of_columns _ _ (align D)
  rintro (j | i)
  · rw [path_col_leaf X Y hy]
    by_cases hx : some j.1 ∈ X
    swap
    · rw [if_neg hx]
      exact Submodule.zero_mem _
    rw [if_pos hx]
    by_cases hj : some j.1 ∈ Y
    · rw [if_pos hj, ← align_pivot D]
      apply hmap
      simpa [path_col_leaf X Y hy, hx, hj] using colA (.inl j)
    rw [if_neg hj, zero_add]
    have hact : active j.1 := ⟨hx,hj⟩
    by_cases hs : sole
    · have he := hs.2.2 j.1 hact
      have ec : D (dynA.col j) = dynB.col j := by
        rcases j with ⟨j,b⟩
        change j = 2 at he
        subst j
        simpa [D, hs] using repair_col b
      rw [← ec, ← align_center]
      apply hmap
      exact center_of_leaf hy hx hj j.2
    have hD : D = LinearMap.id := if_neg hs
    have aux (v : Fin 3 → ℚ) (hv : center v ∈ V) :
        center v ∈ V.map (align D) := by
      simpa [align_center, hD] using hmap (center v) hv
    apply aux
    by_cases htwo : j.1 = 2
    swap
    · rw [← shared_col j htwo]
      exact center_of_leaf hy hx hj j.2
    by_cases hxc : none ∈ X
    · exact center_of_pivot hxc hy _
    have h2 : active 2 := htwo ▸ hact
    have e : ∃ l, active l ∧ l ≠ 2 := by
      by_contra e
      push Not at e
      exact hs ⟨hxc,h2,e⟩
    obtain ⟨l,hl,hl2⟩ := e
    exact center_split hy h2.1 h2.2 hl2 hl.1 hl.2 _
  · rw [path_col_center X Y hy]
    by_cases hx : none ∈ X
    swap
    · rw [if_neg hx]
      exact Submodule.zero_mem _
    rw [if_pos hx]
    have hs : ¬ sole := fun h => h.1 hx
    have h := hmap _ (colA (.inr i))
    simpa [path_col_center X Y hy, hx, align_center, D, hs] using h

lemma finite_type_answer :
    ∃ S : Set Dynkin, algebraic S ∧ invariant S ∧
      ∃ A ∈ S, ∃ B ∉ S, ∀ X Y k, 0 < k →
        (A ∈ rankLocus X Y k → B ∈ rankLocus X Y k) :=
  ⟨dynSet, dyn_algebraic, dyn_invariant, dynA, dynA_mem, dynB, dynB_nonmem,
    fun X Y _ _ h => lt_of_le_of_lt (dyn_rank X Y) h⟩

end
end OMA.P_mo_44807_c3

open OMA.S_mo_44807_c3 Matrix MvPolynomial Complex
namespace OMA.P_mo_44807_c3
noncomputable section

abbrev FourAx := Axis 4 1 2

def crossCodes : Fin 4 → Fin 5 := ![1,2,3,4]

def bracket (j k : Fin 4) : MvPolynomial (Coord 4 1 2) ℂ :=
  X (0,(j,0)) * X (1,(k,0)) - X (1,(j,0)) * X (0,(k,0))

def ratioEquation : MvPolynomial (Coord 4 1 2) ℂ :=
  bracket 0 3 * bracket 1 2 - C I * bracket 0 2 * bracket 1 3

lemma ratio_inside (g s) :
    value ratioEquation (fourAction g s (template crossCodes I)) = 0 := by
  simp [value, ratioEquation, bracket, fourAction, Matrix.mul_apply, Fin.sum_univ_two,
    template, crossCodes, palette]
  ring

lemma ratio_outside : template crossCodes (-I) ∉ piece crossCodes ({I} : Set ℂ) := by
  intro h
  have e := h ratioEquation (fun t ht g s => by
    have he : t = I := ht
    subst t
    exact ratio_inside g s)
  simp [value, ratioEquation, bracket, template, crossCodes, palette] at e

def conjVec (ι : Type) : (ι → ℂ) ≃ₛₗ[starRingEnd ℂ] (ι → ℂ) where
  toFun v i := star (v i)
  invFun v i := star (v i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' v w := by funext i; simp
  map_smul' c v := by funext i; simp

lemma rank_conj (M : Matrix FourAx FourAx ℂ) :
    ((starRingEnd ℂ).mapMatrix M).rank = M.rank := by
  let e := (conjVec FourAx).ofSubmodules
    (Submodule.span ℂ (Set.range M.col))
    (Submodule.span ℂ (Set.range ((starRingEnd ℂ).mapMatrix M).col))
    (by
      rw [Submodule.map_span]
      congr 1
      ext v
      constructor
      · rintro ⟨_, ⟨j,rfl⟩, rfl⟩
        exact ⟨j,rfl⟩
      · rintro ⟨j,rfl⟩
        exact ⟨_, ⟨j,rfl⟩, rfl⟩)
  have he := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
    (show Function.Bijective (star : ℂ → ℂ) from star_involutive.bijective)
    (fun c v => e.map_smulₛₗ c v)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  simpa only [Cardinal.toNat_lift, Module.finrank] using (congrArg Cardinal.toNat he).symm

lemma conjugate_entries (i j : FourAx) :
    star (pathEntry (template crossCodes I) i j) =
      pathEntry (template crossCodes (-I)) i j := by
  cases i <;> cases j <;> simp [pathEntry, apply_ite]
  case inr.inl i j =>
    obtain ⟨j,b⟩ := j
    fin_cases i <;> fin_cases j <;> simp [template, crossCodes, palette]

lemma cross_tests (X Y : Finset (Vertex 4)) (k : ℕ) :
    template crossCodes I ∈ rankLocus X Y k ↔ template crossCodes (-I) ∈ rankLocus X Y k := by
  have e : (starRingEnd ℂ).mapMatrix (pathMatrix X Y (template crossCodes I)) =
      pathMatrix X Y (template crossCodes (-I)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pathMatrix, Matrix.of_apply]
    split_ifs
    · exact conjugate_entries i j
    · exact map_zero _
  change (pathMatrix X Y (template crossCodes I)).rank < k ↔
    (pathMatrix X Y (template crossCodes (-I))).rank < k
  rw [← e, rank_conj]

end
end OMA.P_mo_44807_c3

open OMA.S_mo_44807_c3 Matrix MvPolynomial
namespace OMA.P_mo_44807_c3
noncomputable section
variable {F : Type*} [Field F]

def variableMatrix (x : Parameters → F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => x (.inl (i,j))

def guard : MvPolynomial Parameters F :=
  (X (.inl (0,0)) * X (.inl (1,1)) - X (.inl (1,0)) * X (.inl (0,1))) *
    ∏ j : Fin 4, X (.inr j)

lemma eval_guard (x : Parameters → F) :
    MvPolynomial.eval x guard = (variableMatrix x).det * ∏ j : Fin 4, x (.inr j) := by
  simp [guard, variableMatrix, Matrix.det_fin_two, map_prod, mul_comm]

lemma guard_ne : (guard : MvPolynomial Parameters F) ≠ 0 := by
  intro h
  let x : Parameters → F := Sum.elim (fun a => if a.1 = a.2 then 1 else 0) (fun _ => 1)
  have e := congrArg (MvPolynomial.eval x) h
  rw [eval_guard, map_zero] at e
  simp [x, variableMatrix, Matrix.det_fin_two] at e

lemma eval_substitution (c : Fin 4 → Fin 5) (t : F)
    (p : MvPolynomial (Coord 4 1 2) F) (x : Parameters → F) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (substitution c t) p) =
      value p (Matrix.of fun i j =>
        (variableMatrix x * template c t) i j * x (.inr j.1)) := by
  change MvPolynomial.eval x (MvPolynomial.eval₂ C (substitution c t) p) = _
  rw [← MvPolynomial.eval_assoc]
  apply congrArg (fun f => MvPolynomial.eval f p)
  funext a
  simp [substitution, Function.comp_apply, variableMatrix, template, Matrix.mul_apply,
    Fin.sum_univ_two]

lemma units_substitution (c : Fin 4 → Fin 5) (t : F)
    (p : MvPolynomial (Coord 4 1 2) F) (g : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (s : Fin 4 → Fˣ) :
    MvPolynomial.eval (Sum.elim (fun a => g.val a.1 a.2) (fun j => (s j).val))
      (MvPolynomial.bind₁ (substitution c t) p) =
        value p (fourAction g s (template c t)) := by
  rw [eval_substitution]
  rfl

lemma vanishing_iff_substitution [Infinite F] (c : Fin 4 → Fin 5) (t : F)
    (p : MvPolynomial (Coord 4 1 2) F) :
    (∀ g s, value p (fourAction g s (template c t)) = 0) ↔
      MvPolynomial.bind₁ (substitution c t) p = 0 := by
  constructor
  · intro h
    have e : MvPolynomial.bind₁ (substitution c t) p * guard = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases hx : MvPolynomial.eval x (guard : MvPolynomial Parameters F) = 0
      · rw [hx, mul_zero]
      · have hg := hx
        rw [eval_guard] at hg
        have hd : (variableMatrix x).det ≠ 0 := fun he => hg (by simp [he])
        have hs (j : Fin 4) : x (.inr j) ≠ 0 := fun he =>
          hg (by rw [Finset.prod_eq_zero (Finset.mem_univ j) he, mul_zero])
        let g := Matrix.nonsingInvUnit (variableMatrix x) (isUnit_iff_ne_zero.mpr hd)
        let s (j : Fin 4) := Units.mk0 (x (.inr j)) (hs j)
        rw [eval_substitution]
        change value p (fourAction g s (template c t)) * _ = _
        rw [h, zero_mul]
    exact (mul_eq_zero.mp e).resolve_right guard_ne
  · intro e g s
    rw [← units_substitution, e, map_zero]

lemma piece_symbolic [Infinite F] (c : Fin 4 → Fin 5) (U : Set F) :
    piece c U = symbolicPiece c U := by
  unfold piece symbolicPiece
  congr 1
  ext p
  exact forall_congr' (fun t => imp_congr_right (fun _ => vanishing_iff_substitution c t p))

lemma singleton_algebraic (M : Four F) : algebraic ({M} : Set (Four F)) := by
  refine ⟨Set.range (fun a : Coord 4 1 2 => X a - C (M a.1 a.2)), ?_⟩
  ext R
  change R = M ↔ ∀ p ∈ Set.range _, value p R = 0
  simp only [Set.forall_mem_range, value, map_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun h a => h ▸ rfl, fun h => Matrix.ext (fun i j => h (i,j))⟩

end
end OMA.P_mo_44807_c3
namespace OMA.P_mo_44807_c3
open OMA.S_mo_44807_c3

lemma finite_algebraic {F : Type*} [Field F] [Finite F] (S : Set (Four F)) : algebraic S := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have he : S = ⋃ M : S, {M.val} := by
    ext R
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨⟨R,h⟩,rfl⟩, fun ⟨M,h⟩ => h.symm ▸ M.property⟩
  rw [he]
  exact algebraic_iUnion (fun M : S => ({(M : Four F)} : Set (Four F)))
    (fun (M : S) => singleton_algebraic (M : Four F))

lemma piece_finite {F : Type*} [Field F] [Finite F] (c : Fin 4 → Fin 5) (U : Set F) :
    piece c U = orbitFamily c U := by
  ext R
  constructor
  · intro hR
    obtain ⟨P,hP⟩ := finite_algebraic (orbitFamily c U)
    rw [hP]
    intro p hp
    apply hR
    intro t ht g s
    have e : fourAction g s (template c t) ∈ orbitFamily c U := ⟨t,ht,g,s,rfl⟩
    rw [hP] at e
    exact e p hp
  · rintro ⟨t,ht,g,s,rfl⟩ p hp
    exact hp t ht g s

lemma tame_obstruction :
    ∃ S : Set (Four ℂ), algebraic S ∧ fourInvariant S ∧
      ∃ A ∈ S, ∃ B ∉ S, ∀ X Y k, 0 < k →
        (A ∈ rankLocus X Y k ↔ B ∈ rankLocus X Y k) := by
  let U : Set ℂ := {Complex.I}
  refine ⟨piece crossCodes U, ⟨_,rfl⟩, piece_invariant crossCodes U,
    template crossCodes Complex.I, template_mem_piece crossCodes (Set.mem_singleton _),
    template crossCodes (-Complex.I), ratio_outside, fun X Y k _ => cross_tests X Y k⟩

end OMA.P_mo_44807_c3

open OMA.P_mo_44807_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_44807_c3.main :=
  ⟨finite_type_answer, fun _ _ S => classify S, fun _ _ _ => piece_symbolic,
    fun _ _ _ => piece_finite, tame_obstruction⟩
