import OMAStatements.S_mo_120030_c3
/-!
The tensor-word coefficient and pairing calculations use mo-120030-c2.
The quotient represents symmetric multilinear maps, and the integral
representation S n k is equivariantly isomorphic to its dual if and only
if n ≤ 1 or k = 0.
-/
open Finset hiding diag
open OMA.S_mo_120030_c3
namespace OMA.P_mo_120030_c3

lemma expand_apply {n k} (c : Word n k → ℤ) (v : Fin k → V n) : expand c v = ∑ w, c w * ∏ i, v i (w i) := by
  simp [expand]
lemma expand_basis {n k} (c : Word n k → ℤ) (w : Word n k) : expand c (basis ∘ w) = c w := by
  classical
  rw [expand_apply, sum_eq_single w]
  · simp [basis]
  · intro u _ huw
    have ⟨i, hi⟩ : ∃ i, w i ≠ u i := by
      by_contra! h
      exact huw (funext h).symm
    have hz : (∏ j : Fin k, (basis ∘ w) j (u j)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [basis, hi])
    rw [hz, mul_zero]
  · simp
lemma expand_repr {n k} (F : T n k) : expand (fun w => F (basis ∘ w)) = F := by
  classical
  apply MultilinearMap.ext
  intro v
  rw [expand_apply]
  conv_rhs => rw [show v = fun i => ∑ j : Fin n, v i j • basis j from by
    funext i l
    simp [basis, Finset.sum_apply, zsmul_eq_mul, mul_ite, sum_ite_eq']]
  rw [F.map_sum]
  apply sum_congr rfl
  intro w _
  rw [F.map_smul_univ]
  exact mul_comm _ _
lemma onto {n k} : Function.Surjective (@wt n k) := by
  intro a
  obtain ⟨w, _, h⟩ := mem_image.1 a.2
  exact ⟨w, Subtype.ext h⟩
lemma perm_weight {n k} (w : Word n k) (e : Equiv.Perm (Fin k)) : wt (w ∘ e) = wt w := by
  apply Subtype.ext
  funext j
  change (univ.filter (fun i => w (e i) = j)).card = (univ.filter (fun i => w i = j)).card
  apply card_bij (fun i _ => e i)
  · simp
  · intro a _ b _ h
    exact e.injective h
  · intro b hb
    exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩
lemma weight_perm {n k} (u w : Word n k) (h : wt u = wt w) : ∃ e : Equiv.Perm (Fin k), u = w ∘ e := by
  classical
  have hc (j : Fin n) : Fintype.card {i // u i = j} = Fintype.card {i // w i = j} := by
    simpa [wt, weight, Fintype.card_subtype] using congrArg (fun a : A n k => a.1 j) h
  let E (j : Fin n) := Fintype.equivOfCardEq (hc j)
  let e : Fin k ≃ Fin k := (Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv w))
  exact ⟨e, funext fun i => ((E (u i) ⟨i, rfl⟩).2).symm⟩
lemma symm_coeff {n k} (c : Word n k → ℤ) : Symm (expand c) ↔ ∃ d : A n k → ℤ, ∀ w, c w = d (wt w) := by
  classical
  constructor
  · intro h
    choose r hr using @onto n k
    refine ⟨fun a => c (r a), fun w => ?_⟩
    obtain ⟨e, he⟩ := weight_perm w (r (wt w)) (hr (wt w)).symm
    have H := h e (basis ∘ r (wt w))
    change expand c (basis ∘ (r (wt w) ∘ e)) = _ at H
    rw [← he, expand_basis, expand_basis] at H
    exact H
  · rintro ⟨d, hd⟩ e v
    simp only [expand_apply]
    apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin n)))
    intro w
    change c w * (∏ i, v (e i) (w i)) = c (w ∘ e.symm) * (∏ i, v i (w (e.symm i)))
    rw [hd w, hd (w ∘ e.symm), perm_weight]
    congr 1
    exact Fintype.prod_equiv e _ _ (by simp)
lemma fiber_diag {n k} (c : Word n k → ℤ) (x : V n) : expand c (fun _ => x) = ∑ a : A n k, fiberSum c a * ∏ j, x j ^ a.1 j := by
  classical
  rw [expand_apply, ← sum_fiberwise univ wt]
  apply sum_congr rfl
  intro a _
  rw [fiberSum, sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [← (mem_filter.1 hw).2]
  congr 1
  rw [← prod_fiberwise univ w]
  apply prod_congr rfl
  intro j _
  rw [prod_congr rfl (fun i hi => congrArg x (mem_filter.1 hi).2)]
  simp [wt, weight]
lemma fiber_const {n k} (d : A n k → ℤ) (a : A n k) : fiberSum (fun w => d (wt w)) a = ((fiber a).card : ℤ) * d a := by
  classical
  calc
    _ = ∑ _w ∈ fiber a, d a := sum_congr rfl (fun w hw => congrArg d (mem_filter.1 hw).2)
    _ = _ := by simp

noncomputable section
variable {n k : ℕ}
def act (g : AutV n) : S n k →ₗ[ℤ] S n k where
  toFun F := ⟨subst g⁻¹ F.val, fun e v => F.property e (fun i => g⁻¹ (v i))⟩
  map_add' _ _ := by apply Subtype.ext; apply MultilinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply MultilinearMap.ext; intro; rfl

def rep (n k : ℕ) : Representation ℤ (AutV n) (S n k) where
  toFun := act
  map_one' := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply MultilinearMap.ext
    intro v
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply MultilinearMap.ext
    intro v
    rfl

lemma entry (g : AutV n) (i j : Fin n) : tr g (basis i) j = g (basis j) i := by
  change dotProduct (basis i) (g (LinearMap.single ℤ (fun _ : Fin n => ℤ) j 1)) = _
  have h : LinearMap.single ℤ (fun _ : Fin n => ℤ) j 1 = basis j := by
    ext l
    simp [basis, Pi.single_apply, eq_comm]
  rw [h]
  simp [dotProduct, basis, ite_mul]

lemma coords (F : S n k) : ∃ d : Forms n k, ∀ w, coeff F.val w = d (wt w) :=
  (symm_coeff (coeff F.val)).mp (by rw [show expand (coeff F.val) = F.val from expand_repr _]; exact F.property)

def coordEquiv (n k : ℕ) : S n k ≃ₗ[ℤ] Forms n k := by
  let r := fun a : A n k => Classical.choose (onto a)
  have hr (a : A n k) : wt (r a) = a := Classical.choose_spec (onto a)
  let f : S n k →ₗ[ℤ] Forms n k :=
    { toFun := fun F a => coeff F.val (r a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro F G h
    obtain ⟨d, hd⟩ := coords F
    obtain ⟨b, hb⟩ := coords G
    have eq (a : A n k) : d a = b a := by
      have H : coeff F.val (r a) = coeff G.val (r a) := congrFun h a
      rwa [hd, hb, hr] at H
    apply Subtype.ext
    calc
      F.val = expand (coeff F.val) := (expand_repr _).symm
      _ = expand (coeff G.val) := by congr 1; funext w; rw [hd, hb, eq]
      _ = G.val := expand_repr _
  · intro d
    refine ⟨⟨expand (fun w => d (wt w)), (symm_coeff _).2 ⟨d, fun _ => rfl⟩⟩, ?_⟩
    funext a
    change expand (fun w => d (wt w)) (basis ∘ r a) = d a
    rw [expand_basis, hr]

lemma coord_eq (F : S n k) (w : Word n k) :
    coordEquiv n k F (wt w) = coeff F.val w := by
  change coeff F.val (Classical.choose (onto (wt w))) = _
  obtain ⟨d, hd⟩ := coords F
  rw [hd, hd, Classical.choose_spec (onto (wt w))]

def pairing (n k : ℕ) : Forms n k ≃ₗ[ℤ] Module.Dual ℤ (S n k) :=
  (dotProductEquiv ℤ (A n k)).trans (coordEquiv n k).dualMap

lemma pair_sum (c : Word n k → ℤ) (F : S n k) :
    pairing n k (fiberSum c) F = ∑ w, c w * coeff F.val w := by
  change (∑ a, fiberSum c a * coordEquiv n k F a) = _
  rw [← sum_fiberwise univ wt (fun w => c w * coeff F.val w)]
  apply sum_congr rfl
  intro a _
  rw [fiberSum, sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [← (mem_filter.1 hw).2, coord_eq]

lemma transform (g : AutV n) (H : T n k) :
    pairing n k (fiberSum (coeff (subst (tr g) H))) =
      (rep n k).dual g (pairing n k (fiberSum (coeff H))) := by
  apply LinearMap.ext
  intro F
  change _ = pairing n k (fiberSum (coeff H)) (rep n k g⁻¹ F)
  rw [pair_sum, pair_sum]
  have ex (M : T n k) (v : Fin k → V n) :
      M v = ∑ w, coeff M w * ∏ i, v i (w i) := by
    rw [← expand_apply]
    exact congrArg (fun L : T n k => L v) (expand_repr M).symm
  change (∑ w, H (fun i => tr g (basis (w i))) * coeff F.val w) =
    ∑ w, coeff H w * F.val (fun i => (g⁻¹)⁻¹ (basis (w i)))
  simp only [inv_inv, ex H, ex F.val, sum_mul, mul_sum, entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro u _
  ring

lemma diag_eq (F : S n k) (a : A n k) :
    diag F a = ((fiber a).card : ℤ) * coordEquiv n k F a := by
  unfold diag
  rw [show coeff F.val = fun w => coordEquiv n k F (wt w) from
    funext fun w => (coord_eq F w).symm, fiber_const]


open scoped TensorProduct

theorem symGen_perm {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : Equiv.Perm (Fin k)) (x : Fin k → M) :
    symGen k M (x ∘ e) = symGen k M x := by
  change (symRel k M).mkQ (PiTensorProduct.tprod ℤ (x ∘ e)) =
    (symRel k M).mkQ (PiTensorProduct.tprod ℤ x)
  rw [← sub_eq_zero, ← map_sub]
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨e, x, rfl⟩

theorem quot_ext {k : ℕ} {M W : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup W] [Module ℤ W] {L K : SymQuot k M →ₗ[ℤ] W}
    (h : ∀ x, L (symGen k M x) = K (symGen k M x)) : L = K := by
  have e : L.comp (symRel k M).mkQ = K.comp (symRel k M).mkQ :=
    PiTensorProduct.ext (MultilinearMap.ext h)
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (symRel k M).mkQ_surjective z
  exact LinearMap.congr_fun e x

theorem universal (k : ℕ) (M : Type*) [AddCommGroup M] [Module ℤ M]
    (W : Type*) [AddCommGroup W] [Module ℤ W]
    (F : MultilinearMap ℤ (fun _ : Fin k => M) W) :
    (∀ (e : Equiv.Perm (Fin k)) x, F (x ∘ e) = F x) ↔
      ∃! L : SymQuot k M →ₗ[ℤ] W, ∀ x, L (symGen k M x) = F x := by
  constructor
  · intro h
    have hker : symRel k M ≤ LinearMap.ker (PiTensorProduct.lift F) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, x, rfl⟩
      simp [h]
    let L := (symRel k M).liftQ (PiTensorProduct.lift F) hker
    have hL (x : Fin k → M) : L (symGen k M x) = F x := by
      change (symRel k M).liftQ (PiTensorProduct.lift F) hker
        (Submodule.Quotient.mk (PiTensorProduct.tprod ℤ x)) = F x
      rw [Submodule.liftQ_apply, PiTensorProduct.lift.tprod]
    exact ⟨L, hL, fun K hK => quot_ext (fun x => (hK x).trans (hL x).symm)⟩
  · rintro ⟨L, hL, _⟩ e x
    rw [← hL, symGen_perm, hL]

lemma multilinear_basis_ext {W : Type*} [AddCommGroup W] [Module ℤ W]
    {F G : MultilinearMap ℤ (fun _ : Fin k => V n) W}
    (h : ∀ w : Word n k, F (basis ∘ w) = G (basis ∘ w)) : F = G := by
  classical
  apply MultilinearMap.ext
  intro x
  rw [show x = fun i => ∑ j : Fin n, x i j • basis j from by
    funext i l
    simp [basis, Finset.sum_apply, zsmul_eq_mul, mul_ite, sum_ite_eq']]
  rw [F.map_sum, G.map_sum]
  apply sum_congr rfl
  intro w _
  rw [F.map_smul_univ, G.map_smul_univ]
  exact congrArg _ (h w)

def evaluateSlots (n k : ℕ) :
    MultilinearMap ℤ (fun _ : Fin k => V n) (Module.Dual ℤ (S n k)) where
  toFun x :=
    { toFun := fun F => F.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_update_add' x i a b := by
    apply LinearMap.ext
    intro F
    exact F.val.map_update_add x i a b
  map_update_smul' x i r a := by
    apply LinearMap.ext
    intro F
    exact F.val.map_update_smul x i r a

def formSlots (n k : ℕ) :
    MultilinearMap ℤ (fun _ : Fin k => V n) (Forms n k) :=
  (pairing n k).symm.toLinearMap.compMultilinearMap (evaluateSlots n k)

lemma formSlots_basis (w : Word n k) :
    formSlots n k (basis ∘ w) = Pi.single (wt w) 1 := by
  apply (pairing n k).injective
  apply LinearMap.ext
  intro F
  change pairing n k ((pairing n k).symm (evaluateSlots n k (basis ∘ w))) F =
    pairing n k (Pi.single (wt w) 1) F
  rw [LinearEquiv.apply_symm_apply]
  change coeff F.val w = ∑ a, (Pi.single (wt w) 1 : Forms n k) a * coordEquiv n k F a
  simp [Pi.single_apply, ite_mul, coord_eq]

theorem coordinateQuotient (n k : ℕ) :
    ∃ C : SymQuot k (V n) ≃ₗ[ℤ] Forms n k,
      ∀ x, C (symGen k (V n) x) = formSlots n k x := by
  classical
  have hs (e : Equiv.Perm (Fin k)) (x : Fin k → V n) :
      formSlots n k (x ∘ e) = formSlots n k x := by
    apply congrArg (pairing n k).symm
    apply LinearMap.ext
    intro F
    exact F.property e x
  obtain ⟨q, hq, _⟩ := (universal k (V n) (Forms n k) (formSlots n k)).mp hs
  choose r hr using @onto n k
  let L : Forms n k →ₗ[ℤ] SymQuot k (V n) :=
    (Pi.basisFun ℤ (A n k)).constr ℤ (fun a => symGen k (V n) (basis ∘ r a))
  have hL (a : A n k) :
      L (Pi.single a 1) = symGen k (V n) (basis ∘ r a) := by
    simpa [L] using (Pi.basisFun ℤ (A n k)).constr_basis ℤ
      (fun a => symGen k (V n) (basis ∘ r a)) a
  have hleft : L.comp q = LinearMap.id := by
    apply quot_ext
    have eq : (L.comp q).compMultilinearMap (symGen k (V n)) = symGen k (V n) := by
      apply multilinear_basis_ext
      intro w
      change L (q (symGen k (V n) (basis ∘ w))) = _
      rw [hq, formSlots_basis, hL]
      obtain ⟨e, he⟩ := weight_perm w (r (wt w)) (hr (wt w)).symm
      conv_rhs => rw [he]
      exact (symGen_perm e (basis ∘ r (wt w))).symm
    exact fun x => MultilinearMap.congr_fun eq x
  have hright : q.comp L = LinearMap.id := by
    apply (Pi.basisFun ℤ (A n k)).ext
    intro a
    rw [Pi.basisFun_apply]
    change q (L (Pi.single a 1)) = (Pi.single a 1 : Forms n k)
    rw [hL, hq, formSlots_basis, hr]
  exact ⟨LinearEquiv.ofLinearMap q L hright hleft, hq⟩

lemma weight_sum (w : Word n k) : ∑ j, weight w j = k := by
  classical
  have H := Fintype.card_congr (Equiv.sigmaFiberEquiv w)
  simpa [Fintype.card_sigma, Fintype.card_subtype, weight] using H

lemma weights_degree (a : Fin n → ℕ) : a ∈ weights n k ↔ ∑ j, a j = k := by
  classical
  constructor
  · rintro ha
    obtain ⟨w, _, rfl⟩ := mem_image.mp ha
    exact weight_sum w
  · intro h
    let e : Fin k ≃ Σ j : Fin n, Fin (a j) :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_sigma] using h.symm)
    let w : Word n k := fun i => (e i).1
    refine mem_image.mpr ⟨w, mem_univ _, funext fun j => ?_⟩
    let f : {i // w i = j} ≃ {s : Σ l : Fin n, Fin (a l) // s.1 = j} :=
      e.subtypeEquiv (fun _ => Iff.rfl)
    let g : {s : Σ l : Fin n, Fin (a l) // s.1 = j} ≃ Fin (a j) :=
      Equiv.sigmaSubtype j
    simpa [Fintype.card_subtype, weight] using Fintype.card_congr (f.trans g)

def asPolynomial (b : Forms n k) : MvPolynomial (Fin n) ℤ :=
  ∑ a : A n k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.val) (b a)

lemma eval_asPolynomial (b : Forms n k) (x : V n) :
    MvPolynomial.eval x (asPolynomial b) = evalForm b x := by
  classical
  rw [asPolynomial, evalForm, map_sum]
  apply sum_congr rfl
  intro a _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  · rfl
  · simp

lemma coeff_asPolynomial (b : Forms n k) (a : A n k) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm a.val) (asPolynomial b) = b a := by
  classical
  simp only [asPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq, Subtype.val_inj]
  simp [sum_ite_eq']

lemma eval_inj (n k : ℕ) : Function.Injective (@evalForm n k) := by
  intro b c h
  have hp : asPolynomial b = asPolynomial c :=
    MvPolynomial.funext fun x => by rw [eval_asPolynomial, eval_asPolynomial, h]
  funext a
  rw [← coeff_asPolynomial b a, ← coeff_asPolynomial c a, hp]

lemma prod_weight (w : Word n k) (z : V n) :
    (∏ i, z (w i)) = ∏ j, z j ^ weight w j := by
  classical
  rw [← prod_fiberwise univ w]
  apply prod_congr rfl
  intro j _
  rw [prod_congr rfl (fun i hi => congrArg z (mem_filter.1 hi).2)]
  simp [weight]

def evalFormLinear (z : V n) : Forms n k →ₗ[ℤ] ℤ where
  toFun b := evalForm b z
  map_add' b c := by
    simp only [evalForm, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r b := by
    simp only [evalForm, Pi.smul_apply, zsmul_eq_mul, mul_sum, mul_assoc, RingHom.id_apply]

lemma eval_formSlots (x : Fin k → V n) (z : V n) :
    evalForm (formSlots n k x) z = ∏ i, ∑ j, x i j * z j := by
  classical
  have eq : (evalFormLinear z).compMultilinearMap (formSlots n k) =
      (MultilinearMap.mkPiAlgebra ℤ (Fin k) ℤ).compLinearMap
        (fun _ => dotProductEquiv ℤ (Fin n) z) := by
    apply multilinear_basis_ext
    intro w
    change evalForm (formSlots n k (basis ∘ w)) z = ∏ i, ∑ j, z j * basis (w i) j
    rw [formSlots_basis]
    simp only [evalForm, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
    simp [basis, mul_ite, prod_weight, wt]
  have h := MultilinearMap.congr_fun eq x
  change evalForm (formSlots n k x) z = ∏ i, ∑ j, z j * x i j at h
  simpa only [mul_comm (z _) (_ : ℤ)] using h

def twoSlots (i j : Fin 2) : T 2 2 :=
  (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
    (fun s => LinearMap.proj (![i, j] s))

lemma twoSlots_apply (i j : Fin 2) (v : Fin 2 → V 2) :
    twoSlots i j v = v 0 i * v 1 j := by
  simp [twoSlots, Fin.prod_univ_two]

lemma perm_two (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have hne : e 0 ≠ e 1 := fun h => by simpa using e.injective h
  generalize h0 : e 0 = i at hne ⊢
  generalize h1 : e 1 = j at hne ⊢
  fin_cases i <;> fin_cases j <;> simp_all

def binary (a b c : ℤ) : S 2 2 :=
  ⟨a • twoSlots 0 0 + b • (twoSlots 0 1 + twoSlots 1 0) + c • twoSlots 1 1,
    by
      intro e v
      simp only [add_apply, smul_apply, twoSlots_apply,
        Function.comp_apply, zsmul_eq_mul]
      rcases perm_two e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
      ring⟩

lemma binary_apply (a b c : ℤ) (v : Fin 2 → V 2) :
    (binary a b c).val v =
      a * (v 0 0 * v 1 0) + b * (v 0 0 * v 1 1 + v 0 1 * v 1 0) +
        c * (v 0 1 * v 1 1) := by
  simp [binary, twoSlots_apply, mul_add]

lemma symm_swap_slots (F : S 2 2) :
    F.val ![basis 1, basis 0] = F.val ![basis 0, basis 1] := by
  have h := F.property (Equiv.swap 0 1) ![basis 0, basis 1]
  convert h using 2
  funext i
  fin_cases i <;> simp

lemma binary_onto (F : S 2 2) :
    binary (F.val ![basis 0, basis 0]) (F.val ![basis 0, basis 1])
      (F.val ![basis 1, basis 1]) = F := by
  apply Subtype.ext
  apply multilinear_basis_ext
  intro w
  rw [binary_apply]
  generalize h0 : w 0 = i
  generalize h1 : w 1 = j
  have e : basis ∘ w = ![basis i, basis j] := by
    funext s
    fin_cases s
    · exact congrArg basis h0
    · exact congrArg basis h1
  rw [e]
  fin_cases i <;> fin_cases j <;> norm_num [basis, symm_swap_slots]

lemma binary_range (a b c : ℤ) :
    (∃ F : S 2 2, ∀ x : V 2,
      F.val (fun _ => x) = a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) ↔
      (2 : ℤ) ∣ b := by
  constructor
  · rintro ⟨F, hF⟩
    have h (x : V 2) :
        (binary (F.val ![basis 0, basis 0]) (F.val ![basis 0, basis 1])
          (F.val ![basis 1, basis 1])).val (fun _ => x) =
          a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2 := by
      rw [binary_onto, hF]
    have hx := h (![1, 0] : V 2)
    have hy := h (![0, 1] : V 2)
    have hxy := h (![1, 1] : V 2)
    norm_num [binary_apply] at hx hy hxy
    refine ⟨F.val ![basis 0, basis 1], ?_⟩
    linarith
  · rintro ⟨b', rfl⟩
    refine ⟨binary a b' c, fun x => ?_⟩
    rw [binary_apply]
    ring

def flipSign : AutV 2 where
  toFun v := ![v 0, -v 1]
  invFun v := ![v 0, -v 1]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by funext i; fin_cases i <;> simp

def basisS {n k : ℕ} (a : A n k) : S n k :=
  (coordEquiv n k).symm (Pi.single a 1)

lemma coordEquiv_basisS {n k : ℕ} (a b : A n k) :
    coordEquiv n k (basisS a) b = if b = a then 1 else 0 := by
  classical
  simp [basisS, Pi.single_apply]

lemma coeff_basisS {n k : ℕ} (a : A n k) (w : Word n k) :
    coeff (basisS a).val w = if wt w = a then 1 else 0 := by
  rw [← coord_eq, coordEquiv_basisS]

lemma pairing_single_basisS {n k : ℕ} (a : A n k) :
    pairing n k (Pi.single a 1) (basisS a) = 1 := by
  classical
  change ∑ b : A n k, (Pi.single a (1 : ℤ) : Forms n k) b * coordEquiv n k (basisS a) b = 1
  simp [Pi.single_apply, coordEquiv_basisS]

lemma decomp_S {n k : ℕ} (F : S n k) :
    F = ∑ a : A n k, coordEquiv n k F a • basisS a := by
  classical
  apply (coordEquiv n k).injective
  rw [map_sum]
  funext b
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, coordEquiv_basisS,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]

def mkA {n k : ℕ} (f : Fin n → ℕ) (hf : ∑ j, f j = k) : A n k :=
  ⟨f, (weights_degree f).mpr hf⟩

def shiftA {n k : ℕ} (a : A n k) (i j : Fin n) (hij : i ≠ j) (hi : 0 < a.val i) : A n k :=
  mkA (fun l => if l = i then a.val i - 1 else if l = j then a.val j + 1 else a.val l) (by
    classical
    have hsum : ∑ l : Fin n, a.val l = k := (weights_degree a.val).mp a.property
    have hsplit : ∀ g : Fin n → ℕ, ∑ l : Fin n, g l =
        g i + g j + ∑ l ∈ (univ.erase i).erase j, g l := by
      intro g
      rw [← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
      ring
    have heq : ∑ l ∈ (univ.erase i).erase j,
        (if l = i then a.val i - 1 else if l = j then a.val j + 1 else a.val l) =
        ∑ l ∈ (univ.erase i).erase j, a.val l := by
      apply sum_congr rfl
      intro l hl
      have hlj : l ≠ j := (mem_erase.mp hl).1
      have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
      simp [hli, hlj]
    have h1 := hsplit (fun l => if l = i then a.val i - 1 else if l = j then a.val j + 1 else a.val l)
    have h2 := hsplit a.val
    rw [heq] at h1
    simp only [if_true, hij.symm, if_false] at h1
    omega)

def shearIJ {n : ℕ} (i j : Fin n) (hij : i ≠ j) (m : ℤ) : AutV n where
  toFun v l := if l = i then v i - m * v j else v l
  invFun v l := if l = i then v i + m * v j else v l
  left_inv v := by
    funext l
    by_cases hl : l = i
    · subst hl; simp [hij.symm]
    · simp [hl]
  right_inv v := by
    funext l
    by_cases hl : l = i
    · subst hl; simp [hij.symm]
    · simp [hl]
  map_add' v w := by
    funext l
    by_cases hl : l = i
    · subst hl; simp; ring
    · simp [hl]
  map_smul' r v := by
    funext l
    by_cases hl : l = i
    · subst hl; simp; ring
    · simp [hl]

lemma shearIJ_inv_basis {n : ℕ} (i j : Fin n) (hij : i ≠ j) (m : ℤ) (r l : Fin n) :
    (shearIJ i j hij m)⁻¹ (basis r) l =
      if r = j then (if l = j then 1 else if l = i then m else 0)
      else (if r = l then 1 else 0) := by
  change (if l = i then basis r i + m * basis r j else basis r l) = _
  by_cases hr : r = j
  · subst r
    by_cases hl : l = j
    · subst l; simp [basis, hij.symm]
    · by_cases hli : l = i
      · subst l; simp [basis, hij, hij.symm]
      · simp [basis, hl, hli, Ne.symm hl]
  · by_cases hli : l = i
    · subst l; simp [basis, hr]
    · simp [basis, hr, hli]

def jSlots {n k : ℕ} (j : Fin n) (w : Word n k) : Finset (Fin k) :=
  univ.filter (fun s => w s = j)

def flipWord {n k : ℕ} (w : Word n k) (i : Fin n) (I : Finset (Fin k)) : Word n k :=
  fun s => if s ∈ I then i else w s

lemma coeff_rep_shearIJ {n k : ℕ} (i j : Fin n) (hij : i ≠ j) (m : ℤ)
    (F : S n k) (w : Word n k) :
    coeff (rep n k (shearIJ i j hij m) F).val w =
      ∑ I ∈ (jSlots j w).powerset, coeff F.val (flipWord w i I) * m ^ I.card := by
  classical
  have hex : coeff (rep n k (shearIJ i j hij m) F).val w =
      ∑ u : Word n k, coeff F.val u *
        ∏ s : Fin k, (shearIJ i j hij m)⁻¹ (basis (w s)) (u s) := by
    change F.val (fun s => (shearIJ i j hij m)⁻¹ (basis (w s))) = _
    rw [← expand_apply]
    exact congrArg (fun L : T n k => L (fun s => (shearIJ i j hij m)⁻¹ (basis (w s))))
      (expand_repr F.val).symm
  rw [hex]
  let S_set : Finset (Word n k) := (jSlots j w).powerset.image (flipWord w i)
  have hzero : ∀ u ∈ (univ : Finset (Word n k)), u ∉ S_set →
      coeff F.val u * ∏ s : Fin k, (shearIJ i j hij m)⁻¹ (basis (w s)) (u s) = 0 := by
    intro u _ hu
    by_cases hprod : ∃ s : Fin k, (shearIJ i j hij m)⁻¹ (basis (w s)) (u s) = 0
    · obtain ⟨s, hs⟩ := hprod
      rw [prod_eq_zero (mem_univ s) hs, mul_zero]
    · push Not at hprod
      exfalso
      apply hu
      refine mem_image.mpr ⟨univ.filter (fun s => w s = j ∧ u s = i), ?_, ?_⟩
      · rw [mem_powerset]
        intro s hs
        exact mem_filter.mpr ⟨mem_univ s, (mem_filter.mp hs).2.1⟩
      · funext s
        have hnz := hprod s
        rw [shearIJ_inv_basis] at hnz
        by_cases hw : w s = j
        · simp only [hw, if_true] at hnz
          by_cases hui : u s = i
          · simp [flipWord, hw, hui]
          · by_cases huj : u s = j
            · simp only [flipWord, mem_filter, mem_univ, hui, and_false, if_false]
              rw [hw, huj]
            · simp [huj, hui] at hnz
        · simp only [hw, if_false] at hnz
          have hwu : w s = u s := by
            by_contra hne
            simp [hne] at hnz
          simp only [flipWord, mem_filter, mem_univ, true_and, hw, false_and, if_false]
          exact hwu
  rw [← sum_subset (subset_univ S_set) hzero]
  have hinj : Set.InjOn (flipWord w i) ((jSlots j w).powerset : Set (Finset (Fin k))) := by
    intro I₁ hI₁ I₂ hI₂ hEq
    ext s
    have h1 : I₁ ⊆ jSlots j w := mem_powerset.mp hI₁
    have h2 : I₂ ⊆ jSlots j w := mem_powerset.mp hI₂
    have hs := congrFun hEq s
    simp only [flipWord] at hs
    constructor
    · intro hs1
      have hw : w s = j := (mem_filter.mp (h1 hs1)).2
      by_contra hs2
      simp only [hs1, if_true, hs2, if_false, hw] at hs
      exact hij hs
    · intro hs2
      have hw : w s = j := (mem_filter.mp (h2 hs2)).2
      by_contra hs1
      simp only [hs1, if_false, hs2, if_true, hw] at hs
      exact hij hs.symm
  rw [sum_image hinj]
  apply sum_congr rfl
  intro I hI
  have hIsub : I ⊆ jSlots j w := mem_powerset.mp hI
  congr 1
  have hfac : ∀ s : Fin k,
      (shearIJ i j hij m)⁻¹ (basis (w s)) (flipWord w i I s) = if s ∈ I then m else 1 := by
    intro s
    rw [shearIJ_inv_basis]
    by_cases hs : s ∈ I
    · have hw : w s = j := (mem_filter.mp (hIsub hs)).2
      simp [flipWord, hs, hw, hij]
    · by_cases hw : w s = j
      · simp [flipWord, hs, hw]
      · simp [flipWord, hs, hw]
  simp only [hfac, prod_ite_mem, univ_inter, prod_const]

def shearCoeff {n k : ℕ} (i j : Fin n) (d : ℕ) : S n k →ₗ[ℤ] S n k :=
  (coordEquiv n k).symm.toLinearMap.comp
    ({ toFun := fun F b =>
         ∑ I ∈ (jSlots j (Classical.choose (onto b))).powersetCard d,
           coeff F.val (flipWord (Classical.choose (onto b)) i I)
       map_add' := fun F G => by
         funext b
         simp [coeff, sum_add_distrib]
       map_smul' := fun c F => by
         funext b
         simp [coeff, mul_sum] } : S n k →ₗ[ℤ] Forms n k)

lemma coordEquiv_shearCoeff {n k : ℕ} (i j : Fin n) (d : ℕ) (F : S n k) (b : A n k) :
    coordEquiv n k (shearCoeff i j d F) b =
      ∑ I ∈ (jSlots j (Classical.choose (onto b))).powersetCard d,
        coeff F.val (flipWord (Classical.choose (onto b)) i I) := by
  unfold shearCoeff
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

lemma shearCoeff_zero {n k : ℕ} (i j : Fin n) (F : S n k) :
    shearCoeff i j 0 F = F := by
  classical
  apply (coordEquiv n k).injective
  funext b
  rw [coordEquiv_shearCoeff, powersetCard_zero, sum_singleton]
  have hflip : flipWord (Classical.choose (onto b)) i ∅ = Classical.choose (onto b) := by
    funext s; simp [flipWord]
  rw [hflip, ← coord_eq, Classical.choose_spec (onto b)]

lemma rep_shearIJ_eq_sum {n k : ℕ} (i j : Fin n) (hij : i ≠ j) (m : ℤ) (F : S n k) :
    rep n k (shearIJ i j hij m) F =
      ∑ d ∈ range (k + 1), m ^ d • shearCoeff i j d F := by
  classical
  apply (coordEquiv n k).injective
  funext b
  let w := Classical.choose (onto b)
  have hw : wt w = b := Classical.choose_spec (onto b)
  rw [← hw, coord_eq, coeff_rep_shearIJ, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hw, coordEquiv_shearCoeff]
  have hmap : ∀ I ∈ (jSlots j w).powerset, I.card ∈ range (k + 1) := by
    intro I _
    rw [mem_range]
    have hle : I.card ≤ Fintype.card (Fin k) := card_le_univ I
    simp only [Fintype.card_fin] at hle
    omega
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro d _
  have hfilt : (jSlots j w).powerset.filter (fun I => I.card = d) =
      (jSlots j w).powersetCard d := by
    ext I
    simp [mem_powersetCard, mem_powerset]
  rw [hfilt, mul_sum]
  apply sum_congr rfl
  intro I hI
  rw [(mem_powersetCard.mp hI).2, mul_comm]

lemma inv_shearCoeff_one {n k : ℕ} (hk : 1 ≤ k)
    (E : S n k ≃ₗ[ℤ] Module.Dual ℤ (S n k))
    (hE : ∀ g F, E (rep n k g F) = (rep n k).dual g (E F))
    (i j : Fin n) (hij : i ≠ j) (F G : S n k) :
    E (shearCoeff i j 1 F) G + E F (shearCoeff i j 1 G) = 0 := by
  classical
  have hinv (g : AutV n) (X Y : S n k) :
      E (rep n k g X) (rep n k g Y) = E X Y := by
    rw [hE]
    change E X (rep n k g⁻¹ (rep n k g Y)) = E X Y
    change E X (((rep n k g⁻¹) * (rep n k g)) Y) = E X Y
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  let p : Polynomial ℤ :=
    ∑ d₁ ∈ range (k + 1), ∑ d₂ ∈ range (k + 1),
      Polynomial.C (E (shearCoeff i j d₁ F) (shearCoeff i j d₂ G)) *
        Polynomial.X ^ (d₁ + d₂)
  have heval : ∀ m : ℤ, p.eval m = (Polynomial.C (E F G)).eval m := by
    intro m
    rw [Polynomial.eval_C, ← hinv (shearIJ i j hij m) F G,
      rep_shearIJ_eq_sum i j hij m F, rep_shearIJ_eq_sum i j hij m G]
    simp only [p, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, pow_add]
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro d₁ _
    apply sum_congr rfl
    intro d₂ _
    ring
  have hp : p = Polynomial.C (E F G) := Polynomial.funext heval
  have hcoeff := congrArg (fun q : Polynomial ℤ => q.coeff 1) hp
  rw [Polynomial.coeff_C_succ] at hcoeff
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (k + 1) := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rw [mem_range]
    omega
  have hzero : ∀ d₁ ∈ range (k + 1), d₁ ∉ ({0, 1} : Finset ℕ) →
      ∑ d₂ ∈ range (k + 1),
        E (shearCoeff i j d₁ F) (shearCoeff i j d₂ G) * (if 1 = d₁ + d₂ then 1 else 0) = 0 := by
    intro d₁ _ hd₁
    simp only [mem_insert, mem_singleton, not_or] at hd₁
    apply sum_eq_zero
    intro d₂ _
    have hne : 1 ≠ d₁ + d₂ := by omega
    simp [hne]
  rw [← sum_subset hsub hzero, sum_pair (by decide : (0 : ℕ) ≠ 1)] at hcoeff
  have h0 : ∑ d₂ ∈ range (k + 1),
      E (shearCoeff i j 0 F) (shearCoeff i j d₂ G) * (if 1 = 0 + d₂ then 1 else 0) =
      E F (shearCoeff i j 1 G) := by
    rw [sum_eq_single 1]
    · simp [shearCoeff_zero]
    · intro d₂ _ hd₂
      have hne : 1 ≠ 0 + d₂ := by omega
      rw [if_neg hne, mul_zero]
    · intro h1; exact absurd (mem_range.mpr (by omega)) h1
  have h1 : ∑ d₂ ∈ range (k + 1),
      E (shearCoeff i j 1 F) (shearCoeff i j d₂ G) * (if 1 = 1 + d₂ then 1 else 0) =
      E (shearCoeff i j 1 F) G := by
    rw [sum_eq_single 0]
    · simp [shearCoeff_zero]
    · intro d₂ _ hd₂
      have hne : 1 ≠ 1 + d₂ := by omega
      rw [if_neg hne, mul_zero]
    · intro h0'; exact absurd (mem_range.mpr (by omega)) h0'
  rw [h0, h1] at hcoeff
  linarith

lemma weight_flipWord_singleton {n k : ℕ} (w : Word n k) (i j : Fin n) (hij : i ≠ j)
    (s : Fin k) (hs : w s = j) (l : Fin n) :
    weight (flipWord w i {s}) l =
      if l = i then weight w i + 1
      else if l = j then weight w j - 1
      else weight w l := by
  classical
  by_cases hli : l = i
  · subst l
    simp only [if_true, weight]
    have heq : univ.filter (fun t => flipWord w i {s} t = i) =
        insert s (univ.filter (fun t => w t = i)) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, flipWord, mem_singleton]
      by_cases ht : t = s
      · subst ht; simp
      · simp [ht]
    have hnot : s ∉ univ.filter (fun t => w t = i) := by
      simp [hs, hij.symm]
    rw [heq, card_insert_of_notMem hnot]
  · by_cases hlj : l = j
    · subst l
      simp only [hli, if_false, if_true, weight]
      have heq : univ.filter (fun t => flipWord w i {s} t = j) =
          (univ.filter (fun t => w t = j)).erase s := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_erase, flipWord, mem_singleton]
        by_cases ht : t = s
        · subst ht; simp [hij]
        · simp [ht]
      have hmem : s ∈ univ.filter (fun t => w t = j) := by simp [hs]
      rw [heq, card_erase_of_mem hmem]
    · simp only [hli, hlj, if_false, weight]
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and, flipWord, mem_singleton]
      by_cases ht : t = s
      · subst ht; simp [hs, Ne.symm hli, Ne.symm hlj]
      · simp [ht]

lemma shearCoeff_one_basisS_zero {n k : ℕ} (a : A n k) (i j : Fin n) (hij : i ≠ j)
    (hi : a.val i = 0) :
    shearCoeff i j 1 (basisS a) = 0 := by
  classical
  apply (coordEquiv n k).injective
  funext b
  rw [coordEquiv_shearCoeff, map_zero, Pi.zero_apply, powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  apply sum_eq_zero
  intro s hs
  have hws : Classical.choose (onto b) s = j := (mem_filter.mp hs).2
  rw [coeff_basisS]
  have hne : wt (flipWord (Classical.choose (onto b)) i {s}) ≠ a := by
    intro heq
    have hval := congrArg (fun c : A n k => c.val i) heq
    change weight (flipWord (Classical.choose (onto b)) i {s}) i = a.val i at hval
    rw [weight_flipWord_singleton _ i j hij s hws i, if_pos rfl, hi] at hval
    omega
  simp [hne]

lemma shearCoeff_one_basisS_pos {n k : ℕ} (a : A n k) (i j : Fin n) (hij : i ≠ j)
    (hi : 0 < a.val i) :
    shearCoeff i j 1 (basisS a) = ((a.val j + 1 : ℕ) : ℤ) • basisS (shiftA a i j hij hi) := by
  classical
  apply (coordEquiv n k).injective
  funext b
  rw [coordEquiv_shearCoeff, map_smul, Pi.smul_apply, smul_eq_mul, coordEquiv_basisS,
    powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  let w := Classical.choose (onto b)
  change (∑ s ∈ jSlots j w, coeff (basisS a).val (flipWord w i {s})) = _
  have hw : wt w = b := Classical.choose_spec (onto b)
  have hwb : ∀ l, weight w l = b.val l := fun l => congrArg (fun c : A n k => c.val l) hw
  by_cases hb : b = shiftA a i j hij hi
  · subst hb
    simp only [if_true, mul_one]
    have hterm : ∀ s ∈ jSlots j w, coeff (basisS a).val (flipWord w i {s}) = 1 := by
      intro s hs
      have hws : w s = j := (mem_filter.mp hs).2
      rw [coeff_basisS]
      have heq : wt (flipWord w i {s}) = a := by
        apply Subtype.ext
        funext l
        change weight (flipWord w i {s}) l = a.val l
        rw [weight_flipWord_singleton w i j hij s hws l, hwb i, hwb j, hwb l]
        by_cases hli : l = i
        · subst hli; simp [shiftA, mkA]; omega
        · by_cases hlj : l = j
          · subst hlj; simp [shiftA, mkA, hij.symm]
          · simp [shiftA, mkA, hli, hlj]
      simp [heq]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
    have hcard : (jSlots j w).card = (shiftA a i j hij hi).val j := hwb j
    rw [hcard]
    simp [shiftA, mkA, hij.symm]
  · simp only [hb, if_false, mul_zero]
    apply sum_eq_zero
    intro s hs
    have hws : w s = j := (mem_filter.mp hs).2
    rw [coeff_basisS]
    have hne : wt (flipWord w i {s}) ≠ a := by
      intro heq
      apply hb
      apply Subtype.ext
      funext l
      have hval := congrArg (fun c : A n k => c.val l) heq
      change weight (flipWord w i {s}) l = a.val l at hval
      rw [weight_flipWord_singleton w i j hij s hws l, hwb i, hwb j, hwb l] at hval
      have hposj : 0 < b.val j := by
        rw [← hwb j]
        exact card_pos.mpr ⟨s, hs⟩
      by_cases hli : l = i
      · subst hli
        simp only [if_true] at hval
        simp only [shiftA, mkA, if_true]
        omega
      · by_cases hlj : l = j
        · subst hlj
          simp only [hli, if_false, if_true] at hval
          simp only [shiftA, mkA, hij.symm, if_false, if_true]
          omega
        · simp only [hli, hlj, if_false] at hval
          simp only [shiftA, mkA, hli, hlj, if_false]
          exact hval
    simp [hne]

lemma shearCoeff_comp_basisS {n k : ℕ} (a : A n k) (i j : Fin n) (hij : i ≠ j) :
    shearCoeff i j 1 (shearCoeff j i 1 (basisS a)) =
      (((a.val i + 1) * a.val j : ℕ) : ℤ) • basisS a := by
  by_cases hj : a.val j = 0
  · rw [shearCoeff_one_basisS_zero a j i hij.symm hj, map_zero, hj]
    simp
  · have hjpos : 0 < a.val j := Nat.pos_of_ne_zero hj
    rw [shearCoeff_one_basisS_pos a j i hij.symm hjpos, map_smul]
    let a' := shiftA a j i hij.symm hjpos
    have hi' : 0 < a'.val i := by
      simp [a', shiftA, mkA, hij]
    rw [shearCoeff_one_basisS_pos a' i j hij hi']
    have hback : shiftA a' i j hij hi' = a := by
      apply Subtype.ext
      funext l
      by_cases hli : l = i
      · subst hli; simp [a', shiftA, mkA, hij]
      · by_cases hlj : l = j
        · subst hlj; simp [a', shiftA, mkA, hij.symm]; omega
        · simp [a', shiftA, mkA, hli, hlj]
    have hj' : a'.val j + 1 = a.val j := by
      simp only [a', shiftA, mkA, if_true]
      omega
    rw [hback, hj', smul_smul]
    push_cast
    rfl

lemma weight_ortho {n k : ℕ} (hk : 1 ≤ k)
    (E : S n k ≃ₗ[ℤ] Module.Dual ℤ (S n k))
    (hE : ∀ g F, E (rep n k g F) = (rep n k).dual g (E F))
    (i j : Fin n) (hij : i ≠ j) (a b : A n k) :
    (((a.val j : ℤ) - (a.val i : ℤ)) + ((b.val j : ℤ) - (b.val i : ℤ))) *
      E (basisS a) (basisS b) = 0 := by
  have h1 := inv_shearCoeff_one hk E hE i j hij (shearCoeff j i 1 (basisS a)) (basisS b)
  have h2 := inv_shearCoeff_one hk E hE j i hij.symm (basisS a) (shearCoeff i j 1 (basisS b))
  have h3 := inv_shearCoeff_one hk E hE j i hij.symm (shearCoeff i j 1 (basisS a)) (basisS b)
  have h4 := inv_shearCoeff_one hk E hE i j hij (basisS a) (shearCoeff j i 1 (basisS b))
  have hcomb :
      E (shearCoeff i j 1 (shearCoeff j i 1 (basisS a))) (basisS b) -
      E (shearCoeff j i 1 (shearCoeff i j 1 (basisS a))) (basisS b) +
      E (basisS a) (shearCoeff i j 1 (shearCoeff j i 1 (basisS b))) -
      E (basisS a) (shearCoeff j i 1 (shearCoeff i j 1 (basisS b))) = 0 := by
    linarith
  rw [shearCoeff_comp_basisS a i j hij, shearCoeff_comp_basisS a j i hij.symm,
    shearCoeff_comp_basisS b i j hij, shearCoeff_comp_basisS b j i hij.symm] at hcomb
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at hcomb
  linear_combination hcomb

lemma no_dual_equiv_ge3 {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ¬ ∃ E : S n k ≃ₗ[ℤ] Module.Dual ℤ (S n k),
      ∀ g F, E (rep n k g F) = (rep n k).dual g (E F) := by
  classical
  rintro ⟨E, hE⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let a : A n k := mkA (fun l => if l = i0 then k else 0) (by simp)
  have hzero : ∀ b : A n k, E (basisS b) (basisS a) = 0 := by
    intro b
    by_contra hnz
    have ho1 := weight_ortho hk E hE i0 i1 h01 b a
    have ho2 := weight_ortho hk E hE i0 i2 h02 b a
    have he1 : ((b.val i1 : ℤ) - (b.val i0 : ℤ)) + ((a.val i1 : ℤ) - (a.val i0 : ℤ)) = 0 :=
      (mul_eq_zero.mp ho1).resolve_right hnz
    have he2 : ((b.val i2 : ℤ) - (b.val i0 : ℤ)) + ((a.val i2 : ℤ) - (a.val i0 : ℤ)) = 0 :=
      (mul_eq_zero.mp ho2).resolve_right hnz
    have ha0 : a.val i0 = k := by simp [a, mkA]
    have ha1 : a.val i1 = 0 := by simp [a, mkA, h01.symm]
    have ha2 : a.val i2 = 0 := by simp [a, mkA, h02.symm]
    rw [ha0, ha1] at he1
    rw [ha0, ha2] at he2
    have hsum : ∑ l : Fin n, b.val l = k := (weights_degree b.val).mp b.property
    have hle : b.val i1 + b.val i2 ≤ ∑ l : Fin n, b.val l := by
      calc b.val i1 + b.val i2 = ∑ l ∈ ({i1, i2} : Finset (Fin n)), b.val l := by
            rw [sum_pair h12]
        _ ≤ ∑ l : Fin n, b.val l := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    omega
  let F := E.symm (pairing n k (Pi.single a 1))
  have h1 : E F (basisS a) = 1 := by
    simp [F, pairing_single_basisS]
  have h0 : E F (basisS a) = 0 := by
    rw [decomp_S F, map_sum, LinearMap.sum_apply]
    apply sum_eq_zero
    intro b _
    simp [hzero b]
  omega

lemma no_dual_equiv_two_one :
    ¬ ∃ E : S 2 1 ≃ₗ[ℤ] Module.Dual ℤ (S 2 1),
      ∀ g F, E (rep 2 1 g F) = (rep 2 1).dual g (E F) := by
  classical
  rintro ⟨E, hE⟩
  have hinv (g : AutV 2) (X Y : S 2 1) :
      E (rep 2 1 g X) (rep 2 1 g Y) = E X Y := by
    rw [hE]
    change E X (rep 2 1 g⁻¹ (rep 2 1 g Y)) = E X Y
    change E X (((rep 2 1 g⁻¹) * (rep 2 1 g)) Y) = E X Y
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  let a0 : A 2 1 := mkA ![1, 0] (by decide)
  let a1 : A 2 1 := mkA ![0, 1] (by decide)
  have hflip_basis : ∀ r : Fin 2,
      flipSign⁻¹ (basis r) = (if r = 1 then (-1 : ℤ) else 1) • basis r := by
    intro r
    fin_cases r <;> (funext l; fin_cases l <;> simp [flipSign, basis])
  have hflip0 : rep 2 1 flipSign (basisS a0) = basisS a0 := by
    apply (coordEquiv 2 1).injective
    funext c
    let w := Classical.choose (onto c)
    have hw : wt w = c := Classical.choose_spec (onto c)
    rw [← hw, coord_eq, coord_eq]
    change (basisS a0).val (fun s => flipSign⁻¹ (basis (w s))) = coeff (basisS a0).val w
    simp_rw [hflip_basis]
    rw [(basisS a0).val.map_smul_univ]
    change (∏ s : Fin 1, if w s = 1 then (-1 : ℤ) else 1) * coeff (basisS a0).val w = _
    rw [coeff_basisS]
    by_cases h : wt w = a0
    · have hw0 : w 0 = 0 := by
        have h1 := congrArg (fun x : A 2 1 => x.val 1) h
        change (univ.filter (fun s : Fin 1 => w s = 1)).card = 0 at h1
        have hne : w 0 ≠ 1 := by
          intro heq
          have : 0 < (univ.filter (fun s : Fin 1 => w s = 1)).card :=
            card_pos.mpr ⟨0, by simp [heq]⟩
          omega
        generalize hw0' : w 0 = r at hne ⊢
        fin_cases r <;> simp_all
      simp [h, hw0]
    · simp [h]
  have hflip1 : rep 2 1 flipSign (basisS a1) = -basisS a1 := by
    apply (coordEquiv 2 1).injective
    funext c
    let w := Classical.choose (onto c)
    have hw : wt w = c := Classical.choose_spec (onto c)
    rw [map_neg, Pi.neg_apply, ← hw, coord_eq, coord_eq]
    change (basisS a1).val (fun s => flipSign⁻¹ (basis (w s))) = -coeff (basisS a1).val w
    simp_rw [hflip_basis]
    rw [(basisS a1).val.map_smul_univ]
    change (∏ s : Fin 1, if w s = 1 then (-1 : ℤ) else 1) * coeff (basisS a1).val w = _
    rw [coeff_basisS]
    by_cases h : wt w = a1
    · have hw0 : w 0 = 1 := by
        have h1 := congrArg (fun x : A 2 1 => x.val 1) h
        change (univ.filter (fun s : Fin 1 => w s = 1)).card = 1 at h1
        by_contra hne
        have : (univ.filter (fun s : Fin 1 => w s = 1)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro s _
          fin_cases s
          exact hne
        omega
      simp [h, hw0]
    · simp [h]
  have h00 : E (basisS a0) (basisS a0) = 0 := by
    have ho := weight_ortho (by omega) E hE (0 : Fin 2) (1 : Fin 2) (by decide) a0 a0
    norm_num [a0, mkA] at ho
    exact ho
  have h10 : E (basisS a1) (basisS a0) = 0 := by
    have h := hinv flipSign (basisS a1) (basisS a0)
    rw [hflip1, hflip0, map_neg, LinearMap.neg_apply] at h
    omega
  have hzero : ∀ b : A 2 1, E (basisS b) (basisS a0) = 0 := by
    intro b
    have hsum : b.val 0 + b.val 1 = 1 := by
      simpa [Fin.sum_univ_two] using (weights_degree b.val).mp b.property
    have hcases : b = a0 ∨ b = a1 := by
      by_cases h0 : b.val 0 = 1
      · left
        apply Subtype.ext; funext l; fin_cases l <;> simp [a0, mkA] <;> omega
      · right
        apply Subtype.ext; funext l; fin_cases l <;> simp [a1, mkA] <;> omega
    rcases hcases with rfl | rfl
    · exact h00
    · exact h10
  let F := E.symm (pairing 2 1 (Pi.single a0 1))
  have h1 : E F (basisS a0) = 1 := by simp [F, pairing_single_basisS]
  have h0 : E F (basisS a0) = 0 := by
    rw [decomp_S F, map_sum, LinearMap.sum_apply]
    apply sum_eq_zero
    intro b _
    simp [hzero b]
  omega

lemma no_dual_equiv_two_ge2 {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ E : S 2 k ≃ₗ[ℤ] Module.Dual ℤ (S 2 k),
      ∀ g F, E (rep 2 k g F) = (rep 2 k).dual g (E F) := by
  classical
  rintro ⟨E, hE⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let a0 : A 2 k := mkA ![k, 0] (by simp [Fin.sum_univ_two])
  let b1 : A 2 k := mkA ![1, k - 1] (by simp [Fin.sum_univ_two]; omega)
  have ha0pos : 0 < a0.val 0 := by simp [a0, mkA]; omega
  have hb1pos : 0 < b1.val 0 := by simp [b1, mkA]
  let a1 : A 2 k := shiftA a0 0 1 h01 ha0pos
  let b0 : A 2 k := shiftA b1 0 1 h01 hb1pos
  have hstep := inv_shearCoeff_one (by omega) E hE (0 : Fin 2) 1 h01 (basisS a0) (basisS b1)
  rw [shearCoeff_one_basisS_pos a0 0 1 h01 ha0pos,
    shearCoeff_one_basisS_pos b1 0 1 h01 hb1pos] at hstep
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hstep
  have ha0_1 : a0.val 1 = 0 := by simp [a0, mkA]
  have hb1_1 : b1.val 1 + 1 = k := by simp [b1, mkA]; omega
  have hdvd_a1 : (k : ℤ) ∣ E (basisS a1) (basisS b1) := by
    refine ⟨-E (basisS a0) (basisS b0), ?_⟩
    change ((a0.val 1 + 1 : ℕ) : ℤ) * E (basisS a1) (basisS b1) +
      ((b1.val 1 + 1 : ℕ) : ℤ) * E (basisS a0) (basisS b0) = 0 at hstep
    rw [ha0_1, hb1_1] at hstep
    norm_num at hstep
    linarith
  have hdvd_all : ∀ a : A 2 k, (k : ℤ) ∣ E (basisS a) (basisS b1) := by
    intro a
    by_cases ha : a = a1
    · subst ha; exact hdvd_a1
    · have hzero : E (basisS a) (basisS b1) = 0 := by
        have ho := weight_ortho (by omega) E hE (0 : Fin 2) 1 h01 a b1
        have hsum : a.val 0 + a.val 1 = k := by
          simpa [Fin.sum_univ_two] using (weights_degree a.val).mp a.property
        have hne1 : a.val 1 ≠ 1 := by
          intro h1
          apply ha
          apply Subtype.ext
          funext l
          fin_cases l <;> simp [a1, a0, shiftA, mkA] <;> omega
        have hcoef : ((a.val 1 : ℤ) - (a.val 0 : ℤ)) +
            ((b1.val 1 : ℤ) - (b1.val 0 : ℤ)) ≠ 0 := by
          have hb10 : b1.val 0 = 1 := by simp [b1, mkA]
          have hb11 : b1.val 1 = k - 1 := by simp [b1, mkA]
          rw [hb10, hb11]
          omega
        exact (mul_eq_zero.mp ho).resolve_left hcoef
      rw [hzero]
      exact dvd_zero _
  let F := E.symm (pairing 2 k (Pi.single b1 1))
  have h1 : E F (basisS b1) = 1 := by simp [F, pairing_single_basisS]
  have hdvd1 : (k : ℤ) ∣ E F (basisS b1) := by
    rw [decomp_S F, map_sum, LinearMap.sum_apply]
    apply Finset.dvd_sum
    intro a _
    simp only [map_smul, LinearMap.smul_apply, zsmul_eq_mul]
    exact dvd_mul_of_dvd_right (hdvd_all a) _
  rw [h1] at hdvd1
  have hle := Int.le_of_dvd (by norm_num) hdvd1
  omega

lemma dual_equiv_of_le_one_or_zero {n k : ℕ} (h : n ≤ 1 ∨ k = 0) :
    ∃ E : S n k ≃ₗ[ℤ] Module.Dual ℤ (S n k),
      ∀ g F, E (rep n k g F) = (rep n k).dual g (E F) := by
  refine ⟨(coordEquiv n k).trans (pairing n k), ?_⟩
  rcases h with hn | rfl
  · interval_cases n
    · intro g F
      have hfix : ∀ (h : AutV 0) (X : S 0 k), rep 0 k h X = X := by
        intro h X
        apply Subtype.ext; apply MultilinearMap.ext; intro v
        change X.val (fun i => h⁻¹ (v i)) = X.val v
        congr 1; funext i l; exact Fin.elim0 l
      apply LinearMap.ext; intro G
      change ((coordEquiv 0 k).trans (pairing 0 k)) (rep 0 k g F) G =
        ((coordEquiv 0 k).trans (pairing 0 k)) F (rep 0 k g⁻¹ G)
      rw [hfix, hfix]
    · intro g F
      let u : ℤ := g (basis 0) 0
      let u' : ℤ := g⁻¹ (basis 0) 0
      have hgx : ∀ x : V 1, g x = u • x := by
        intro x
        have hx : x = x 0 • basis 0 := by funext l; fin_cases l; simp [basis]
        have hgb : g (basis 0) = u • basis 0 := by funext l; fin_cases l; simp [basis, u]
        conv_lhs => rw [hx, map_smul, hgb]
        conv_rhs => rw [hx]
        rw [smul_smul, smul_smul, mul_comm]
      have hg'x : ∀ x : V 1, g⁻¹ x = u' • x := by
        intro x
        have hx : x = x 0 • basis 0 := by funext l; fin_cases l; simp [basis]
        have hgb : g⁻¹ (basis 0) = u' • basis 0 := by funext l; fin_cases l; simp [basis, u']
        conv_lhs => rw [hx, map_smul, hgb]
        conv_rhs => rw [hx]
        rw [smul_smul, smul_smul, mul_comm]
      have huu' : u * u' = 1 := by
        have h1 : g (g⁻¹ (basis 0)) = basis 0 := g.apply_symm_apply (basis 0)
        rw [hg'x, map_smul, hgx, smul_smul] at h1
        have h0 := congrFun h1 0
        simpa [basis, mul_comm] using h0
      have heq_u : u' = u := by
        rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨u', huu'⟩) with hu1 | hu1
        · rw [hu1, one_mul] at huu'; rw [hu1, huu']
        · rw [hu1] at huu'; omega
      have hrep : ∀ X : S 1 k, rep 1 k g X = u ^ k • X := by
        intro X
        apply Subtype.ext; apply MultilinearMap.ext; intro v
        change X.val (fun i => g⁻¹ (v i)) = (u ^ k • X.val) v
        simp_rw [hg'x, heq_u]
        rw [X.val.map_smul_univ]
        simp
      have hrepinv : ∀ X : S 1 k, rep 1 k g⁻¹ X = u ^ k • X := by
        intro X
        apply Subtype.ext; apply MultilinearMap.ext; intro v
        change X.val (fun i => (g⁻¹)⁻¹ (v i)) = (u ^ k • X.val) v
        rw [inv_inv]
        simp_rw [hgx]
        rw [X.val.map_smul_univ]
        simp
      apply LinearMap.ext; intro G
      change ((coordEquiv 1 k).trans (pairing 1 k)) (rep 1 k g F) G =
        ((coordEquiv 1 k).trans (pairing 1 k)) F (rep 1 k g⁻¹ G)
      rw [hrep, hrepinv, map_smul, LinearMap.smul_apply, map_smul]
  · intro g F
    have hfix : ∀ (h : AutV n) (X : S n 0), rep n 0 h X = X := by
      intro h X
      apply Subtype.ext; apply MultilinearMap.ext; intro v
      change X.val (fun i => h⁻¹ (v i)) = X.val v
      congr 1; funext i; exact Fin.elim0 i
    apply LinearMap.ext; intro G
    change ((coordEquiv n 0).trans (pairing n 0)) (rep n 0 g F) G =
      ((coordEquiv n 0).trans (pairing n 0)) F (rep n 0 g⁻¹ G)
    rw [hfix, hfix]

lemma dual_equiv_iff (n k : ℕ) :
    (∃ E : S n k ≃ₗ[ℤ] Module.Dual ℤ (S n k),
      ∀ g F, E (rep n k g F) = (rep n k).dual g (E F)) ↔
    n ≤ 1 ∨ k = 0 := by
  constructor
  · intro h
    by_contra hnot
    have hn : 2 ≤ n := by omega
    have hk : 1 ≤ k := by omega
    by_cases hn3 : 3 ≤ n
    · exact no_dual_equiv_ge3 hn3 hk h
    · have hn2 : n = 2 := by omega
      subst hn2
      by_cases hk2 : 2 ≤ k
      · exact no_dual_equiv_two_ge2 hk2 h
      · have hk1 : k = 1 := by omega
        subst hk1
        exact no_dual_equiv_two_one h
  · exact dual_equiv_of_le_one_or_zero

lemma diag_evaluates (H : T n k) (x : V n) :
    H (fun _ => x) = evalForm (fiberSum (coeff H)) x := by
  have h := fiber_diag (coeff H) x
  rwa [show expand (coeff H) = H from expand_repr H] at h

lemma diag_image (b : Forms n k) :
    (∃ F : S n k, diag F = b) ↔ ∀ a, ((fiber a).card : ℤ) ∣ b a := by
  constructor
  · rintro ⟨F, rfl⟩ a
    rw [diag_eq]
    exact dvd_mul_right _ _
  · intro h
    choose d hd using h
    refine ⟨(coordEquiv n k).symm d, ?_⟩
    funext a
    rw [diag_eq, LinearEquiv.apply_symm_apply, ← hd]

lemma function_image (f : V n → ℤ) :
    (∃ F : S n k, ∀ x, f x = F.val (fun _ => x)) ↔
      ∃ b : Forms n k, (∀ x, f x = evalForm b x) ∧
        ∀ a, ((fiber a).card : ℤ) ∣ b a := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨diag F, fun x => (hF x).trans (diag_evaluates F.val x),
      (diag_image (diag F)).mp ⟨F, rfl⟩⟩
  · rintro ⟨b, hb, hd⟩
    obtain ⟨F, rfl⟩ := (diag_image b).mpr hd
    exact ⟨F, fun x => (hb x).trans (diag_evaluates F.val x).symm⟩

end
end OMA.P_mo_120030_c3

open OMA.P_mo_120030_c3

theorem OMA.solution : type_of% @OMA.S_mo_120030_c3.main := by
  classical
  refine ⟨universal, binary_range, ?_⟩
  intro n k
  obtain ⟨C, hC⟩ := coordinateQuotient n k
  let _ : Module.IsReflexive ℤ (S n k) := Module.equiv (coordEquiv n k).symm
  have hpair (x : Fin k → V n) (F : S n k) :
      pairing n k (C (symGen k (V n) x)) F = F.val x := by
    rw [hC]
    change pairing n k ((pairing n k).symm (evaluateSlots n k x)) F = F.val x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨rep n k, C, pairing n k, Module.evalEquiv ℤ (S n k), fun _ _ => rfl,
    hpair, fun x z => by rw [hC, eval_formSlots], ?_, weights_degree, eval_inj n k,
    fun _ _ => rfl, ?_, ?_, pair_sum, transform, ?_, diag_evaluates, ?_,
    diag_image, function_image, ?_⟩
  · intro g x
    apply LinearMap.ext
    intro F
    change _ = pairing n k (C (symGen k (V n) x)) (rep n k g⁻¹ F)
    rw [hpair, hpair]
    change F.val (fun i => g (x i)) = F.val (fun i => (g⁻¹)⁻¹ (x i))
    rw [inv_inv]
  · intro g F
    apply LinearMap.ext
    intro L
    change L (rep n k g F) = L (rep n k (g⁻¹)⁻¹ F)
    rw [inv_inv]
  · intro b
    choose r hr using @onto n k
    refine ⟨fun w => if w = r (wt w) then b (wt w) else 0, ?_⟩
    funext a
    unfold fiberSum
    rw [sum_eq_single (r a)]
    · simp [hr]
    · intro w hw h
      rw [(mem_filter.1 hw).2, if_neg h]
    · simp [fiber, hr]
  · intro g F
    change pairing n k (fiberSum (coeff (subst ((tr g)⁻¹)⁻¹ F.val))) = _
    rw [inv_inv]
    exact transform g F.val
  · intro F G h
    apply (coordEquiv n k).injective
    funext a
    obtain ⟨w, hw⟩ := onto a
    have hp : 0 < (fiber a).card := card_pos.mpr ⟨w, by simp [fiber, hw]⟩
    have he := congrFun h a
    rw [diag_eq, diag_eq] at he
    exact mul_left_cancel₀ (by positivity : ((fiber a).card : ℤ) ≠ 0) he
  · exact dual_equiv_iff n k
