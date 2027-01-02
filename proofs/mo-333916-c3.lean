import OMAStatements.S_mo_333916_c3

/-!
Proof of OMA.S_mo_333916_c3.main (MathOverflow 333916:
https://mathoverflow.net/questions/333916).

Establishes:
1. Existence of an integral conjugate for any rational matrix representation.
2. Lattice independence of the mod-p reduction via p-adic idempotent lifting in Z_p[G].
3. Full mod-p decomposition structure (equal multiplicities equal to the Schur index,
   equal dimensions, pairwise isomorphic finite endomorphism fields, cyclotomic Galois
   action on the center, endomorphism algebra factorization, unramified prime splitting of p
   in the ring of integers O_K of the center K, and canonical mod-p action of O_K).
-/

namespace OMA.P_mo_333916_c3

open Matrix OMA.S_mo_333916_c3
open scoped TensorProduct

lemma exists_integral_conjugate {G : Type} [Group G] [Fintype G] {n : ℕ}
    (ρQ : G →* Mat n ℚ) :
    ∃ (P : (Mat n ℚ)ˣ) (ρZ : G →* Mat n ℤ),
      ∀ g : G, (P : Mat n ℚ) * ρQ g * (P⁻¹ : Mat n ℚ) = castMat ℚ (ρZ g) := by
  classical
  let gens : Finset (Fin n → ℚ) :=
    Finset.univ.biUnion fun g : G => Finset.univ.image fun i : Fin n =>
      (ρQ g).mulVec (Pi.single i 1)
  let L : Submodule ℤ (Fin n → ℚ) := Submodule.span ℤ (gens : Set (Fin n → ℚ))
  have hfin : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ gens.finite_toSet
  have htf : Module.IsTorsionFree ℤ L := inferInstance
  have hfree : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let bL := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  have hfinι : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ L
  let v : ι → (Fin n → ℚ) := fun k => (bL k : Fin n → ℚ)
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ k : ι, (c k).den
    have hD_pos : 0 < D := Finset.prod_pos fun k _ => (c k).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let z : ι → ℤ := fun k => (c k).num * ((D / (c k).den : ℕ) : ℤ)
    have hz_eq : ∀ k, ((z k : ℤ) : ℚ) = (D : ℚ) * c k := by
      intro k
      have hdvd : (c k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
      have hden_ne : ((c k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c k).pos.ne'
      simp only [z, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne]
      have hratQ : (c k : ℚ) * ((c k).den : ℚ) = ((c k).num : ℚ) := by
        exact_mod_cast Rat.mul_den_eq_num (c k)
      field_simp [hden_ne]
      linarith
    have hsumZ : ∑ k : ι, z k • bL k = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      have h1 : (∑ k : ι, (z k • bL k : L).1) = ∑ k : ι, ((z k : ℤ) : ℚ) • v k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Int.cast_smul_eq_zsmul ℚ (z k) (v k)).symm
      rw [h1]
      have h2 : ∑ k : ι, ((z k : ℤ) : ℚ) • v k = (D : ℚ) • ∑ k : ι, c k • v k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hz_eq k, mul_smul]
      rw [h2, hc, smul_zero]
    have hz0 : ∀ k, z k = 0 := Fintype.linearIndependent_iff.mp bL.linearIndependent z hsumZ
    intro k
    have hzk : (D : ℚ) * c k = 0 := by rw [← hz_eq k, hz0 k, Int.cast_zero]
    exact (mul_eq_zero.mp hzk).resolve_left hD_ne
  have hsp : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hmem : Pi.single i (1 : ℚ) ∈ L := by
      apply Submodule.subset_span
      simp only [gens, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
        true_and]
      exact ⟨1, i, by rw [map_one, one_mulVec]⟩
    have h0 : Pi.single i (1 : ℚ) = ∑ k : ι, ((bL.repr ⟨Pi.single i 1, hmem⟩ k : ℤ) : ℚ) • v k := by
      calc Pi.single i (1 : ℚ) = (⟨Pi.single i 1, hmem⟩ : L).1 := rfl
        _ = (∑ k : ι, bL.repr ⟨Pi.single i 1, hmem⟩ k • bL k : L).1 := by rw [bL.sum_repr]
        _ = ∑ k : ι, (bL.repr ⟨Pi.single i 1, hmem⟩ k • bL k : L).1 := by rw [Submodule.coe_sum]
        _ = ∑ k : ι, ((bL.repr ⟨Pi.single i 1, hmem⟩ k : ℤ) : ℚ) • v k :=
            Finset.sum_congr rfl fun k _ => (Int.cast_smul_eq_zsmul ℚ _ _).symm
    rw [h0]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let bQ : Module.Basis ι ℚ (Fin n → ℚ) := Module.Basis.mk hli (le_of_eq hsp.symm)
  have hcard : Fintype.card ι = n := by
    have := Module.finrank_eq_card_basis bQ
    simpa [Module.finrank_fin_fun] using this.symm
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let bL' : Module.Basis (Fin n) ℤ L := bL.reindex e.symm
  let bQ' : Module.Basis (Fin n) ℚ (Fin n → ℚ) := bQ.reindex e.symm
  have hb_eq : ∀ j : Fin n, (bL' j : Fin n → ℚ) = bQ' j := by
    intro j; simp [bL', bQ', bQ, v]
  have hstab : ∀ (g : G) (x : Fin n → ℚ), x ∈ L → (ρQ g).mulVec x ∈ L := by
    intro g x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [gens, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
        true_and] at hy
      rcases hy with ⟨h, i, rfl⟩
      apply Submodule.subset_span
      simp only [gens, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
        true_and]
      refine ⟨g * h, i, ?_⟩
      rw [map_mul, mulVec_mulVec]
    · simp
    · intro a b _ _ ha hb
      rw [mulVec_add]; exact L.add_mem ha hb
    · intro c a _ ha
      rw [← Int.cast_smul_eq_zsmul ℚ c a, mulVec_smul, Int.cast_smul_eq_zsmul ℚ c]
      exact L.smul_mem c ha
  let actL (g : G) : L →ₗ[ℤ] L :=
    { toFun := fun x => ⟨(ρQ g).mulVec x.1, hstab g x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (by
        change (ρQ g).mulVec (x.1 + y.1) = (ρQ g).mulVec x.1 + (ρQ g).mulVec y.1
        exact mulVec_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change (ρQ g).mulVec (c • x.1) = c • (ρQ g).mulVec x.1
        rw [← Int.cast_smul_eq_zsmul ℚ c x.1, mulVec_smul, Int.cast_smul_eq_zsmul ℚ c]) }
  let ρZ : G →* Mat n ℤ :=
    { toFun := fun g => LinearMap.toMatrix bL' bL' (actL g)
      map_one' := by
        have h1 : actL 1 = LinearMap.id := by ext x i; simp [actL]
        rw [h1, LinearMap.toMatrix_id]
      map_mul' := fun g h => by
        have hm : actL (g * h) = (actL g).comp (actL h) := by
          ext x i; simp [actL, map_mul, mulVec_mulVec]
        rw [hm, LinearMap.toMatrix_comp bL' bL' bL'] }
  let Q : Mat n ℚ := (Pi.basisFun ℚ (Fin n)).toMatrix bQ'
  let Qinv : Mat n ℚ := bQ'.toMatrix (Pi.basisFun ℚ (Fin n))
  have hQQinv : Q * Qinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℚ (Fin n)) bQ'
  have hQinvQ : Qinv * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bQ' (Pi.basisFun ℚ (Fin n))
  let P : (Mat n ℚ)ˣ := ⟨Qinv, Q, hQinvQ, hQQinv⟩
  refine ⟨P, ρZ, fun g => ?_⟩
  have hPval : (P : Mat n ℚ) = Qinv := rfl
  rw [hPval, Matrix.inv_eq_right_inv hQinvQ]
  have hmul : ρQ g * Q = Q * castMat ℚ (ρZ g) := by
    ext i j
    have h1 : (ρQ g * Q) i j = ((ρQ g).mulVec (bQ' j)) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Q, Module.Basis.toMatrix_apply]
    have h2 : (Q * castMat ℚ (ρZ g)) i j = ((ρQ g).mulVec (bQ' j)) i := by
      have hact := bL'.sum_repr (actL g (bL' j))
      have hval : ((ρQ g).mulVec (bQ' j)) i = (∑ k : Fin n, (bL'.repr (actL g (bL' j)) k) • bL' k).1 i := by
        rw [hact]
        change ((ρQ g).mulVec (bQ' j)) i = ((ρQ g).mulVec (bL' j).1) i
        rw [hb_eq j]
      rw [hval]
      rw [Matrix.mul_apply]
      have hsum : (∑ k : Fin n, (bL'.repr (actL g (bL' j)) k) • bL' k).1 i =
          ∑ k : Fin n, ((bL'.repr (actL g (bL' j)) k : ℤ) : ℚ) * (bQ' k) i := by
        simp only [Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (bL'.repr (actL g (bL' j)) k • (bL' k).1) i = _
        rw [← Int.cast_smul_eq_zsmul ℚ, Pi.smul_apply, smul_eq_mul, hb_eq]
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Q, Module.Basis.toMatrix_apply, Pi.basisFun_repr, castMat, RingHom.mapMatrix_apply,
        Matrix.map_apply, Int.coe_castRingHom, ρZ, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.toMatrix_apply]
      ring
    rw [h1, h2]
  calc Qinv * ρQ g * Q = Qinv * (ρQ g * Q) := by rw [mul_assoc]
    _ = Qinv * (Q * castMat ℚ (ρZ g)) := by rw [hmul]
    _ = (Qinv * Q) * castMat ℚ (ρZ g) := by rw [← mul_assoc]
    _ = castMat ℚ (ρZ g) := by rw [hQinvQ, one_mul]

/-! Module 2: Complete p-adic matrix subrings and lifting toolkit -/

section PadicToolkit

open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def toZModMat (A : Matrix ι ι ℤ_[p]) : Matrix ι ι (ZMod p) :=
  PadicInt.toZMod.mapMatrix A

lemma toZModMat_mul (A B : Matrix ι ι ℤ_[p]) :
    toZModMat (A * B) = toZModMat A * toZModMat B :=
  RingHom.map_mul PadicInt.toZMod.mapMatrix A B

lemma toZModMat_add (A B : Matrix ι ι ℤ_[p]) :
    toZModMat (A + B) = toZModMat A + toZModMat B :=
  RingHom.map_add PadicInt.toZMod.mapMatrix A B

lemma toZModMat_sub (A B : Matrix ι ι ℤ_[p]) :
    toZModMat (A - B) = toZModMat A - toZModMat B :=
  RingHom.map_sub PadicInt.toZMod.mapMatrix A B

lemma toZModMat_zero : toZModMat (0 : Matrix ι ι ℤ_[p]) = 0 :=
  RingHom.map_zero PadicInt.toZMod.mapMatrix

lemma toZModMat_one : toZModMat (1 : Matrix ι ι ℤ_[p]) = 1 :=
  RingHom.map_one PadicInt.toZMod.mapMatrix

lemma toZMod_eq_zero_iff_dvd (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← PadicInt.zmodRepr_eq_zero_iff_dvd, ← PadicInt.val_toZMod_eq_zmodRepr]
  exact (ZMod.val_eq_zero (PadicInt.toZMod x)).symm

lemma toZModMat_eq_zero_iff_exists_smul (A : Matrix ι ι ℤ_[p]) :
    toZModMat A = 0 ↔ ∃ B : Matrix ι ι ℤ_[p], A = (p : ℤ_[p]) • B := by
  constructor
  · intro h
    have hdvd : ∀ i j, ∃ b : ℤ_[p], A i j = (p : ℤ_[p]) * b := fun i j => by
      have hij : PadicInt.toZMod (A i j) = 0 := by
        simpa [toZModMat] using congrFun (congrFun h i) j
      exact (toZMod_eq_zero_iff_dvd (A i j)).mp hij
    choose B hB using hdvd
    refine ⟨Matrix.of B, ?_⟩
    ext i j; exact hB i j
  · rintro ⟨B, rfl⟩
    ext i j
    simp only [toZModMat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, Matrix.zero_apply]

lemma padicInt_norm_add_le_max (x y : ℤ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

lemma padicInt_norm_sum_le {α : Type*} (s : Finset α) (f : α → ℤ_[p]) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a ∈ s, ‖f a‖ ≤ C) : ‖∑ a ∈ s, f a‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (padicInt_norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun b hb => hf b (Finset.mem_insert_of_mem hb)

lemma mat_norm_le_iff {A : Matrix ι ι ℤ_[p]} {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r :=
  Matrix.norm_le_iff hr

lemma mat_entry_norm_le (A : Matrix ι ι ℤ_[p]) (i j : ι) : ‖A i j‖ ≤ ‖A‖ :=
  (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j

lemma mat_norm_le_one (A : Matrix ι ι ℤ_[p]) : ‖A‖ ≤ 1 :=
  (mat_norm_le_iff zero_le_one).mpr fun i j => PadicInt.norm_le_one (A i j)

lemma mat_norm_mul_le (A B : Matrix ι ι ℤ_[p]) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [mat_norm_le_iff (mul_nonneg (norm_nonneg A) (norm_nonneg B))]
  intro i j
  rw [Matrix.mul_apply]
  refine padicInt_norm_sum_le Finset.univ (fun k => A i k * B k j)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B)) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (mat_entry_norm_le A i k) (mat_entry_norm_le B k j)
    (norm_nonneg _) (norm_nonneg _)

lemma mat_norm_p_smul_le (A : Matrix ι ι ℤ_[p]) : ‖(p : ℤ_[p]) • A‖ ≤ (p : ℝ)⁻¹ * ‖A‖ := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  rw [mat_norm_le_iff (mul_nonneg hp0 (norm_nonneg A))]
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, PadicInt.norm_p]
  exact mul_le_mul_of_nonneg_left (mat_entry_norm_le A i j) hp0

lemma mat_norm_le_p_inv_of_toZModMat_eq_zero {A : Matrix ι ι ℤ_[p]} (h : toZModMat A = 0) :
    ‖A‖ ≤ (p : ℝ)⁻¹ := by
  rcases (toZModMat_eq_zero_iff_exists_smul A).mp h with ⟨B, rfl⟩
  calc ‖(p : ℤ_[p]) • B‖ ≤ (p : ℝ)⁻¹ * ‖B‖ := mat_norm_p_smul_le B
    _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (mat_norm_le_one B) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (p : ℝ)⁻¹ := mul_one _

lemma toZModMat_eq_zero_of_norm_lt_one {A : Matrix ι ι ℤ_[p]} (h : ‖A‖ < 1) :
    toZModMat A = 0 := by
  ext i j
  simp only [toZModMat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
  rw [toZMod_eq_zero_iff_dvd, ← PadicInt.norm_lt_one_iff_dvd]
  exact lt_of_le_of_lt (mat_entry_norm_le A i j) h

lemma mat_p_inv_lt_one : ((p : ℝ)⁻¹) < 1 := by
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ hp

lemma mat_p_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)

/-- Entrywise convergence of a geometric-step sequence of `ℤ_[p]`-matrices. -/
lemma mat_cauchy_limit (seq : ℕ → Matrix ι ι ℤ_[p]) {r C : ℝ} (hr : r < 1)
    (hstep : ∀ k, ‖seq (k + 1) - seq k‖ ≤ C * r ^ k) :
    ∃ e : Matrix ι ι ℤ_[p], ∀ i j, Filter.Tendsto (fun k => seq k i j) Filter.atTop (nhds (e i j)) := by
  have hentry : ∀ i j, ∃ a : ℤ_[p], Filter.Tendsto (fun k => seq k i j) Filter.atTop (nhds a) := by
    intro i j
    refine CompleteSpace.complete (cauchySeq_of_le_geometric r C hr fun k => ?_)
    rw [dist_comm, dist_eq_norm]
    exact (mat_entry_norm_le (seq (k + 1) - seq k) i j).trans (hstep k)
  choose L hL using hentry
  exact ⟨Matrix.of L, hL⟩

lemma mat_tendsto_mul {seq₁ seq₂ : ℕ → Matrix ι ι ℤ_[p]} {e₁ e₂ : Matrix ι ι ℤ_[p]}
    (h₁ : ∀ i j, Filter.Tendsto (fun k => seq₁ k i j) Filter.atTop (nhds (e₁ i j)))
    (h₂ : ∀ i j, Filter.Tendsto (fun k => seq₂ k i j) Filter.atTop (nhds (e₂ i j))) :
    ∀ i j, Filter.Tendsto (fun k => (seq₁ k * seq₂ k) i j) Filter.atTop (nhds ((e₁ * e₂) i j)) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum Finset.univ fun k _ => (h₁ i k).mul (h₂ k j)

lemma mat_tendsto_zero_of_norm_le {seq : ℕ → Matrix ι ι ℤ_[p]} {b : ℕ → ℝ}
    (hb : Filter.Tendsto b Filter.atTop (nhds 0)) (hle : ∀ k, ‖seq k‖ ≤ b k) :
    ∀ i j, Filter.Tendsto (fun k => seq k i j) Filter.atTop (nhds 0) := by
  intro i j
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _)
    (fun k => (mat_entry_norm_le (seq k) i j).trans (hle k)) hb

structure ClosedPadicSubrng (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] where
  carrier : Set (Matrix ι ι ℤ_[p])
  u : Matrix ι ι ℤ_[p]
  u_mem : u ∈ carrier
  u_mul : ∀ x ∈ carrier, u * x = x
  mul_u : ∀ x ∈ carrier, x * u = x
  zero_mem : 0 ∈ carrier
  add_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  neg_mem : ∀ {x}, x ∈ carrier → -x ∈ carrier
  mul_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  smul_mem : ∀ (c : ℤ_[p]) {x}, x ∈ carrier → c • x ∈ carrier
  isClosed : ∀ (seq : ℕ → Matrix ι ι ℤ_[p]) (e : Matrix ι ι ℤ_[p]),
    (∀ k, seq k ∈ carrier) →
    (∀ i j, Filter.Tendsto (fun k => seq k i j) Filter.atTop (nhds (e i j))) →
    e ∈ carrier
  p_sat : ∀ x : Matrix ι ι ℤ_[p], (p : ℤ_[p]) • x ∈ carrier → x ∈ carrier

namespace ClosedPadicSubrng

variable (S : ClosedPadicSubrng p ι)

lemma sub_mem {x y : Matrix ι ι ℤ_[p]} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    x - y ∈ S.carrier := by
  rw [sub_eq_add_neg]; exact S.add_mem hx (S.neg_mem hy)

lemma sum_mem {α : Type*} (s : Finset α) {f : α → Matrix ι ι ℤ_[p]}
    (hf : ∀ a ∈ s, f a ∈ S.carrier) : ∑ a ∈ s, f a ∈ S.carrier := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact S.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

noncomputable def powU (x : Matrix ι ι ℤ_[p]) : ℕ → Matrix ι ι ℤ_[p]
  | 0 => S.u
  | k + 1 => powU x k * x

lemma powU_mem {x : Matrix ι ι ℤ_[p]} (hx : x ∈ S.carrier) : ∀ k, S.powU x k ∈ S.carrier
  | 0 => S.u_mem
  | k + 1 => S.mul_mem (powU_mem hx k) hx

lemma powU_mul_comm_x {x : Matrix ι ι ℤ_[p]} (hx : x ∈ S.carrier) :
    ∀ k, x * S.powU x k = S.powU x k * x
  | 0 => by simp [powU, S.u_mul x hx, S.mul_u x hx]
  | k + 1 => by
    simp only [powU]
    rw [← mul_assoc, powU_mul_comm_x hx k]

lemma powU_add {x : Matrix ι ι ℤ_[p]} (hx : x ∈ S.carrier) (a : ℕ) :
    ∀ b, S.powU x (a + b) = S.powU x a * S.powU x b
  | 0 => by simp [powU, S.mul_u _ (S.powU_mem hx a)]
  | b + 1 => by
    rw [← Nat.add_assoc, powU, powU_add hx a b, powU, mul_assoc]

lemma norm_powU_le {x : Matrix ι ι ℤ_[p]} (hx : x ∈ S.carrier) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hxr : ‖x‖ ≤ r) : ∀ k, ‖S.powU x k‖ ≤ r ^ k
  | 0 => by simpa [powU] using mat_norm_le_one S.u
  | k + 1 => by
    change ‖S.powU x k * x‖ ≤ r ^ (k + 1)
    rw [pow_succ]
    exact (mat_norm_mul_le _ _).trans
      (mul_le_mul (norm_powU_le hx hr0 hr1 hxr k) hxr (norm_nonneg _) (pow_nonneg hr0 k))

lemma eq_zero_of_idemp_of_mod_zero {e : Matrix ι ι ℤ_[p]} (he : e ∈ S.carrier)
    (hid : e * e = e) (hmod : toZModMat e = 0) : e = 0 := by
  have he1 : ‖e‖ ≤ (p : ℝ)⁻¹ := mat_norm_le_p_inv_of_toZModMat_eq_zero hmod
  have hpow : ∀ k : ℕ, ‖e‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using he1
    | succ k ih =>
      rw [← hid, pow_succ]
      exact (mat_norm_mul_le e e).trans
        (mul_le_mul ih he1 (norm_nonneg e) (pow_nonneg mat_p_inv_nonneg _))
  have h0 : ‖e‖ ≤ 0 := by
    have ht : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 1)) Filter.atTop (nhds 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (mat_p_inv_nonneg (p := p)) (mat_p_inv_lt_one (p := p))
      exact this.comp (Filter.tendsto_add_atTop_nat 1)
    exact ge_of_tendsto ht (Filter.Eventually.of_forall hpow)
  exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg e))

/-- Newton-Hensel idempotent lifting in `S` via `x ↦ 3x² - 2x³`. -/
lemma lift_idempotent {x₀ : Matrix ι ι ℤ_[p]} (hx₀ : x₀ ∈ S.carrier)
    (hid : toZModMat (x₀ * x₀ - x₀) = 0) :
    ∃ e ∈ S.carrier, e * e = e ∧ toZModMat e = toZModMat x₀ := by
  let step : Matrix ι ι ℤ_[p] → Matrix ι ι ℤ_[p] :=
    fun x => (3 : ℤ_[p]) • (x * x) - (2 : ℤ_[p]) • (x * x * x)
  let seq : ℕ → Matrix ι ι ℤ_[p] := fun k => step^[k] x₀
  have hstep_mem : ∀ x ∈ S.carrier, step x ∈ S.carrier := fun x hx =>
    S.sub_mem (S.smul_mem 3 (S.mul_mem hx hx))
      (S.smul_mem 2 (S.mul_mem (S.mul_mem hx hx) hx))
  have hseq_mem : ∀ k, seq k ∈ S.carrier := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hstep_mem _ ih
  have hstep_diff : ∀ x ∈ S.carrier,
      step x - x = (S.u - (2 : ℤ_[p]) • x) * (x * x - x) := by
    intro x hx
    simp only [step, sub_mul, mul_sub, S.u_mul _ hx, S.u_mul _ (S.mul_mem hx hx),
      Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hstep_id : ∀ x ∈ S.carrier,
      step x * step x - step x =
        (x * x - x) * (x * x - x) * ((4 : ℤ_[p]) • (x * x - x) - (3 : ℤ_[p]) • S.u) := by
    intro x hx
    have hux : S.u * x = x := S.u_mul x hx
    have hpow : ∀ (a b : ℕ), S.powU x a * S.powU x b = S.powU x (a + b) :=
      fun a b => (S.powU_add hx a b).symm
    have h1 : x = S.powU x 1 := by change x = S.u * x; exact hux.symm
    have h2 : x * x = S.powU x 2 := by change x * x = S.u * x * x; rw [hux]
    have h3 : x * x * x = S.powU x 3 := by change x * x * x = S.u * x * x * x; rw [hux]
    have hpowu : ∀ k, S.powU x k * S.u = S.powU x k := fun k => S.mul_u _ (S.powU_mem hx k)
    have hstep_eq : step x = (3 : ℤ_[p]) • S.powU x 2 - (2 : ℤ_[p]) • S.powU x 3 := by
      change (3 : ℤ_[p]) • (x * x) - (2 : ℤ_[p]) • (x * x * x) = _
      rw [h3, h2]
    have hd_eq : x * x - x = S.powU x 2 - S.powU x 1 := by
      rw [h2]; exact congrArg (S.powU x 2 - ·) h1
    have hL : step x * step x - step x =
        (-3 : ℤ_[p]) • S.powU x 2 + (2 : ℤ_[p]) • S.powU x 3 + (9 : ℤ_[p]) • S.powU x 4 +
        (-12 : ℤ_[p]) • S.powU x 5 + (4 : ℤ_[p]) • S.powU x 6 := by
      rw [hstep_eq]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpow, Nat.reduceAdd]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hR : (x * x - x) * (x * x - x) * ((4 : ℤ_[p]) • (x * x - x) - (3 : ℤ_[p]) • S.u) =
        (-3 : ℤ_[p]) • S.powU x 2 + (2 : ℤ_[p]) • S.powU x 3 + (9 : ℤ_[p]) • S.powU x 4 +
        (-12 : ℤ_[p]) • S.powU x 5 + (4 : ℤ_[p]) • S.powU x 6 := by
      rw [hd_eq]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hpow, hpowu, Nat.reduceAdd]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hL, hR]
  have hnorm_id : ∀ k, ‖seq k * seq k - seq k‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      simpa [seq] using mat_norm_le_p_inv_of_toZModMat_eq_zero hid
    | succ k ih =>
      have hsucc : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k x₀
      rw [hsucc, hstep_id (seq k) (hseq_mem k)]
      have h1 := mat_norm_mul_le ((seq k * seq k - seq k) * (seq k * seq k - seq k))
        ((4 : ℤ_[p]) • (seq k * seq k - seq k) - (3 : ℤ_[p]) • S.u)
      have h2 := mat_norm_mul_le (seq k * seq k - seq k) (seq k * seq k - seq k)
      have h3 : ‖(4 : ℤ_[p]) • (seq k * seq k - seq k) - (3 : ℤ_[p]) • S.u‖ ≤ 1 := mat_norm_le_one _
      have hle : ((p : ℝ)⁻¹) ^ (k + 1) * ((p : ℝ)⁻¹) ^ (k + 1) ≤ ((p : ℝ)⁻¹) ^ (k + 2) := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one mat_p_inv_nonneg mat_p_inv_lt_one.le (by omega)
      calc ‖(seq k * seq k - seq k) * (seq k * seq k - seq k) *
              ((4 : ℤ_[p]) • (seq k * seq k - seq k) - (3 : ℤ_[p]) • S.u)‖
          ≤ ‖(seq k * seq k - seq k) * (seq k * seq k - seq k)‖ * 1 :=
            h1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
        _ = ‖(seq k * seq k - seq k) * (seq k * seq k - seq k)‖ := mul_one _
        _ ≤ ‖seq k * seq k - seq k‖ * ‖seq k * seq k - seq k‖ := h2
        _ ≤ ((p : ℝ)⁻¹) ^ (k + 1) * ((p : ℝ)⁻¹) ^ (k + 1) :=
            mul_le_mul ih ih (norm_nonneg _) (pow_nonneg mat_p_inv_nonneg _)
        _ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := hle
  have hdist_step : ∀ k, ‖seq (k + 1) - seq k‖ ≤ ((p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ k := by
    intro k
    have hsucc : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k x₀
    rw [hsucc, hstep_diff (seq k) (hseq_mem k)]
    have h1 := mat_norm_mul_le (S.u - (2 : ℤ_[p]) • seq k) (seq k * seq k - seq k)
    have h2 : ‖S.u - (2 : ℤ_[p]) • seq k‖ ≤ 1 := mat_norm_le_one _
    calc ‖(S.u - (2 : ℤ_[p]) • seq k) * (seq k * seq k - seq k)‖
        ≤ 1 * ‖seq k * seq k - seq k‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ = ‖seq k * seq k - seq k‖ := one_mul _
      _ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := hnorm_id k
      _ = ((p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ k := by rw [pow_succ']
  obtain ⟨e, he_lim⟩ := mat_cauchy_limit seq (mat_p_inv_lt_one (p := p)) hdist_step
  have he_mem : e ∈ S.carrier := S.isClosed seq e hseq_mem he_lim
  have he_id : e * e = e := by
    have hpow0 : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mat_p_inv_nonneg (p := p)) (mat_p_inv_lt_one (p := p))).comp
        (Filter.tendsto_add_atTop_nat 1)
    have ht0 := mat_tendsto_zero_of_norm_le hpow0 hnorm_id
    have hmul := mat_tendsto_mul he_lim he_lim
    ext i j
    have h1 := (hmul i j).sub (he_lim i j)
    have h2 : (e * e) i j - e i j = 0 := tendsto_nhds_unique h1 (ht0 i j)
    exact sub_eq_zero.mp h2
  have he_mod : toZModMat e = toZModMat x₀ := by
    have hmod_step : ∀ k, toZModMat (seq k) = toZModMat x₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hdiff_lt : ‖seq (k + 1) - seq k‖ < 1 := by
          calc ‖seq (k + 1) - seq k‖ ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ k := hdist_step k
            _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left
                (pow_le_one₀ mat_p_inv_nonneg mat_p_inv_lt_one.le) mat_p_inv_nonneg
            _ = (p : ℝ)⁻¹ := mul_one _
            _ < 1 := mat_p_inv_lt_one
        have hz := toZModMat_eq_zero_of_norm_lt_one hdiff_lt
        rw [toZModMat_sub, sub_eq_zero] at hz
        rw [hz, ih]
    ext i j
    have hev := (Metric.tendsto_atTop.mp (he_lim i j)) 1 zero_lt_one
    rcases hev with ⟨N, hN⟩
    have hlt : ‖seq N i j - e i j‖ < 1 := by
      simpa [dist_eq_norm] using hN N le_rfl
    have hdvd : (p : ℤ_[p]) ∣ seq N i j - e i j := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
    have hz : PadicInt.toZMod (seq N i j - e i j) = 0 := (toZMod_eq_zero_iff_dvd _).mpr hdvd
    rw [map_sub, sub_eq_zero] at hz
    have hseqN := congrFun (congrFun (hmod_step N) i) j
    simpa [toZModMat] using hz.symm.trans hseqN
  exact ⟨e, he_mem, he_id, he_mod⟩

/-- An idempotent in `S` that is central mod `p` is automatically central in `S`. -/
lemma central_of_mod_central {e : Matrix ι ι ℤ_[p]} (he : e ∈ S.carrier)
    (hid : e * e = e) (hmod : ∀ a ∈ S.carrier, toZModMat (e * a - a * e) = 0) :
    ∀ a ∈ S.carrier, e * a = a * e := by
  have hkill_right : ∀ a ∈ S.carrier, e * a * (S.u - e) = 0 := by
    intro a ha
    have hpow : ∀ k : ℕ, ∃ b ∈ S.carrier, e * a * (S.u - e) = (p : ℤ_[p]) ^ k • b := by
      intro k
      induction k with
      | zero =>
        refine ⟨e * a * (S.u - e), S.mul_mem (S.mul_mem he ha) (S.sub_mem S.u_mem he), by simp⟩
      | succ k ih =>
        rcases ih with ⟨b, hb, hbeq⟩
        have h1 : e * (e * a * (S.u - e)) * (S.u - e) = e * a * (S.u - e) := by
          have hid' : (S.u - e) * (S.u - e) = S.u - e := by
            rw [mul_sub, sub_mul, sub_mul, S.u_mul _ S.u_mem, S.u_mul _ he, S.mul_u _ he, hid]
            abel
          calc e * (e * a * (S.u - e)) * (S.u - e)
              = (e * e) * a * ((S.u - e) * (S.u - e)) := by simp [mul_assoc]
            _ = e * a * (S.u - e) := by rw [hid, hid']
        have h2 : toZModMat (e * b * (S.u - e)) = 0 := by
          have hcomm : e * b * (S.u - e) = (e * b - b * e) * (S.u - e) := by
            have hbe : b * e * (S.u - e) = 0 := by
              rw [mul_sub, S.mul_u _ (S.mul_mem hb he), mul_assoc, hid, sub_self]
            rw [sub_mul, hbe, sub_zero]
          rw [hcomm, toZModMat_mul, hmod b hb, zero_mul]
        rcases (toZModMat_eq_zero_iff_exists_smul _).mp h2 with ⟨c, hc⟩
        have hc_mem : c ∈ S.carrier := S.p_sat c (by
          rw [← hc]; exact S.mul_mem (S.mul_mem he hb) (S.sub_mem S.u_mem he))
        refine ⟨c, hc_mem, ?_⟩
        rw [← h1, hbeq, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, pow_succ]
    have hnorm : ∀ k : ℕ, ‖e * a * (S.u - e)‖ ≤ ((p : ℝ)⁻¹) ^ k := by
      intro k
      rcases hpow k with ⟨b, _, hbeq⟩
      rw [hbeq]
      have hle : ∀ m : ℕ, ∀ B : Matrix ι ι ℤ_[p], ‖(p : ℤ_[p]) ^ m • B‖ ≤ ((p : ℝ)⁻¹) ^ m := by
        intro m B
        induction m with
        | zero => simpa using mat_norm_le_one B
        | succ m ihm =>
          rw [pow_succ', mul_smul, pow_succ']
          exact (mat_norm_p_smul_le _).trans
            (mul_le_mul_of_nonneg_left ihm mat_p_inv_nonneg)
      exact hle k b
    have h0 : ‖e * a * (S.u - e)‖ ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one mat_p_inv_nonneg mat_p_inv_lt_one)
        (Filter.Eventually.of_forall hnorm)
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  have hkill_left : ∀ a ∈ S.carrier, (S.u - e) * a * e = 0 := by
    intro a ha
    have hpow : ∀ k : ℕ, ∃ b ∈ S.carrier, (S.u - e) * a * e = (p : ℤ_[p]) ^ k • b := by
      intro k
      induction k with
      | zero =>
        refine ⟨(S.u - e) * a * e, S.mul_mem (S.mul_mem (S.sub_mem S.u_mem he) ha) he, by simp⟩
      | succ k ih =>
        rcases ih with ⟨b, hb, hbeq⟩
        have h1 : (S.u - e) * ((S.u - e) * a * e) * e = (S.u - e) * a * e := by
          have hid' : (S.u - e) * (S.u - e) = S.u - e := by
            rw [mul_sub, sub_mul, sub_mul, S.u_mul _ S.u_mem, S.u_mul _ he, S.mul_u _ he, hid]
            abel
          calc (S.u - e) * ((S.u - e) * a * e) * e
              = ((S.u - e) * (S.u - e)) * a * (e * e) := by simp [mul_assoc]
            _ = (S.u - e) * a * e := by rw [hid', hid]
        have h2 : toZModMat ((S.u - e) * b * e) = 0 := by
          have hcomm : (S.u - e) * b * e = -((S.u - e) * (e * b - b * e)) := by
            have h3 : (S.u - e) * e = 0 := by rw [sub_mul, S.u_mul _ he, hid, sub_self]
            have h4 : (S.u - e) * (e * b) = 0 := by rw [← mul_assoc, h3, zero_mul]
            rw [mul_sub, h4, zero_sub, neg_neg, mul_assoc]
          rw [hcomm]
          have hneg : toZModMat (-((S.u - e) * (e * b - b * e))) =
              -toZModMat ((S.u - e) * (e * b - b * e)) := by
            unfold toZModMat; exact map_neg _ _
          rw [hneg, toZModMat_mul, hmod b hb, mul_zero, neg_zero]
        rcases (toZModMat_eq_zero_iff_exists_smul _).mp h2 with ⟨c, hc⟩
        have hc_mem : c ∈ S.carrier := S.p_sat c (by
          rw [← hc]; exact S.mul_mem (S.mul_mem (S.sub_mem S.u_mem he) hb) he)
        refine ⟨c, hc_mem, ?_⟩
        rw [← h1, hbeq, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, pow_succ]
    have hnorm : ∀ k : ℕ, ‖(S.u - e) * a * e‖ ≤ ((p : ℝ)⁻¹) ^ k := by
      intro k
      rcases hpow k with ⟨b, _, hbeq⟩
      rw [hbeq]
      have hle : ∀ m : ℕ, ∀ B : Matrix ι ι ℤ_[p], ‖(p : ℤ_[p]) ^ m • B‖ ≤ ((p : ℝ)⁻¹) ^ m := by
        intro m B
        induction m with
        | zero => simpa using mat_norm_le_one B
        | succ m ihm =>
          rw [pow_succ', mul_smul, pow_succ']
          exact (mat_norm_p_smul_le _).trans
            (mul_le_mul_of_nonneg_left ihm mat_p_inv_nonneg)
      exact hle k b
    have h0 : ‖(S.u - e) * a * e‖ ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one mat_p_inv_nonneg mat_p_inv_lt_one)
        (Filter.Eventually.of_forall hnorm)
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  intro a ha
  have hr := hkill_right a ha
  have hl := hkill_left a ha
  rw [mul_sub, S.mul_u _ (S.mul_mem he ha), sub_eq_zero] at hr
  rw [sub_mul, sub_mul, S.u_mul _ ha, sub_eq_zero] at hl
  rw [hr, ← hl]

/-- Geometric series inverse in `S`: if `x ≡ u (mod p)`, then `x` has a two-sided inverse in `S`. -/
lemma exists_inv_of_mod_u {x : Matrix ι ι ℤ_[p]} (hx : x ∈ S.carrier)
    (hmod : toZModMat (S.u - x) = 0) :
    ∃ y ∈ S.carrier, x * y = S.u ∧ y * x = S.u := by
  let w := S.u - x
  have hw_mem : w ∈ S.carrier := S.sub_mem S.u_mem hx
  have hw_norm : ‖w‖ ≤ (p : ℝ)⁻¹ := mat_norm_le_p_inv_of_toZModMat_eq_zero hmod
  let partialSum : ℕ → Matrix ι ι ℤ_[p] := fun k => ∑ j ∈ Finset.range k, S.powU w j
  have hps_mem : ∀ k, partialSum k ∈ S.carrier := fun k =>
    S.sum_mem _ fun j _ => S.powU_mem hw_mem j
  have hdist : ∀ k, ‖partialSum (k + 1) - partialSum k‖ ≤ 1 * ((p : ℝ)⁻¹) ^ k := by
    intro k
    rw [one_mul]
    have hsub : partialSum (k + 1) - partialSum k = S.powU w k := by
      simp [partialSum, Finset.sum_range_succ]
    rw [hsub]
    exact S.norm_powU_le hw_mem mat_p_inv_nonneg mat_p_inv_lt_one.le hw_norm k
  obtain ⟨y, hy_lim⟩ := mat_cauchy_limit partialSum (mat_p_inv_lt_one (p := p)) hdist
  have hy_mem : y ∈ S.carrier := S.isClosed partialSum y hps_mem hy_lim
  have htele_r : ∀ k, x * partialSum k = S.u - S.powU w k := by
    intro k
    have hx_eq : x = S.u - w := by simp [w]
    rw [hx_eq, sub_mul, S.u_mul _ (hps_mem k)]
    have hmul : w * partialSum k = ∑ j ∈ Finset.range k, S.powU w (j + 1) := by
      simp only [partialSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [S.powU_mul_comm_x hw_mem j, powU]
    rw [hmul]
    have hsum_tele : ∀ k, (∑ j ∈ Finset.range k, S.powU w j) -
        (∑ j ∈ Finset.range k, S.powU w (j + 1)) = S.u - S.powU w k := by
      intro k
      induction k with
      | zero => simp [powU]
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have : (∑ j ∈ Finset.range k, S.powU w j + S.powU w k) -
            (∑ j ∈ Finset.range k, S.powU w (j + 1) + S.powU w (k + 1)) =
            ((∑ j ∈ Finset.range k, S.powU w j) - (∑ j ∈ Finset.range k, S.powU w (j + 1))) +
            S.powU w k - S.powU w (k + 1) := by abel
        rw [this, ih]
        abel
    exact hsum_tele k
  have htele_l : ∀ k, partialSum k * x = S.u - S.powU w k := by
    intro k
    have hcomm : partialSum k * x = x * partialSum k := by
      have hx_eq : x = S.u - w := by simp [w]
      rw [hx_eq, mul_sub, sub_mul, S.u_mul _ (hps_mem k), S.mul_u _ (hps_mem k)]
      congr 1
      simp only [partialSum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => (S.powU_mul_comm_x hw_mem j).symm
    rw [hcomm, htele_r k]
  have hpow0 : ∀ i j, Filter.Tendsto (fun k => (S.powU w k) i j) Filter.atTop (nhds 0) :=
    mat_tendsto_zero_of_norm_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mat_p_inv_nonneg (p := p)) (mat_p_inv_lt_one (p := p)))
      (fun k => S.norm_powU_le hw_mem mat_p_inv_nonneg mat_p_inv_lt_one.le hw_norm k)
  have hxy : x * y = S.u := by
    have hmul := mat_tendsto_mul (fun i j => tendsto_const_nhds (x := x i j)) hy_lim
    ext i j
    have ht2 : Filter.Tendsto (fun k => (S.u - S.powU w k) i j) Filter.atTop (nhds (S.u i j)) := by
      simpa using (tendsto_const_nhds (x := S.u i j)).sub (hpow0 i j)
    exact tendsto_nhds_unique (hmul i j) (ht2.congr fun k => by rw [← htele_r k])
  have hyx : y * x = S.u := by
    have hmul := mat_tendsto_mul hy_lim (fun i j => tendsto_const_nhds (x := x i j))
    ext i j
    have ht2 : Filter.Tendsto (fun k => (S.u - S.powU w k) i j) Filter.atTop (nhds (S.u i j)) := by
      simpa using (tendsto_const_nhds (x := S.u i j)).sub (hpow0 i j)
    exact tendsto_nhds_unique (hmul i j) (ht2.congr fun k => by rw [← htele_l k])
  exact ⟨y, hy_mem, hxy, hyx⟩

/-- Corner subring `e * S * e` for an idempotent `e ∈ S`. -/
def corner {e : Matrix ι ι ℤ_[p]} (he : e ∈ S.carrier) (hid : e * e = e) :
    ClosedPadicSubrng p ι where
  carrier := {x ∈ S.carrier | e * x = x ∧ x * e = x}
  u := e
  u_mem := ⟨he, hid, hid⟩
  u_mul := fun _ hx => hx.2.1
  mul_u := fun _ hx => hx.2.2
  zero_mem := ⟨S.zero_mem, mul_zero e, zero_mul e⟩
  add_mem := fun hx hy => ⟨S.add_mem hx.1 hy.1,
    by rw [mul_add, hx.2.1, hy.2.1], by rw [add_mul, hx.2.2, hy.2.2]⟩
  neg_mem := fun hx => ⟨S.neg_mem hx.1,
    by rw [mul_neg, hx.2.1], by rw [neg_mul, hx.2.2]⟩
  mul_mem := fun hx hy => ⟨S.mul_mem hx.1 hy.1,
    by rw [← mul_assoc, hx.2.1], by rw [mul_assoc, hy.2.2]⟩
  smul_mem := fun c _ hx => ⟨S.smul_mem c hx.1,
    by rw [Matrix.mul_smul, hx.2.1], by rw [Matrix.smul_mul, hx.2.2]⟩
  isClosed := fun seq a hseq hlim => by
    refine ⟨S.isClosed seq a (fun k => (hseq k).1) hlim, ?_, ?_⟩
    · ext i j
      have h1 := mat_tendsto_mul (fun i j => tendsto_const_nhds (x := e i j)) hlim i j
      exact tendsto_nhds_unique h1 ((hlim i j).congr fun k => by rw [(hseq k).2.1])
    · ext i j
      have h1 := mat_tendsto_mul hlim (fun i j => tendsto_const_nhds (x := e i j)) i j
      exact tendsto_nhds_unique h1 ((hlim i j).congr fun k => by rw [(hseq k).2.2])
  p_sat := fun x hx => by
    have hxS : x ∈ S.carrier := S.p_sat x hx.1
    have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    refine ⟨hxS, ?_, ?_⟩
    · ext i j
      have h := congrFun (congrFun hx.2.1 i) j
      simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hp_ne h
    · ext i j
      have h := congrFun (congrFun hx.2.2 i) j
      simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hp_ne h

/-- Lifting a finite complete set of orthogonal idempotents from `S / pS` to `S`. -/
lemma lift_orthog_idemps : ∀ (m : ℕ) (S : ClosedPadicSubrng p ι) (xs : Fin m → Matrix ι ι ℤ_[p]),
    (∀ a, xs a ∈ S.carrier) →
    (∀ a, toZModMat (xs a * xs a) = toZModMat (xs a)) →
    (∀ a b, a ≠ b → toZModMat (xs a * xs b) = 0) →
    toZModMat (∑ a, xs a) = toZModMat S.u →
    ∃ es : Fin m → Matrix ι ι ℤ_[p],
      (∀ a, es a ∈ S.carrier) ∧
      (∀ a, es a * es a = es a) ∧
      (∀ a b, a ≠ b → es a * es b = 0) ∧
      ∑ a, es a = S.u ∧
      (∀ a, toZModMat (es a) = toZModMat (xs a))
  | 0, S, xs, _, _, _, hsum => by
    have hu0 : S.u = 0 := S.eq_zero_of_idemp_of_mod_zero S.u_mem (S.u_mul _ S.u_mem)
      (by simpa [toZModMat_zero] using hsum.symm)
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      by simp [hu0], fun a => a.elim0⟩
  | m + 1, S, xs, hmem, hid, horth, hsum => by
    have h0_id : toZModMat (xs 0 * xs 0 - xs 0) = 0 := by
      rw [toZModMat_sub, hid 0, sub_self]
    obtain ⟨e₀, he₀_mem, he₀_id, he₀_mod⟩ := S.lift_idempotent (hmem 0) h0_id
    let u' := S.u - e₀
    have hu'_mem : u' ∈ S.carrier := S.sub_mem S.u_mem he₀_mem
    have hu'_id : u' * u' = u' := by
      simp only [u', mul_sub, sub_mul, S.u_mul _ S.u_mem, S.u_mul _ he₀_mem, S.mul_u _ he₀_mem,
        he₀_id]
      abel
    let S' := S.corner hu'_mem hu'_id
    let xs' : Fin m → Matrix ι ι ℤ_[p] := fun a => u' * xs a.succ * u'
    have hxs'_mem : ∀ a, xs' a ∈ S'.carrier := fun a =>
      ⟨S.mul_mem (S.mul_mem hu'_mem (hmem a.succ)) hu'_mem,
       by simp only [xs', ← mul_assoc, hu'_id],
       by simp only [xs', mul_assoc, hu'_id]⟩
    have hxs'_mod : ∀ a, toZModMat (xs' a) = toZModMat (xs a.succ) := fun a => by
      have hne : (0 : Fin (m + 1)) ≠ a.succ := (Fin.succ_ne_zero a).symm
      have h1 : toZModMat (u' * xs a.succ) = toZModMat (xs a.succ) := by
        simp only [u', sub_mul, S.u_mul _ (hmem a.succ), toZModMat_sub, toZModMat_mul, he₀_mod]
        rw [← toZModMat_mul, horth 0 a.succ hne, sub_zero]
      have h2 : toZModMat (xs a.succ * u') = toZModMat (xs a.succ) := by
        simp only [u', mul_sub, S.mul_u _ (hmem a.succ), toZModMat_sub, toZModMat_mul, he₀_mod]
        rw [← toZModMat_mul, horth a.succ 0 hne.symm, sub_zero]
      rw [show xs' a = (u' * xs a.succ) * u' from rfl, toZModMat_mul, h1, ← toZModMat_mul, h2]
    have hxs'_id : ∀ a, toZModMat (xs' a * xs' a) = toZModMat (xs' a) := fun a => by
      rw [toZModMat_mul, hxs'_mod a, ← toZModMat_mul, hid a.succ]
    have hxs'_orth : ∀ a b, a ≠ b → toZModMat (xs' a * xs' b) = 0 := fun a b hab => by
      rw [toZModMat_mul, hxs'_mod a, hxs'_mod b, ← toZModMat_mul]
      exact horth a.succ b.succ (fun h => hab (Fin.succ_inj.mp h))
    have hxs'_sum : toZModMat (∑ a : Fin m, xs' a) = toZModMat S'.u := by
      have hsum' : toZModMat (xs 0) + toZModMat (∑ a : Fin m, xs a.succ) = toZModMat S.u := by
        rw [← toZModMat_add, ← Fin.sum_univ_succ]; exact hsum
      have heq : toZModMat (∑ a : Fin m, xs' a) = toZModMat (∑ a : Fin m, xs a.succ) := by
        simp only [toZModMat, map_sum]
        refine Finset.sum_congr rfl fun a _ => hxs'_mod a
      rw [heq]
      change _ = toZModMat (S.u - e₀)
      rw [toZModMat_sub, he₀_mod, ← hsum']
      abel
    obtain ⟨es', hes'_mem, hes'_id, hes'_orth, hes'_sum, hes'_mod⟩ :=
      lift_orthog_idemps m S' xs' hxs'_mem hxs'_id hxs'_orth hxs'_sum
    let es : Fin (m + 1) → Matrix ι ι ℤ_[p] := Fin.cons e₀ es'
    have he₀_u' : e₀ * u' = 0 := by
      simp only [u', mul_sub, S.mul_u _ he₀_mem, he₀_id, sub_self]
    have hu'_e₀ : u' * e₀ = 0 := by
      simp only [u', sub_mul, S.u_mul _ he₀_mem, he₀_id, sub_self]
    refine ⟨es, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; refine Fin.cases he₀_mem (fun b => (hes'_mem b).1) a
    · intro a; refine Fin.cases he₀_id hes'_id a
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact (hab rfl).elim
        | succ b' =>
          change e₀ * es' b' = 0
          rw [← (hes'_mem b').2.1, ← mul_assoc, he₀_u', zero_mul]
      | succ a' =>
        induction b using Fin.cases with
        | zero =>
          change es' a' * e₀ = 0
          rw [← (hes'_mem a').2.2, mul_assoc, hu'_e₀, mul_zero]
        | succ b' =>
          exact hes'_orth a' b' (fun h => hab (congrArg Fin.succ h))
    · rw [Fin.sum_univ_succ]
      change e₀ + ∑ a : Fin m, es' a = S.u
      rw [hes'_sum]
      change e₀ + (S.u - e₀) = S.u
      abel
    · intro a
      refine Fin.cases he₀_mod (fun b => ?_) a
      change toZModMat (es' b) = toZModMat (xs b.succ)
      rw [hes'_mod b, hxs'_mod b]

end ClosedPadicSubrng

/-! Module 3: Commutative field lift from `T / pT ≃ k` -/

lemma padic_field_lift {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : ClosedPadicSubrng p ι) {k : Type} [Field k] [Fintype k] [Algebra (ZMod p) k]
    (π : T.carrier → k)
    (hπ_add : ∀ x y : T.carrier, π ⟨x.1 + y.1, T.add_mem x.2 y.2⟩ = π x + π y)
    (hπ_mul : ∀ x y : T.carrier, π ⟨x.1 * y.1, T.mul_mem x.2 y.2⟩ = π x * π y)
    (hπ_u : π ⟨T.u, T.u_mem⟩ = 1)
    (hπ_smul : ∀ (c : ℤ_[p]) (x : T.carrier),
      π ⟨c • x.1, T.smul_mem c x.2⟩ = PadicInt.toZMod c • π x)
    (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ x : T.carrier, π x = 0 ↔ toZModMat x.1 = 0) :
    let f := Module.finrank (ZMod p) k
    ∃ (α : Matrix ι ι ℤ_[p]), α ∈ T.carrier ∧
      (∀ x ∈ T.carrier, ∀ y ∈ T.carrier, x * y = y * x) ∧
      (∀ x ∈ T.carrier, ∃! c : Fin f → ℤ_[p], x = ∑ j : Fin f, c j • T.powU α j) ∧
      (∀ x ∈ T.carrier, toZModMat x ≠ 0 → ∃ y ∈ T.carrier, x * y = T.u ∧ y * x = T.u) := by
  classical
  intro f
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  obtain ⟨⟨α, hα_mem⟩, hα_eq⟩ := hπ_surj (g : k)
  have hπ_zero : π ⟨0, T.zero_mem⟩ = 0 := (hπ_ker ⟨0, T.zero_mem⟩).mpr toZModMat_zero
  have hπ_pow : ∀ j : ℕ, π ⟨T.powU α j, T.powU_mem hα_mem j⟩ = (g : k) ^ j := by
    intro j
    induction j with
    | zero => simpa [ClosedPadicSubrng.powU] using hπ_u
    | succ j ih =>
      simp only [ClosedPadicSubrng.powU, pow_succ]
      rw [hπ_mul ⟨T.powU α j, T.powU_mem hα_mem j⟩ ⟨α, hα_mem⟩, ih, hα_eq]
  have hπ_sum : ∀ {β : Type} (s : Finset β) (v : β → T.carrier),
      π ⟨∑ b ∈ s, (v b).1, T.sum_mem s (fun b _ => (v b).2)⟩ = ∑ b ∈ s, π (v b) := by
    intro β s v
    induction s using Finset.induction_on with
    | empty =>
      have : (⟨∑ b ∈ (∅ : Finset β), (v b).1, T.sum_mem ∅ (fun b _ => (v b).2)⟩ : T.carrier) =
          ⟨0, T.zero_mem⟩ := Subtype.ext (Finset.sum_empty (f := fun b => (v b).1))
      rw [this, hπ_zero, Finset.sum_empty]
    | insert a s ha ih =>
      have h1 : (⟨∑ b ∈ insert a s, (v b).1, T.sum_mem (insert a s) (fun b _ => (v b).2)⟩ : T.carrier) =
          ⟨(v a).1 + ∑ b ∈ s, (v b).1, T.add_mem (v a).2 (T.sum_mem s (fun b _ => (v b).2))⟩ :=
        Subtype.ext (Finset.sum_insert ha)
      have hadd := hπ_add (v a) ⟨∑ b ∈ s, (v b).1, T.sum_mem s (fun b _ => (v b).2)⟩
      rw [h1, hadd, ih, Finset.sum_insert ha]
  have htop : Algebra.adjoin (ZMod p) {(g : k)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact Subalgebra.zero_mem _
    · obtain ⟨m, hm⟩ := hg (Units.mk0 x hx)
      have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
      have hmod_nn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by positivity)
      let n : ℕ := (m % (orderOf g : ℤ)).toNat
      have hn_eq : (n : ℤ) = m % (orderOf g : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hgm : g ^ m = g ^ n := by
        rw [← zpow_natCast, hn_eq, zpow_mod_orderOf]
      have hxm : x = (g : k) ^ n := by
        have := congrArg (fun u : kˣ => (u : k)) (hm.symm.trans hgm)
        simpa using this
      rw [hxm]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n
  let pb : PowerBasis (ZMod p) k :=
    PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral (g : k)) htop
  have hdim : pb.dim = f := by
    have := pb.finrank
    omega
  let bk : Module.Basis (Fin f) (ZMod p) k := pb.basis.reindex (finCongr hdim)
  have hbk_apply : ∀ j : Fin f, bk j = (g : k) ^ (j : ℕ) := by
    intro j
    have hgen : pb.gen = (g : k) := PowerBasis.ofAdjoinEqTop'_gen _ _
    simp [bk, PowerBasis.basis_eq_pow, hgen]
  have hexists : ∀ x ∈ T.carrier, ∃ c : Fin f → ℤ_[p], x = ∑ j : Fin f, c j • T.powU α j := by
    intro x hx
    let digit : T.carrier → (Fin f → ZMod p) := fun r => bk.repr (π r)
    let liftCoeff : (Fin f → ZMod p) → (Fin f → ℤ_[p]) := fun d j => ((d j).val : ℤ_[p])
    have hstep_div : ∀ r : T.carrier,
        ∃ r' : T.carrier, r.1 - ∑ j : Fin f, liftCoeff (digit r) j • T.powU α j = (p : ℤ_[p]) • r'.1 := by
      intro r
      let d := digit r
      let approx : Matrix ι ι ℤ_[p] := ∑ j : Fin f, liftCoeff d j • T.powU α j
      have happrox_mem : approx ∈ T.carrier :=
        T.sum_mem _ fun j _ => T.smul_mem _ (T.powU_mem hα_mem j)
      have hπ_approx : π ⟨approx, happrox_mem⟩ = π r := by
        let vf : Fin f → T.carrier :=
          fun j => ⟨liftCoeff d j • T.powU α j, T.smul_mem _ (T.powU_mem hα_mem j)⟩
        have hsub : (⟨approx, happrox_mem⟩ : T.carrier) =
            ⟨∑ j : Fin f, (vf j).1, T.sum_mem Finset.univ (fun j _ => (vf j).2)⟩ :=
          Subtype.ext rfl
        rw [hsub, hπ_sum Finset.univ vf]
        have hterm : ∀ j : Fin f, π (vf j) = d j • bk j := fun j => by
          have hsm := hπ_smul (liftCoeff d j) ⟨T.powU α j, T.powU_mem hα_mem j⟩
          change π ⟨liftCoeff d j • T.powU α j, T.smul_mem _ (T.powU_mem hα_mem j)⟩ = _
          rw [hsm, hπ_pow j, hbk_apply j]
          congr 1
          simp [liftCoeff, ZMod.natCast_zmod_val]
        simp_rw [hterm]
        exact bk.sum_repr (π r)
      have hdiff_mem : r.1 - approx ∈ T.carrier := T.sub_mem r.2 happrox_mem
      have hdiff_ker : π ⟨r.1 - approx, hdiff_mem⟩ = 0 := by
        have hadd := hπ_add ⟨r.1 - approx, hdiff_mem⟩ ⟨approx, happrox_mem⟩
        have heq : (r.1 - approx) + approx = r.1 := sub_add_cancel r.1 approx
        have h1 : π ⟨r.1 - approx, hdiff_mem⟩ + π ⟨approx, happrox_mem⟩ = π r := by
          rw [← hadd]; congr 1; exact Subtype.ext heq
        rw [hπ_approx] at h1
        exact add_eq_right.mp h1
      have hmod0 : toZModMat (r.1 - approx) = 0 := (hπ_ker _).mp hdiff_ker
      rcases (toZModMat_eq_zero_iff_exists_smul _).mp hmod0 with ⟨B, hB⟩
      exact ⟨⟨B, T.p_sat B (by rw [← hB]; exact hdiff_mem)⟩, hB⟩
    choose nextRem hnextRem using hstep_div
    let rem : ℕ → T.carrier := fun k => nextRem^[k] ⟨x, hx⟩
    let coeffSeq : ℕ → Fin f → ℤ_[p] := fun k j => liftCoeff (digit (rem k)) j
    let partialC : Fin f → ℕ → ℤ_[p] := fun j N => ∑ m ∈ Finset.range N, coeffSeq m j * (p : ℤ_[p]) ^ m
    have hcauchyC : ∀ j : Fin f, CauchySeq (partialC j) := fun j => by
      refine cauchySeq_of_le_geometric ((p : ℝ)⁻¹) 1 mat_p_inv_lt_one fun N => ?_
      rw [dist_comm, dist_eq_norm, one_mul]
      have hsub : partialC j (N + 1) - partialC j N = coeffSeq N j * (p : ℤ_[p]) ^ N := by
        simp [partialC, Finset.sum_range_succ]
      rw [hsub, norm_mul, PadicInt.norm_p_pow]
      have h1 : ‖coeffSeq N j‖ ≤ 1 := PadicInt.norm_le_one _
      calc ‖coeffSeq N j‖ * (p : ℝ) ^ (-(N : ℤ))
          ≤ 1 * (p : ℝ) ^ (-(N : ℤ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((p : ℝ)⁻¹) ^ N := by rw [one_mul, _root_.zpow_neg, zpow_natCast, inv_pow]
    have hlimC : ∀ j : Fin f, ∃ c : ℤ_[p], Filter.Tendsto (partialC j) Filter.atTop (nhds c) :=
      fun j => CompleteSpace.complete (hcauchyC j)
    choose c hc_lim using hlimC
    have hrem_eq : ∀ N : ℕ,
        x - ∑ j : Fin f, partialC j N • T.powU α j = (p : ℤ_[p]) ^ N • (rem N).1 := by
      intro N
      induction N with
      | zero => simp [partialC, rem]
      | succ N ih =>
        have hstep := hnextRem (rem N)
        have hrem_succ : (rem (N + 1)).1 = (nextRem (rem N)).1 := by
          simp [rem, Function.iterate_succ_apply']
        rw [hrem_succ, pow_succ, mul_smul, ← hstep, smul_sub, ← ih]
        have hsum_step :
            ∑ j : Fin f, partialC j (N + 1) • T.powU α j =
            (∑ j : Fin f, partialC j N • T.powU α j) +
            (p : ℤ_[p]) ^ N • ∑ j : Fin f, coeffSeq N j • T.powU α j := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [partialC, Finset.sum_range_succ, add_smul, smul_smul, mul_comm]
        rw [hsum_step]
        abel
    have hpow_le : ∀ m (B : Matrix ι ι ℤ_[p]), ‖(p : ℤ_[p]) ^ m • B‖ ≤ ((p : ℝ)⁻¹) ^ m := by
      intro m B
      induction m with
      | zero => simpa using mat_norm_le_one B
      | succ m ihm =>
        rw [pow_succ', mul_smul, pow_succ']
        exact (mat_norm_p_smul_le _).trans (mul_le_mul_of_nonneg_left ihm mat_p_inv_nonneg)
    have hlim_rhs : ∀ i j, Filter.Tendsto (fun N => ((p : ℤ_[p]) ^ N • (rem N).1) i j)
        Filter.atTop (nhds 0) :=
      mat_tendsto_zero_of_norm_le
        (tendsto_pow_atTop_nhds_zero_of_lt_one (mat_p_inv_nonneg (p := p)) (mat_p_inv_lt_one (p := p)))
        (fun N => hpow_le N (rem N).1)
    have hzero : x - ∑ j : Fin f, c j • T.powU α j = 0 := by
      ext a b
      have hlim_lhs : Filter.Tendsto (fun N => (x - ∑ j : Fin f, partialC j N • T.powU α j) a b)
          Filter.atTop (nhds ((x - ∑ j : Fin f, c j • T.powU α j) a b)) := by
        simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine tendsto_const_nhds.sub (tendsto_finset_sum Finset.univ fun j _ => ?_)
        exact (hc_lim j).mul tendsto_const_nhds
      exact tendsto_nhds_unique hlim_lhs ((hlim_rhs a b).congr fun N => by rw [← hrem_eq N])
    exact ⟨c, sub_eq_zero.mp hzero⟩
  have huniq : ∀ c : Fin f → ℤ_[p], (∑ j : Fin f, c j • T.powU α j) = 0 → ∀ j, c j = 0 := by
    intro c hc
    by_contra hne
    push_neg at hne
    have hne_set : (Finset.univ.filter fun j : Fin f => c j ≠ 0).Nonempty := by
      rcases hne with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
      Finset.exists_max_image _ (fun j => ‖c j‖) hne_set
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hnorm_pos : 0 < ‖c j₀‖ := norm_pos_iff.mpr hj₀_ne
    have hdiv : ∀ j : Fin f, ∃ d : ℤ_[p], c j = c j₀ * d := fun j => by
      by_cases hcj : c j = 0
      · exact ⟨0, by simp [hcj]⟩
      · have hle : ‖c j‖ ≤ ‖c j₀‖ := hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
        have hposQ : 0 < ‖(c j₀ : ℚ_[p])‖ := by rw [← PadicInt.norm_def]; exact hnorm_pos
        have hleQ : ‖(c j : ℚ_[p])‖ ≤ ‖(c j₀ : ℚ_[p])‖ := by
          rw [← PadicInt.norm_def, ← PadicInt.norm_def]; exact hle
        have hq_le : ‖(c j : ℚ_[p]) / (c j₀ : ℚ_[p])‖ ≤ 1 := by
          rw [norm_div, div_le_one hposQ]; exact hleQ
        let d : ℤ_[p] := ⟨(c j : ℚ_[p]) / (c j₀ : ℚ_[p]), hq_le⟩
        refine ⟨d, ?_⟩
        apply Subtype.ext
        change (c j : ℚ_[p]) = (c j₀ : ℚ_[p]) * ((c j : ℚ_[p]) / (c j₀ : ℚ_[p]))
        have hneQ : (c j₀ : ℚ_[p]) ≠ 0 := fun h => hj₀_ne (Subtype.ext h)
        exact (mul_div_cancel₀ _ hneQ).symm
    choose d hd using hdiv
    have hdj₀ : d j₀ = 1 := mul_left_cancel₀ hj₀_ne (by rw [← hd j₀, mul_one])
    have hsum_d : ∑ j : Fin f, d j • T.powU α j = 0 := by
      have hmul0 : c j₀ • ∑ j : Fin f, d j • T.powU α j = 0 := by
        rw [Finset.smul_sum]
        have : ∑ j : Fin f, c j₀ • (d j • T.powU α j) = ∑ j : Fin f, c j • T.powU α j := by
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← hd j]
        rw [this, hc]
      ext a b
      have hab := congrFun (congrFun hmul0 a) b
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hab
      exact (mul_eq_zero.mp hab).resolve_left hj₀_ne
    have hπ0 : ∑ j : Fin f, PadicInt.toZMod (d j) • bk j = 0 := by
      let vd : Fin f → T.carrier :=
        fun j => ⟨d j • T.powU α j, T.smul_mem _ (T.powU_mem hα_mem j)⟩
      have h1 := hπ_sum Finset.univ vd
      have h2 : (⟨∑ j : Fin f, (vd j).1, T.sum_mem Finset.univ (fun j _ => (vd j).2)⟩ : T.carrier) =
          ⟨0, T.zero_mem⟩ := Subtype.ext hsum_d
      have heq_sum : ∑ j : Fin f, PadicInt.toZMod (d j) • bk j = ∑ j : Fin f, π (vd j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsm := hπ_smul (d j) ⟨T.powU α j, T.powU_mem hα_mem j⟩
        change PadicInt.toZMod (d j) • bk j = π ⟨d j • T.powU α j, T.smul_mem _ (T.powU_mem hα_mem j)⟩
        rw [hsm, hπ_pow j, hbk_apply j]
      rw [heq_sum, ← h1, h2, hπ_zero]
    have hdj₀_zero : PadicInt.toZMod (d j₀) = 0 :=
      Fintype.linearIndependent_iff.mp bk.linearIndependent _ hπ0 j₀
    rw [hdj₀, map_one] at hdj₀_zero
    exact one_ne_zero hdj₀_zero
  have hcomm : ∀ x ∈ T.carrier, ∀ y ∈ T.carrier, x * y = y * x := by
    intro x hx y hy
    obtain ⟨cx, rfl⟩ := hexists x hx
    obtain ⟨cy, rfl⟩ := hexists y hy
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (cx i) (cy j), ← T.powU_add hα_mem, ← T.powU_add hα_mem, add_comm]
  have hinv : ∀ x ∈ T.carrier, toZModMat x ≠ 0 → ∃ y ∈ T.carrier, x * y = T.u ∧ y * x = T.u := by
    intro x hx hmod
    have hπx : π ⟨x, hx⟩ ≠ 0 := fun h => hmod ((hπ_ker ⟨x, hx⟩).mp h)
    obtain ⟨⟨z, hz⟩, hπz⟩ := hπ_surj (π ⟨x, hx⟩)⁻¹
    have hxz_mod : toZModMat (T.u - x * z) = 0 := by
      rw [← hπ_ker ⟨T.u - x * z, T.sub_mem T.u_mem (T.mul_mem hx hz)⟩]
      have hadd := hπ_add ⟨T.u - x * z, T.sub_mem T.u_mem (T.mul_mem hx hz)⟩
        ⟨x * z, T.mul_mem hx hz⟩
      have heq : (T.u - x * z) + x * z = T.u := sub_add_cancel _ _
      have h1 : π ⟨T.u - x * z, T.sub_mem T.u_mem (T.mul_mem hx hz)⟩ +
          π ⟨x * z, T.mul_mem hx hz⟩ = 1 := by
        rw [← hadd, ← hπ_u]; congr 1; exact Subtype.ext heq
      rw [hπ_mul ⟨x, hx⟩ ⟨z, hz⟩, hπz, mul_inv_cancel₀ hπx] at h1
      exact add_eq_right.mp h1
    obtain ⟨w, hw, hmul1, hmul2⟩ := T.exists_inv_of_mod_u (T.mul_mem hx hz) hxz_mod
    refine ⟨z * w, T.mul_mem hz hw, ?_, ?_⟩
    · rw [← mul_assoc, hmul1]
    · rw [hcomm (z * w) (T.mul_mem hz hw) x hx, ← mul_assoc, hmul1]
  refine ⟨α, hα_mem, hcomm, fun x hx => ?_, hinv⟩
  obtain ⟨c, hc⟩ := hexists x hx
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have hdiff : ∑ j : Fin f, (c' j - c j) • T.powU α j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hc', ← hc, sub_self]
  funext j
  exact sub_eq_zero.mp (huniq _ hdiff j)

/-! Module 7 helper: Idempotent matrix over `ℤ_[p]` has equal `ℚ_[p]`-rank and `ZMod p`-rank -/

lemma idempotent_finrank_padic_eq_zmod_aux {p : ℕ} [Fact p.Prime] {n : ℕ}
    (C U Uinv : Mat n ℤ_[p]) (P : Fin n → Prop) [DecidablePred P]
    (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (hconj : Uinv * C * U = Matrix.diagonal (fun i : Fin n => if P i then (1 : ℤ_[p]) else 0))
    (K : Type) [Field K] (φ : ℤ_[p] →+* K) :
    Module.finrank K (LinearMap.range (φ.mapMatrix C).mulVecLin) =
      (Finset.univ.filter P).card := by
  let D : Mat n ℤ_[p] := Matrix.diagonal fun i : Fin n => if P i then (1 : ℤ_[p]) else 0
  let U' := φ.mapMatrix U
  let Uinv' := φ.mapMatrix Uinv
  let C' := φ.mapMatrix C
  let D' := φ.mapMatrix D
  have h1 : U' * Uinv' = 1 := by rw [← map_mul, hUUinv, map_one]
  have h2 : Uinv' * U' = 1 := by rw [← map_mul, hUinvU, map_one]
  have hconj' : Uinv' * C' * U' = D' := by rw [← map_mul, ← map_mul, hconj]
  have hCU' : C' * U' = U' * D' := by
    calc C' * U' = (U' * Uinv') * (C' * U') := by rw [h1, one_mul]
      _ = U' * (Uinv' * C' * U') := by simp [mul_assoc]
      _ = U' * D' := by rw [hconj']
  have hDUinv' : D' * Uinv' = Uinv' * C' := by
    calc D' * Uinv' = (Uinv' * C' * U') * Uinv' := by rw [hconj']
      _ = Uinv' * C' * (U' * Uinv') := by simp [mul_assoc]
      _ = Uinv' * C' := by rw [h1, mul_one]
  let eD : LinearMap.range D'.mulVecLin ≃ₗ[K] LinearMap.range C'.mulVecLin :=
    LinearEquiv.ofLinear
      { toFun := fun v => ⟨U'.mulVec v.1, by
          rcases v.2 with ⟨x, hx⟩
          refine ⟨U'.mulVec x, ?_⟩
          simp only [mulVecLin_apply, mulVec_mulVec, ← hx, hCU']⟩
        map_add' := fun x y => Subtype.ext (by
          change U'.mulVec (x.1 + y.1) = U'.mulVec x.1 + U'.mulVec y.1; exact mulVec_add _ _ _)
        map_smul' := fun c x => Subtype.ext (by
          change U'.mulVec (c • x.1) = c • U'.mulVec x.1; exact mulVec_smul _ _ _) }
      { toFun := fun v => ⟨Uinv'.mulVec v.1, by
          rcases v.2 with ⟨x, hx⟩
          refine ⟨Uinv'.mulVec x, ?_⟩
          simp only [mulVecLin_apply, mulVec_mulVec, ← hx, hDUinv']⟩
        map_add' := fun x y => Subtype.ext (by
          change Uinv'.mulVec (x.1 + y.1) = Uinv'.mulVec x.1 + Uinv'.mulVec y.1; exact mulVec_add _ _ _)
        map_smul' := fun c x => Subtype.ext (by
          change Uinv'.mulVec (c • x.1) = c • Uinv'.mulVec x.1; exact mulVec_smul _ _ _) }
      (by ext v i; simp [mulVec_mulVec, h1])
      (by ext v i; simp [mulVec_mulVec, h2])
  rw [← LinearEquiv.finrank_eq eD]
  have hD'_eq : D' = Matrix.diagonal (fun i : Fin n => if P i then (1 : K) else 0) := by
    ext i j
    simp only [D', D, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  let ιP := {i : Fin n // P i}
  let eR : LinearMap.range D'.mulVecLin ≃ₗ[K] (ιP → K) :=
    LinearEquiv.ofLinear
      { toFun := fun v i => v.1 i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun w => ⟨fun i => if h : P i then w ⟨i, h⟩ else 0, by
          refine ⟨fun i => if h : P i then w ⟨i, h⟩ else 0, ?_⟩
          ext i
          simp only [mulVecLin_apply, hD'_eq, Matrix.mulVec_diagonal]
          split_ifs <;> simp⟩
        map_add' := fun w1 w2 => Subtype.ext (by ext i; by_cases h : P i <;> simp [h])
        map_smul' := fun c w => Subtype.ext (by ext i; by_cases h : P i <;> simp [h]) }
      (by ext w i; simp [i.2])
      (by
        ext v i
        rcases v with ⟨_, ⟨x, rfl⟩⟩
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, mulVecLin_apply, hD'_eq, Matrix.mulVec_diagonal]
        split_ifs <;> simp)
  rw [LinearEquiv.finrank_eq eR, Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_subtype P

lemma idempotent_finrank_padic_eq_zmod {p : ℕ} [Fact p.Prime] {n : ℕ}
    (C : Mat n ℤ_[p]) (hC : C * C = C) :
    let CQ : Mat n ℚ_[p] := (PadicInt.Coe.ringHom).mapMatrix C
    let CF : Mat n (ZMod p) := PadicInt.toZMod.mapMatrix C
    Module.finrank ℚ_[p] (LinearMap.range CQ.mulVecLin) =
      Module.finrank (ZMod p) (LinearMap.range CF.mulVecLin) := by
  classical
  intro CQ CF
  let M : Submodule ℤ_[p] (Fin n → ℤ_[p]) := LinearMap.range C.mulVecLin
  let N : Submodule ℤ_[p] (Fin n → ℤ_[p]) := LinearMap.ker C.mulVecLin
  have hcompl : IsCompl M N := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨y, rfl⟩, hx⟩
      change C.mulVec (C.mulVec y) = 0 at hx
      rw [mulVec_mulVec, hC] at hx
      exact hx
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = C.mulVec x + (x - C.mulVec x) := by abel
      rw [hx]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      change C.mulVec (x - C.mulVec x) = 0
      rw [mulVec_sub, mulVec_mulVec, hC, sub_self]
  haveI : Module.Free ℤ_[p] M := Module.free_of_finite_type_torsion_free'
  haveI : Module.Free ℤ_[p] N := Module.free_of_finite_type_torsion_free'
  let bM := Module.Free.chooseBasis ℤ_[p] M
  let bN := Module.Free.chooseBasis ℤ_[p] N
  let ιM := Module.Free.ChooseBasisIndex ℤ_[p] M
  let ιN := Module.Free.ChooseBasisIndex ℤ_[p] N
  haveI : Fintype ιM := Module.Free.ChooseBasisIndex.fintype ℤ_[p] M
  haveI : Fintype ιN := Module.Free.ChooseBasisIndex.fintype ℤ_[p] N
  let eMN : (M × N) ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]) := Submodule.prodEquivOfIsCompl M N hcompl
  let bSum : Module.Basis (ιM ⊕ ιN) ℤ_[p] (Fin n → ℤ_[p]) := (bM.prod bN).map eMN
  have hcard : Fintype.card (ιM ⊕ ιN) = n := by
    have := Module.finrank_eq_card_basis bSum
    simpa [Module.finrank_fin_fun] using this.symm
  let σ : ιM ⊕ ιN ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let bFin : Module.Basis (Fin n) ℤ_[p] (Fin n → ℤ_[p]) := bSum.reindex σ
  have hbFin_act : ∀ j : Fin n,
      C.mulVec (bFin j) = (if (σ.symm j).isLeft then (1 : ℤ_[p]) else 0) • bFin j := by
    intro j
    have hval : bFin j = eMN ((bM.prod bN) (σ.symm j)) := by
      simp only [bFin, bSum, Module.Basis.reindex_apply, Module.Basis.map_apply]
    cases hσ : σ.symm j with
    | inl m =>
      simp only [Sum.isLeft_inl, ↓reduceIte, one_smul]
      have hbm : bFin j = (bM m : Fin n → ℤ_[p]) := by
        rw [hval, hσ]
        change (eMN ((bM.prod bN) (Sum.inl m))) = (bM m : Fin n → ℤ_[p])
        rw [Module.Basis.prod_apply]
        change (bM m : Fin n → ℤ_[p]) + (0 : Fin n → ℤ_[p]) = (bM m : Fin n → ℤ_[p])
        exact add_zero _
      rw [hbm]
      rcases (bM m).2 with ⟨y, hy⟩
      rw [← hy, mulVecLin_apply, mulVec_mulVec, hC]
    | inr t =>
      simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, zero_smul]
      have hbn : bFin j = (bN t : Fin n → ℤ_[p]) := by
        rw [hval, hσ]
        change (eMN ((bM.prod bN) (Sum.inr t))) = (bN t : Fin n → ℤ_[p])
        rw [Module.Basis.prod_apply]
        change (0 : Fin n → ℤ_[p]) + (bN t : Fin n → ℤ_[p]) = (bN t : Fin n → ℤ_[p])
        exact zero_add _
      rw [hbn]
      exact (bN t).2
  let U : Mat n ℤ_[p] := (Pi.basisFun ℤ_[p] (Fin n)).toMatrix bFin
  let Uinv : Mat n ℤ_[p] := bFin.toMatrix (Pi.basisFun ℤ_[p] (Fin n))
  have hUUinv : U * Uinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hUinvU : Uinv * U = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  let D : Mat n ℤ_[p] :=
    Matrix.diagonal fun i : Fin n => if (σ.symm i).isLeft = true then (1 : ℤ_[p]) else 0
  have hconj : Uinv * C * U = D := by
    have hCU : C * U = U * D := by
      ext a j
      have h1 : (C * U) a j = (C.mulVec (bFin j)) a := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => by simp [U, Module.Basis.toMatrix_apply]
      rw [h1, hbFin_act j, Matrix.mul_diagonal]
      simp only [U, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
    calc Uinv * C * U = Uinv * (C * U) := by rw [mul_assoc]
      _ = Uinv * (U * D) := by rw [hCU]
      _ = (Uinv * U) * D := by rw [← mul_assoc]
      _ = D := by rw [hUinvU, one_mul]
  rw [idempotent_finrank_padic_eq_zmod_aux C U Uinv (fun i => (σ.symm i).isLeft = true)
        hUUinv hUinvU hconj ℚ_[p] PadicInt.Coe.ringHom,
      idempotent_finrank_padic_eq_zmod_aux C U Uinv (fun i => (σ.symm i).isLeft = true)
        hUUinv hUinvU hconj (ZMod p) PadicInt.toZMod]

end PadicToolkit

lemma semisimple_isotypic_decomp {k : Type} [Field k] {R : Type} [Ring R] [Algebra k R]
    {M : Type} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [IsSemisimpleModule R M] [Module.Finite k M] :
    ∃ (r : ℕ) (S : Fin r → Submodule R M) (e : Fin r → ℕ),
      (∀ i, 0 < e i) ∧
      (∀ i, IsSimpleModule R (S i)) ∧
      (∀ i j, i ≠ j → IsEmpty (S i ≃ₗ[R] S j)) ∧
      Nonempty (M ≃ₗ[R] ((i : Fin r) → Fin (e i) → S i)) := by
  classical
  haveI : Module.Finite R M := Module.Finite.of_restrictScalars_finite k R M
  obtain ⟨N, T, e0, hT⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (R := R) (M := M)
  let rel : Fin N → Fin N → Prop := fun a b => Nonempty (T a ≃ₗ[R] T b)
  let setoidN : Setoid (Fin N) :=
    { r := rel
      iseqv :=
        { refl := fun a => ⟨LinearEquiv.refl R (T a)⟩
          symm := fun ⟨e⟩ => ⟨e.symm⟩
          trans := fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩ } }
  let Q := Quotient setoidN
  haveI : Fintype Q := Quotient.fintype setoidN
  let r := Fintype.card Q
  let qEquiv : Fin r ≃ Q := (Fintype.equivFin Q).symm
  let rep : Fin r → Fin N := fun i => (qEquiv i).out
  let S : Fin r → Submodule R M := fun i => T (rep i)
  let cls : Fin r → Finset (Fin N) :=
    fun i => Finset.univ.filter fun a => Quotient.mk setoidN a = qEquiv i
  let e : Fin r → ℕ := fun i => (cls i).card
  have hrep_mem : ∀ i : Fin r, rep i ∈ cls i := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq (qEquiv i)⟩
  have he_pos : ∀ i : Fin r, 0 < e i := fun i => Finset.card_pos.mpr ⟨rep i, hrep_mem i⟩
  have hS_simple : ∀ i : Fin r, IsSimpleModule R (S i) := fun i => hT (rep i)
  have hS_noniso : ∀ i j : Fin r, i ≠ j → IsEmpty (S i ≃ₗ[R] S j) := by
    intro i j hij
    refine ⟨fun iso => hij ?_⟩
    apply qEquiv.injective
    have hq : Quotient.mk setoidN (rep i) = Quotient.mk setoidN (rep j) :=
      Quotient.sound ⟨iso⟩
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact hq
  let clsIdx : Fin N → Fin r := fun a => qEquiv.symm (Quotient.mk setoidN a)
  have hmem_cls : ∀ a : Fin N, a ∈ cls (clsIdx a) := fun a =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [clsIdx]⟩
  have hclsIdx_of_mem : ∀ {i : Fin r} {a : Fin N}, a ∈ cls i → clsIdx a = i := fun {i a} ha => by
    have := (Finset.mem_filter.mp ha).2
    simp [clsIdx, this]
  -- Direct isomorphism T a ≃ₗ[R] S i whenever a ∈ cls i (zero dependent casts!)
  have hiso_mem : ∀ (i : Fin r) (a : Fin N), a ∈ cls i → Nonempty (T a ≃ₗ[R] S i) := fun i a ha => by
    have hq : Quotient.mk setoidN a = Quotient.mk setoidN (rep i) := by
      rw [(Finset.mem_filter.mp ha).2, Quotient.out_eq]
    exact Quotient.exact hq
  let isoM : ∀ (i : Fin r) (a : {x : Fin N // x ∈ cls i}), T a.1 ≃ₗ[R] S i :=
    fun i a => Classical.choice (hiso_mem i a.1 a.2)
  let clsEquiv : ∀ i : Fin r, {a : Fin N // a ∈ cls i} ≃ Fin (e i) :=
    fun i => (cls i).equivFin
  let e1 : (Π₀ a : Fin N, T a) ≃ₗ[R] ((a : Fin N) → T a) :=
    DFinsupp.linearEquivFunOnFintype (R := R) (M := fun a => T a)
  let e2 : ((a : Fin N) → T a) ≃ₗ[R] ((i : Fin r) → Fin (e i) → S i) :=
    { toFun := fun f i m =>
        let a := (clsEquiv i).symm m
        isoM i a (f a.1)
      invFun := fun g a =>
        (isoM (clsIdx a) ⟨a, hmem_cls a⟩).symm (g (clsIdx a) (clsEquiv (clsIdx a) ⟨a, hmem_cls a⟩))
      map_add' := fun f1 f2 => by funext i m; exact map_add (isoM i ((clsEquiv i).symm m)) _ _
      map_smul' := fun c f => by funext i m; exact map_smul (isoM i ((clsEquiv i).symm m)) c _
      left_inv := fun f => by
        funext a
        have h1 : (clsEquiv (clsIdx a)).symm (clsEquiv (clsIdx a) ⟨a, hmem_cls a⟩) =
            ⟨a, hmem_cls a⟩ := (clsEquiv (clsIdx a)).symm_apply_apply _
        change (isoM (clsIdx a) ⟨a, hmem_cls a⟩).symm
          ((isoM (clsIdx a) ((clsEquiv (clsIdx a)).symm (clsEquiv (clsIdx a) ⟨a, hmem_cls a⟩)))
            (f ((clsEquiv (clsIdx a)).symm (clsEquiv (clsIdx a) ⟨a, hmem_cls a⟩)).1)) = f a
        rw [h1]
        exact LinearEquiv.symm_apply_apply _ _
      right_inv := fun g => by
        funext i m
        let a : {x : Fin N // x ∈ cls i} := (clsEquiv i).symm m
        have hidx : clsIdx a.1 = i := hclsIdx_of_mem a.2
        have hsub : ∀ (j : Fin r) (hj : j = i) (ha : a.1 ∈ cls j),
            (isoM i a) ((isoM j ⟨a.1, ha⟩).symm (g j (clsEquiv j ⟨a.1, ha⟩))) = g i m := by
          intro j hj ha
          subst hj
          rw [LinearEquiv.apply_symm_apply]
          simp [a]
        exact hsub (clsIdx a.1) hidx (hmem_cls a.1) }
  exact ⟨r, S, e, he_pos, hS_simple, hS_noniso, ⟨e0.trans (e1.trans e2)⟩⟩

/-! Module 4b: Endomorphism algebra of `Π i, Fin (e i) → S i` -/

noncomputable def endAlgEquivPiMatrix {k : Type} [Field k] {R : Type} [Ring R] [Algebra k R]
    {r : ℕ} {S : Fin r → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)]
    [∀ i, Module R (S i)] [∀ i, IsScalarTower k R (S i)]
    (hS : ∀ i, IsSimpleModule R (S i))
    (hnoniso : ∀ i j, i ≠ j → IsEmpty (S i ≃ₗ[R] S j))
    (e : Fin r → ℕ) :
    Module.End R ((i : Fin r) → Fin (e i) → S i) ≃ₐ[k]
      ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (Module.End R (S i))) := by
  classical
  let M := (i : Fin r) → Fin (e i) → S i
  let inj (i : Fin r) (a : Fin (e i)) : S i →ₗ[R] M :=
    { toFun := fun x => Pi.single i (Pi.single a x)
      map_add' := fun x y => by
        ext j b
        change (Pi.single i (Pi.single a (x + y)) : M) j b =
          (Pi.single i (Pi.single a x) : M) j b + (Pi.single i (Pi.single a y) : M) j b
        by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, Pi.single_add]; rfl
        · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji]; simp
      map_smul' := fun c x => by
        ext j b
        change (Pi.single i (Pi.single a (c • x)) : M) j b =
          c • (Pi.single i (Pi.single a x) : M) j b
        by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_smul]; rfl
        · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji]; simp }
  let proj (i : Fin r) (a : Fin (e i)) : M →ₗ[R] S i :=
    { toFun := fun v => v i a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hvanish : ∀ (f : Module.End R M) (i j : Fin r), i ≠ j →
      ∀ (a : Fin (e i)) (b : Fin (e j)) (x : S i), (f (inj i a x)) j b = 0 := by
    intro f i j hij a b x
    let g : S i →ₗ[R] S j := (proj j b).comp (f.comp (inj i a))
    have hg0 : g = 0 := by
      by_contra hne
      haveI := hS i
      haveI := hS j
      have hbij := LinearMap.bijective_of_ne_zero hne
      exact (hnoniso i j hij).false (LinearEquiv.ofBijective g hbij)
    exact congrArg (fun l : S i →ₗ[R] S j => l x) hg0
  have hdecomp : ∀ (v : M), v = ∑ i : Fin r, ∑ a : Fin (e i), inj i a (v i a) := by
    intro v; funext i a
    symm
    rw [Finset.sum_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
      · change (Pi.single i (Pi.single a (v i a)) : M) i a = v i a
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · intro b _ hba
        change (Pi.single i (Pi.single b (v i b)) : M) i a = 0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hba.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hji
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      change (Pi.single j (Pi.single b (v j b)) : M) i a = 0
      rw [Pi.single_eq_of_ne hji.symm]; rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  let toFun : Module.End R M → (i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (Module.End R (S i)) :=
    fun f i => Matrix.of fun a b => (proj i a).comp (f.comp (inj i b))
  let invFun : ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (Module.End R (S i))) → Module.End R M :=
    fun A =>
      { toFun := fun v i a => ∑ b : Fin (e i), A i a b (v i b)
        map_add' := fun v w => by
          funext i a
          change ∑ b : Fin (e i), A i a b (v i b + w i b) =
            (∑ b : Fin (e i), A i a b (v i b)) + ∑ b : Fin (e i), A i a b (w i b)
          simp only [map_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          funext i a
          change ∑ b : Fin (e i), A i a b (c • v i b) = c • ∑ b : Fin (e i), A i a b (v i b)
          simp only [map_smul, Finset.smul_sum] }
  let linEquiv : Module.End R M ≃ₗ[k]
      ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (Module.End R (S i))) :=
    LinearEquiv.ofLinearMap
      { toFun := toFun
        map_add' := fun f g => by ext i a b x; rfl
        map_smul' := fun c f => by ext i a b x; rfl }
      { toFun := invFun
        map_add' := fun A B => LinearMap.ext fun v => funext fun i => funext fun a => by
          change ∑ b : Fin (e i), (A i a b + B i a b) (v i b) =
            (∑ b : Fin (e i), A i a b (v i b)) + ∑ b : Fin (e i), B i a b (v i b)
          simp only [LinearMap.add_apply, Finset.sum_add_distrib]
        map_smul' := fun c A => LinearMap.ext fun v => funext fun i => funext fun a => by
          change ∑ b : Fin (e i), (c • A i a b) (v i b) =
            c • ∑ b : Fin (e i), A i a b (v i b)
          simp only [LinearMap.smul_apply, Finset.smul_sum] }
      (by
        apply LinearMap.ext; intro A; funext i; ext a b x
        change ∑ c : Fin (e i), A i a c ((inj i b x) i c) = A i a b x
        rw [Finset.sum_eq_single b]
        · change A i a b ((Pi.single i (Pi.single b x) : M) i b) = A i a b x
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · intro c _ hcb
          have h0 : (inj i b x) i c = 0 := by
            change (Pi.single i (Pi.single b x) : M) i c = 0
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hcb]
          rw [h0, map_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim)
      (by
        apply LinearMap.ext; intro f; apply LinearMap.ext; intro v; funext i a
        change ∑ b : Fin (e i), (f (inj i b (v i b))) i a = (f v) i a
        conv_rhs => rw [hdecomp v]
        rw [map_sum, Finset.sum_apply, Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · rw [map_sum, Finset.sum_apply, Finset.sum_apply]
        · intro j _ hji
          rw [map_sum, Finset.sum_apply, Finset.sum_apply]
          exact Finset.sum_eq_zero fun b _ => hvanish f j i hji b a (v j b)
        · intro h; exact (h (Finset.mem_univ _)).elim)
  refine AlgEquiv.ofLinearEquiv linEquiv
    (by
      ext i a b x
      change (inj i b x) i a = (1 : Matrix (Fin (e i)) (Fin (e i)) (Module.End R (S i))) a b x
      by_cases hab : a = b
      · subst hab; simp [inj]
      · simp only [Matrix.one_apply_ne hab, LinearMap.zero_apply]
        change (Pi.single i (Pi.single b x) : M) i a = 0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hab])
    (by
      intro f g
      ext i a b x
      change (f (g (inj i b x))) i a =
        (∑ c : Fin (e i), ((proj i a).comp (f.comp (inj i c))).comp
          ((proj i c).comp (g.comp (inj i b)))) x
      rw [LinearMap.sum_apply]
      conv_lhs => rw [hdecomp (g (inj i b x))]
      rw [map_sum, Finset.sum_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · rw [map_sum, Finset.sum_apply, Finset.sum_apply]
        rfl
      · intro j _ hji
        rw [map_sum, Finset.sum_apply, Finset.sum_apply]
        exact Finset.sum_eq_zero fun c _ => hvanish f j i hji c a _
      · intro h; exact (h (Finset.mem_univ _)).elim)

/-! Module 5 helper: Field base change preserves linear independence -/

lemma linearIndependent_map_fun {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {v : κ → (ι → K)} (hv : LinearIndependent K v) :
    LinearIndependent L (fun k i => φ (v k i)) := by
  classical
  let s : Set (ι → K) := Set.range v
  have hs : LinearIndepOn K id s := by
    rw [linearIndepOn_id_range_iff hv.injective]
    exact hv
  obtain ⟨t, _, hst, hsp, ht⟩ := exists_linearIndepOn_id_extension hs (Set.subset_univ _)
  have hsp_top : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : t → (ι → K))) := by
    rw [Subtype.range_coe]
    intro x _; exact hsp (Set.mem_univ x)
  let b : Module.Basis t K (ι → K) := Module.Basis.mk ht hsp_top
  haveI : Fintype t := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card t = Fintype.card ι := by
    have := Module.finrank_eq_card_basis b
    simpa [Module.finrank_fintype_fun_eq_card] using this.symm
  let eqv : ι ≃ t := (Fintype.equivOfCardEq hcard).symm
  let b' : Module.Basis ι K (ι → K) := b.reindex eqv.symm
  let M : Matrix ι ι K := (Pi.basisFun K ι).toMatrix b'
  let Minv : Matrix ι ι K := b'.toMatrix (Pi.basisFun K ι)
  have hMinvM : Minv * M = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  let ML : Matrix ι ι L := φ.mapMatrix M
  let MinvL : Matrix ι ι L := φ.mapMatrix Minv
  have hML : MinvL * ML = 1 := by rw [← map_mul, hMinvM, map_one]
  have hcol_li : LinearIndependent L (fun j i => ML i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : ML.mulVec c = 0 := by
      ext i
      have hi := congrFun hc i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    have hc0 : c = 0 := by
      calc c = (1 : Matrix ι ι L).mulVec c := (one_mulVec c).symm
        _ = (MinvL * ML).mulVec c := by rw [hML]
        _ = MinvL.mulVec (ML.mulVec c) := (mulVec_mulVec _ _ _).symm
        _ = MinvL.mulVec 0 := by rw [hmul]
        _ = 0 := mulVec_zero _
    exact fun j => congrFun hc0 j
  let idx : κ → ι := fun k => eqv.symm ⟨v k, hst ⟨k, rfl⟩⟩
  have hidx_inj : Function.Injective idx := fun k1 k2 h =>
    hv.injective (congrArg Subtype.val (eqv.symm.injective h))
  have hcol_eq : ∀ k i, φ (v k i) = ML i (idx k) := fun k i => by
    simp only [ML, M, RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
      Pi.basisFun_repr, b', Module.Basis.reindex_apply, Equiv.symm_symm, idx,
      Equiv.apply_symm_apply]
    congr 1
    exact (congrFun (Module.Basis.mk_apply ht hsp_top ⟨v k, hst ⟨k, rfl⟩⟩) i).symm
  have hcomp := hcol_li.comp idx hidx_inj
  have heq : (fun k i => φ (v k i)) = (fun j i => ML i j) ∘ idx := by
    funext k i; exact hcol_eq k i
  rw [heq]
  exact hcomp

structure CenterWrap (D : Type) [DivisionRing D] [Algebra ℚ D] where
  val : Subalgebra.center ℚ D

namespace CenterWrap

variable {D : Type} [DivisionRing D] [Algebra ℚ D]

lemma ext {x y : CenterWrap D} (h : (x.val : D) = (y.val : D)) : x = y := by
  cases x; cases y; congr; exact Subtype.ext h

noncomputable instance : Field (CenterWrap D) := by
  classical
  let e : CenterWrap D ≃ Subalgebra.center ℚ D :=
    { toFun := CenterWrap.val
      invFun := CenterWrap.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }
  letI : CommRing (CenterWrap D) := e.commRing
  refine
    { (inferInstance : CommRing (CenterWrap D)) with
      inv := fun x =>
        if hx : x = 0 then 0
        else ⟨⟨(x.val : D)⁻¹, by
          rw [Subalgebra.mem_center_iff]
          intro a
          have hx0 : (x.val : D) ≠ 0 := fun h => hx (ext h)
          have hcomm : a * (x.val : D) = (x.val : D) * a := (Subalgebra.mem_center_iff.mp x.val.2) a
          calc a * (x.val : D)⁻¹ = (x.val : D)⁻¹ * ((x.val : D) * a) * (x.val : D)⁻¹ := by
                rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
            _ = (x.val : D)⁻¹ * (a * (x.val : D)) * (x.val : D)⁻¹ := by rw [hcomm]
            _ = (x.val : D)⁻¹ * a := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx0, mul_one]⟩⟩
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg (fun u : CenterWrap D => (u.val : D)) h)⟩
      mul_inv_cancel := fun x hx => by
        have hx0 : (x.val : D) ≠ 0 := fun h => hx (ext h)
        apply ext
        have hmul : ((x * if hx : x = 0 then 0 else ⟨⟨(x.val : D)⁻¹, by
          rw [Subalgebra.mem_center_iff]; intro a
          have hcomm : a * (x.val : D) = (x.val : D) * a := (Subalgebra.mem_center_iff.mp x.val.2) a
          calc a * (x.val : D)⁻¹ = (x.val : D)⁻¹ * ((x.val : D) * a) * (x.val : D)⁻¹ := by
                rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
            _ = (x.val : D)⁻¹ * (a * (x.val : D)) * (x.val : D)⁻¹ := by rw [hcomm]
            _ = (x.val : D)⁻¹ * a := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx0, mul_one]⟩⟩).val : D) =
          (x.val : D) * (x.val : D)⁻¹ := by
            simp only [hx, ↓reduceDIte]
            rfl
        rw [hmul, mul_inv_cancel₀ hx0]
        rfl
      inv_zero := by simp
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }

noncomputable instance : CharZero (CenterWrap D) := by
  haveI : CharZero D := charZero_of_injective_algebraMap (algebraMap ℚ D).injective
  refine ⟨fun a b h => Nat.cast_injective (R := D) ?_⟩
  have hv := congrArg (fun u : CenterWrap D => (u.val : D)) h
  have hcast : ∀ m : ℕ, (((m : CenterWrap D).val) : D) = (m : D) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      change (((m : CenterWrap D).val : D) + 1) = (m : D) + 1
      rw [ih]
  rw [hcast, hcast] at hv
  exact hv

lemma algebraMap_val (q : ℚ) : (((algebraMap ℚ (CenterWrap D) q).val) : D) = algebraMap ℚ D q := by
  let f : ℚ →+* D :=
    { toFun := fun q => ((algebraMap ℚ (CenterWrap D) q).val : D)
      map_one' := by change (((algebraMap ℚ (CenterWrap D) 1).val) : D) = 1; rw [map_one]; rfl
      map_mul' := fun a b => by
        change (((algebraMap ℚ (CenterWrap D) (a * b)).val) : D) = _
        rw [map_mul]; rfl
      map_zero' := by change (((algebraMap ℚ (CenterWrap D) 0).val) : D) = 0; rw [map_zero]; rfl
      map_add' := fun a b => by
        change (((algebraMap ℚ (CenterWrap D) (a + b)).val) : D) = _
        rw [map_add]; rfl }
  exact congrArg (· q) (RingHom.ext_rat f (algebraMap ℚ D))

noncomputable def toCenterAlgEquiv : CenterWrap D ≃ₐ[ℚ] Subalgebra.center ℚ D where
  toFun := CenterWrap.val
  invFun := CenterWrap.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl
  commutes' := fun q => Subtype.ext (algebraMap_val q)

end CenterWrap

lemma center_isGalois_of_simple_rep {G : Type} [Group G] [Fintype G] {n : ℕ}
    (ρQ : G →* Mat n ℚ)
    (hirr : IsSimpleModule (MonoidAlgebra ℚ G) (matRep ℚ ρQ).asModule) :
    let VQ := (matRep ℚ ρQ).asModule
    let D := Module.End (MonoidAlgebra ℚ G) VQ
    letI : DecidableEq D := Classical.decEq D
    letI : DivisionRing D := Module.End.instDivisionRing
    IsGalois ℚ (CenterWrap D) := by
  classical
  intro VQ D
  letI : DecidableEq D := Classical.decEq D
  letI : DivisionRing D := Module.End.instDivisionRing
  let K := CenterWrap D
  haveI : Module.Finite ℚ VQ :=
    Module.Finite.equiv (matRep ℚ ρQ).asModuleEquiv.symm
  let embD : D →ₗ[ℚ] Module.End ℚ VQ :=
    { toFun := fun f => f.restrictScalars ℚ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hembD_inj : Function.Injective embD := fun f g h => by
    ext v; exact congrArg (fun l : Module.End ℚ VQ => l v) h
  haveI : Module.Finite ℚ D := Module.Finite.of_injective embD hembD_inj
  let embK : K →ₗ[ℚ] D :=
    { toFun := fun x => (x.val : D)
      map_add' := fun _ _ => rfl
      map_smul' := fun q x => by
        change ((q • x).val : D) = q • (x.val : D)
        rw [Algebra.smul_def, Algebra.smul_def]
        change ((algebraMap ℚ K q).val : D) * (x.val : D) = algebraMap ℚ D q * (x.val : D)
        rw [CenterWrap.algebraMap_val] }
  haveI : Module.Finite ℚ K := Module.Finite.of_injective embK (fun _ _ h => CenterWrap.ext h)
  let L := AlgebraicClosure ℚ
  haveI : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  let ι : K →ₐ[ℚ] L := IsAlgClosed.lift
  let N := Fintype.card G
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  haveI : NeZero N := ⟨hN_ne⟩
  have hprim : ∃ ζ : L, IsPrimitiveRoot ζ N := by
    have hdeg : (Polynomial.cyclotomic N L).degree ≠ 0 := by
      rw [Polynomial.degree_cyclotomic]
      exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hN_pos).ne'
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N L) hdeg
    exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := N) (R := L)).mp hζ⟩
  obtain ⟨ζ, hζ⟩ := hprim
  haveI : Algebra.IsAlgebraic ℚ L := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsIntegral ℚ L := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩
  let Cyc : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ}
  haveI hcyc : IsCyclotomicExtension {N} ℚ Cyc :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  haveI : IsAbelianGalois ℚ Cyc := IsCyclotomicExtension.isAbelianGalois {N} ℚ Cyc
  have hroot_mem_Cyc : ∀ μ : L, μ ^ N = 1 → μ ∈ Cyc := fun μ hμ => by
    obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton ζ)) k
  letI modK : Module K VQ :=
    { smul := fun k v => (k.val : D) v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun k => map_zero (k.val : D)
      smul_add := fun k x y => map_add (k.val : D) x y
      add_smul := fun _ _ _ => rfl
      zero_smul := fun _ => rfl }
  haveI : IsScalarTower ℚ K VQ :=
    ⟨fun q k v => by
      change ((q • k).val : D) v = q • ((k.val : D) v)
      rw [Algebra.smul_def]
      change (((algebraMap ℚ K q).val : D) * (k.val : D)) v = q • ((k.val : D) v)
      rw [CenterWrap.algebraMap_val, ← Algebra.smul_def]
      rfl⟩
  haveI : Module.Finite K VQ := Module.Finite.of_restrictScalars_finite ℚ K VQ
  haveI : Nontrivial VQ := by
    have hbot : (⊥ : Submodule (MonoidAlgebra ℚ G) VQ) ≠ ⊤ := bot_ne_top
    have : ∃ x : VQ, x ≠ 0 := by
      by_contra h
      push_neg at h
      apply hbot
      ext x
      simp [h x]
    rcases this with ⟨x, hx⟩
    exact ⟨⟨x, 0, hx⟩⟩
  let t := Module.finrank K VQ
  have ht_pos : 0 < t := Module.finrank_pos
  have ht_ne : (t : L) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
  let bK : Module.Basis (Fin t) K VQ := Module.finBasis K VQ
  let actG (g : G) : Module.End K VQ :=
    { toFun := fun v => MonoidAlgebra.single g (1 : ℚ) • v
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun k v => by
        change MonoidAlgebra.single g (1 : ℚ) • ((k.val : D) v) =
          (k.val : D) (MonoidAlgebra.single g (1 : ℚ) • v)
        exact ((k.val : D).map_smul _ _).symm }
  have hactG_pow : ∀ g : G, (actG g) ^ N = 1 := by
    intro g
    have hpow_single : ∀ m : ℕ, ∀ v : VQ, ((actG g) ^ m) v = MonoidAlgebra.single (g ^ m) (1 : ℚ) • v := by
      intro m
      induction m with
      | zero =>
        intro v
        simp only [pow_zero, Module.End.one_apply]
        change v = (1 : MonoidAlgebra ℚ G) • v
        rw [one_smul]
      | succ m ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, ih]
        change MonoidAlgebra.single g (1 : ℚ) • (MonoidAlgebra.single (g ^ m) (1 : ℚ) • v) = _
        rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, pow_succ']
    ext v
    rw [hpow_single N v, pow_card_eq_one]
    change (1 : MonoidAlgebra ℚ G) • v = v
    rw [one_smul]
  have hmem_Cyc : ∀ α : K, ι α ∈ Cyc := by
    intro α
    let fα : Module.End D VQ :=
      { toFun := fun v => (α.val : D) v
        map_add' := fun x y => map_add (α.val : D) x y
        map_smul' := fun d v => by
          change (α.val : D) (d v) = d ((α.val : D) v)
          have hc : d * (α.val : D) = (α.val : D) * d := (Subalgebra.mem_center_iff.mp α.val.2) d
          exact (congrArg (fun h : D => h v) hc).symm }
    let s : Finset VQ :=
      Finset.univ.image fun i : Fin n => (matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1)
    obtain ⟨z, hz⟩ := jacobson_density fα s
    have hα_eq_z : ∀ v : VQ, (α.val : D) v = z • v := by
      intro v
      let w := (matRep ℚ ρQ).asModuleEquiv v
      have hw : v = ∑ i : Fin n, w i • (matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1) := by
        apply (matRep ℚ ρQ).asModuleEquiv.injective
        rw [map_sum]
        ext j
        rw [Finset.sum_apply]
        simp [w, Pi.single_apply]
      rw [hw, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_s : (matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1) ∈ s :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have h1 : (α.val : D) (w i • (matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1)) =
          w i • (α.val : D) ((matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1)) := by
        have hsm := (α.val : D).map_smul (algebraMap ℚ (MonoidAlgebra ℚ G) (w i))
          ((matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1))
        rwa [algebraMap_smul, algebraMap_smul] at hsm
      have h2 : z • (w i • (matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1)) =
          w i • (z • (matRep ℚ ρQ).asModuleEquiv.symm (Pi.single i 1)) := by
        have hcomm_smul : (algebraMap ℚ (MonoidAlgebra ℚ G) (w i)) * z =
            z * (algebraMap ℚ (MonoidAlgebra ℚ G) (w i)) := Algebra.commutes _ _
        rw [← algebraMap_smul (MonoidAlgebra ℚ G) (w i), ← mul_smul, ← hcomm_smul, mul_smul,
          algebraMap_smul]
      rw [h1, h2]
      congr 1
      exact hz _ hmem_s
    let c : G → ℚ := fun g => z.coeff g
    have hz_sum : z = ∑ g : G, MonoidAlgebra.single g (c g) := by
      ext g
      rw [MonoidAlgebra.coeff_sum]
      simp [c, MonoidAlgebra.coeff_single]
    let M : G → Mat t K := fun g => LinearMap.toMatrix bK bK (actG g)
    have hM_pow : ∀ g : G, M g ^ N = 1 := fun g => by
      have hlin := congrArg (LinearMap.toMatrix bK bK) (hactG_pow g)
      have hpow_mat : ∀ m : ℕ, LinearMap.toMatrix bK bK ((actG g) ^ m) = M g ^ m := fun m => by
        induction m with
        | zero => simp [LinearMap.toMatrix_one]
        | succ m ihm =>
          rw [pow_succ', pow_succ', LinearMap.toMatrix_mul, ihm]
      rw [hpow_mat N, LinearMap.toMatrix_one] at hlin
      exact hlin
    have hmat_eq : α • (1 : Mat t K) = ∑ g : G, (algebraMap ℚ K (c g)) • M g := by
      apply (LinearMap.toMatrix bK bK).symm.injective
      rw [map_smul, map_sum]
      ext v
      have hL : (LinearMap.toMatrix bK bK).symm (1 : Mat t K) v = v := by
        simp [LinearMap.toMatrix_symm, Matrix.toLin_one]
      simp only [LinearMap.smul_apply, hL, LinearMap.sum_apply, map_smul, M,
        LinearEquiv.symm_apply_apply]
      change (α.val : D) v = ∑ g : G, (algebraMap ℚ K (c g)) • actG g v
      rw [hα_eq_z v, hz_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [algebraMap_smul]
      change MonoidAlgebra.single g (c g) • v = (c g) • (MonoidAlgebra.single g (1 : ℚ) • v)
      have hsingle_smul : MonoidAlgebra.single g (c g) = (c g) • MonoidAlgebra.single g (1 : ℚ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsingle_smul, smul_assoc]
    let M' : G → Mat t L := fun g => ι.toRingHom.mapMatrix (M g)
    have hM'_pow : ∀ g : G, M' g ^ N = 1 := fun g => by
      change (ι.toRingHom.mapMatrix (M g)) ^ N = 1
      rw [← map_pow, hM_pow g, map_one]
    have hmat_eq' : ι α • (1 : Mat t L) = ∑ g : G, (algebraMap ℚ L (c g)) • M' g := by
      have hmap := congrArg (ι.toRingHom.mapMatrix) hmat_eq
      rw [map_sum] at hmap
      have hlhs : ι.toRingHom.mapMatrix (α • (1 : Mat t K)) = ι α • (1 : Mat t L) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      rw [hlhs] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl fun g _ => ?_
      ext i j
      simp [M', AlgHom.commutes]
    have htr_eq : (t : L) * ι α = ∑ g : G, (algebraMap ℚ L (c g)) * Matrix.trace (M' g) := by
      have htr := congrArg Matrix.trace hmat_eq'
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm,
        Matrix.trace_sum] at htr
      rw [htr]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul]
    have htr_mem : ∀ g : G, Matrix.trace (M' g) ∈ Cyc := fun g => by
      rw [Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
      have hms : ∀ (s : Multiset L), (∀ μ ∈ s, μ ∈ Cyc) → s.sum ∈ Cyc := fun s hs => by
        induction s using Multiset.induction_on with
        | empty => simpa using Cyc.zero_mem
        | cons a s ih =>
          rw [Multiset.sum_cons]
          exact Cyc.add_mem (hs a (Multiset.mem_cons_self a s))
            (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      refine hms _ fun μ hμ => ?_
      have hroot : (M' g).charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
      rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
      have heig : (M' g).mulVec v = μ • v := by
        have h1 : (Matrix.scalar (Fin t) μ - M' g).mulVec v = 0 := hv_eq
        have hsc : (Matrix.scalar (Fin t) μ).mulVec v = μ • v := by
          ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
        rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at h1
        exact h1.symm
      have heig_pow : ∀ m : ℕ, ((M' g) ^ m).mulVec v = μ ^ m • v := fun m => by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]
      have hpow1 : μ ^ N • v = v := by
        rw [← heig_pow N, hM'_pow g, one_mulVec]
      have hlam_pow : μ ^ N = 1 := by
        have hsub : (μ ^ N - 1) • v = 0 := by rw [sub_smul, one_smul, hpow1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
      exact hroot_mem_Cyc μ hlam_pow
    have hprod_mem : (t : L) * ι α ∈ Cyc := by
      rw [htr_eq]
      exact Cyc.sum_mem fun g _ =>
        Cyc.mul_mem (Cyc.algebraMap_mem (c g)) (htr_mem g)
    have ht_mem : (t : L) ∈ Cyc := by
      simpa using Cyc.algebraMap_mem (t : ℚ)
    have hinv_eq : ι α = (t : L)⁻¹ * ((t : L) * ι α) := (inv_mul_cancel_left₀ ht_ne (ι α)).symm
    rw [hinv_eq]
    exact Cyc.mul_mem (Cyc.inv_mem ht_mem) hprod_mem
  let ιCyc : K →ₐ[ℚ] Cyc := ι.codRestrict Cyc.toSubalgebra hmem_Cyc
  haveI : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom ιCyc
  exact IsAbelianGalois.toIsGalois

/-- If `K / ℚ` is Galois and `ℚ_[p] ⊗[ℚ] K ≃ₐ[ℚ_[p]] Π i, F i` (fields), all `F i` have equal
`ℚ_[p]`-dimension. -/
lemma finrank_eq_of_isGalois_tensor_pi {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {r : ℕ} {F : Fin r → Type*} [∀ i, Field (F i)] [∀ i, Algebra ℚ_[p] (F i)]
    [∀ i, FiniteDimensional ℚ_[p] (F i)]
    (e : (ℚ_[p] ⊗[ℚ] K) ≃ₐ[ℚ_[p]] ((i : Fin r) → F i)) :
    ∀ i j : Fin r, Module.finrank ℚ_[p] (F i) = Module.finrank ℚ_[p] (F j) := by
  classical
  -- Each σ ∈ Gal(K/ℚ) induces a ℚ_[p]-algebra automorphism Φ σ of Π i, F i
  let σTensor (σ : K ≃ₐ[ℚ] K) : (ℚ_[p] ⊗[ℚ] K) ≃ₐ[ℚ_[p]] (ℚ_[p] ⊗[ℚ] K) :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := ℚ) (A₁ := ℚ_[p])) σ).toRingEquiv)
      fun c => by
      have heq : (Algebra.TensorProduct.congr (AlgEquiv.refl (R := ℚ) (A₁ := ℚ_[p])) σ).toRingEquiv
          (c ⊗ₜ[ℚ] (1 : K)) = c ⊗ₜ[ℚ] (1 : K) := by simp
      exact heq
  let Φ (σ : K ≃ₐ[ℚ] K) : ((i : Fin r) → F i) ≃ₐ[ℚ_[p]] ((i : Fin r) → F i) :=
    e.symm.trans ((σTensor σ).trans e)
  -- Characterize atomic idempotents in Π i, F i as Pi.single j 1
  have hatom_iff : ∀ x : (i : Fin r) → F i,
      (x * x = x ∧ x ≠ 0 ∧ ∀ y : (i : Fin r) → F i, y * y = y → x * y = y → y = 0 ∨ y = x) ↔
      ∃ j : Fin r, x = Pi.single j 1 := by
    intro x
    constructor
    · rintro ⟨hxid, hxne, hmin⟩
      have hcoord : ∀ j, x j = 0 ∨ x j = 1 := fun j => by
        have h : x j * x j = x j := congrFun hxid j
        have h2 : x j * (x j - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
        rcases mul_eq_zero.mp h2 with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      have hex : ∃ j, x j ≠ 0 := by
        by_contra hall; push_neg at hall; exact hxne (funext hall)
      rcases hex with ⟨j, hj⟩
      have hxj1 : x j = 1 := (hcoord j).resolve_left hj
      let y : (i : Fin r) → F i := Pi.single j 1
      have hyid : y * y = y := by
        ext k; by_cases h : k = j
        · subst h; simp [y]
        · simp [y, Pi.single_eq_of_ne h]
      have hxy : x * y = y := by
        ext k; by_cases h : k = j
        · subst h; simp [y, hxj1]
        · simp [y, Pi.single_eq_of_ne h]
      have hyne : y ≠ 0 := fun h => one_ne_zero (α := F j) (by simpa [y] using congrFun h j)
      have hyx : y = x := (hmin y hyid hxy).resolve_left hyne
      exact ⟨j, hyx.symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨by ext k; by_cases h : k = j; · subst h; simp
                 · simp [Pi.single_eq_of_ne h],
        fun h => one_ne_zero (α := F j) (by simpa using congrFun h j), fun y hyid hxy => ?_⟩
      have hyk : ∀ k, k ≠ j → y k = 0 := fun k hk => by
        have := congrFun hxy k
        simp [Pi.single_apply, hk] at this
        exact this.symm
      have hyj : y j = 0 ∨ y j = 1 := by
        have h : y j * y j = y j := congrFun hyid j
        have h2 : y j * (y j - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
        rcases mul_eq_zero.mp h2 with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hyj with h0 | h1
      · left; ext k; by_cases hk : k = j
        · subst hk; exact h0
        · exact hyk k hk
      · right; ext k; by_cases hk : k = j
        · subst hk; simp [h1]
        · simp [Pi.single_apply, hk, hyk k hk]
  -- Every Φ σ permutes the atomic idempotents Pi.single i 1
  have hperm : ∀ (σ : K ≃ₐ[ℚ] K) (i : Fin r), ∃ j : Fin r, Φ σ (Pi.single i 1) = Pi.single j 1 := by
    intro σ i
    rw [← hatom_iff]
    have hi := (hatom_iff (Pi.single i 1)).mpr ⟨i, rfl⟩
    refine ⟨by rw [← map_mul, hi.1],
      fun h => hi.2.1 ((Φ σ).injective (by rw [h, map_zero])),
      fun y hyid hxy => ?_⟩
    let z := (Φ σ).symm y
    have hzid : z * z = z := by rw [← map_mul, hyid]
    have hxz : Pi.single i 1 * z = z := by
      apply (Φ σ).injective
      rw [map_mul, AlgEquiv.apply_symm_apply, hxy]
    rcases hi.2.2 z hzid hxz with hz0 | hzeq
    · left; have := congrArg (Φ σ) hz0; simpa [z] using this
    · right; have := congrArg (Φ σ) hzeq; simpa [z] using this
  -- If Φ σ (Pi.single i 1) = Pi.single j 1, then F i ≃ₗ[ℚ_[p]] F j
  have hfinrank_orbit : ∀ (σ : K ≃ₐ[ℚ] K) (i j : Fin r),
      Φ σ (Pi.single i 1) = Pi.single j 1 →
      Module.finrank ℚ_[p] (F i) = Module.finrank ℚ_[p] (F j) := by
    intro σ i j hij
    have hsingle : ∀ a : F i, Φ σ (Pi.single i a) = Pi.single j ((Φ σ (Pi.single i a)) j) := by
      intro a
      have hmul : Pi.single i a = Pi.single i a * Pi.single i (1 : F i) := by
        ext k; by_cases h : k = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      have h1 : Φ σ (Pi.single i a) = Φ σ (Pi.single i a) * Pi.single j 1 := by
        conv_lhs => rw [hmul]
        rw [map_mul, hij]
      ext k
      have hk := congrFun h1 k
      by_cases h : k = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h] at hk ⊢; exact hk
    have hij' : (Φ σ).symm (Pi.single j 1) = Pi.single i 1 := by
      rw [← hij, AlgEquiv.symm_apply_apply]
    have hsingle' : ∀ b : F j,
        (Φ σ).symm (Pi.single j b) = Pi.single i (((Φ σ).symm (Pi.single j b)) i) := by
      intro b
      have hmul : Pi.single j b = Pi.single j b * Pi.single j 1 := by
        ext k; by_cases h : k = j
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      have h1 : (Φ σ).symm (Pi.single j b) = (Φ σ).symm (Pi.single j b) * Pi.single i 1 := by
        conv_lhs => rw [hmul]
        rw [map_mul, hij']
      ext k
      have hk := congrFun h1 k
      by_cases h : k = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h] at hk ⊢; exact hk
    let eij : F i ≃ₗ[ℚ_[p]] F j :=
      LinearEquiv.ofLinearMap
        { toFun := fun a => (Φ σ (Pi.single i a)) j
          map_add' := fun a b => by
            have := congrFun (map_add (Φ σ) (Pi.single i a) (Pi.single i b)) j
            simpa [Pi.single_add] using this
          map_smul' := fun c a => by
            have := congrFun (map_smul (Φ σ) c (Pi.single i a)) j
            simpa [Pi.single_smul] using this }
        { toFun := fun b => ((Φ σ).symm (Pi.single j b)) i
          map_add' := fun a b => by
            have := congrFun (map_add (Φ σ).symm (Pi.single j a) (Pi.single j b)) i
            simpa [Pi.single_add] using this
          map_smul' := fun c a => by
            have := congrFun (map_smul (Φ σ).symm c (Pi.single j a)) i
            simpa [Pi.single_smul] using this }
        (by
          ext b
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.id_apply]
          rw [← hsingle' b, AlgEquiv.apply_symm_apply, Pi.single_eq_same])
        (by
          ext a
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.id_apply]
          rw [← hsingle a, AlgEquiv.symm_apply_apply, Pi.single_eq_same])
    exact LinearEquiv.finrank_eq eij
  -- Fixed points of all id ⊗ σ in ℚ_[p] ⊗[ℚ] K lie in ℚ_[p] ⊗ 1
  have hfixed_tensor : ∀ x : ℚ_[p] ⊗[ℚ] K,
      (∀ σ : K ≃ₐ[ℚ] K, σTensor σ x = x) → ∃ y : ℚ_[p], x = y ⊗ₜ[ℚ] 1 := by
    intro x hfix
    let bP := Module.Basis.ofVectorSpace ℚ ℚ_[p]
    let ιP := Module.Basis.ofVectorSpaceIndex ℚ ℚ_[p]
    -- Use coordinate functionals bP.coord idx : ℚ_[p] →ₗ[ℚ] ℚ via TensorProduct.lift
    let coordK (idx : ιP) : (ℚ_[p] ⊗[ℚ] K) →ₗ[ℚ] K :=
      TensorProduct.lift ((LinearMap.lsmul ℚ K).comp (bP.coord idx))
    have hcoordK_tmul : ∀ idx y a, coordK idx (y ⊗ₜ[ℚ] a) = bP.coord idx y • a := fun _ _ _ => rfl
    have hcoordK_σ : ∀ (σ : K ≃ₐ[ℚ] K) (z : ℚ_[p] ⊗[ℚ] K) (idx : ιP),
        coordK idx (σTensor σ z) = σ (coordK idx z) := by
      intro σ z idx
      refine TensorProduct.induction_on z (by simp) (fun y a => ?_) (fun u v hu hv => by
        simp [map_add, hu, hv])
      change coordK idx (y ⊗ₜ[ℚ] σ a) = σ (coordK idx (y ⊗ₜ[ℚ] a))
      rw [hcoordK_tmul, hcoordK_tmul, map_smul]
    have hcoord_rat : ∀ idx : ιP, ∃ q : ℚ, coordK idx x = algebraMap ℚ K q := fun idx => by
      have hmem : coordK idx x ∈ Set.range (algebraMap ℚ K) := by
        rw [IsGalois.mem_range_algebraMap_iff_fixed]
        intro σ
        rw [← hcoordK_σ σ x idx, hfix σ]
      rcases hmem with ⟨q, hq⟩
      exact ⟨q, hq.symm⟩
    choose q hq using hcoord_rat
    have hex_fin : ∀ z : ℚ_[p] ⊗[ℚ] K,
        ∃ s : Finset ιP, z = ∑ idx ∈ s, (bP idx) ⊗ₜ[ℚ] (coordK idx z) := by
      intro z
      refine TensorProduct.induction_on z ⟨∅, by simp⟩ (fun y a => ?_) ?_
      · refine ⟨(bP.repr y).support, ?_⟩
        have hy : y = ∑ idx ∈ (bP.repr y).support, bP.repr y idx • bP idx :=
          (bP.linearCombination_repr y).symm.trans (by
            rw [Finsupp.linearCombination_apply, Finsupp.sum])
        conv_lhs => rw [hy]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [hcoordK_tmul, TensorProduct.smul_tmul]
        rfl
      · rintro u v ⟨su, hu⟩ ⟨sv, hv⟩
        refine ⟨su ∪ sv, ?_⟩
        have hzero_u : ∀ idx ∉ su, coordK idx u = 0 := fun idx hni => by
          rw [hu, map_sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : idx ≠ j := fun h => hni (h.symm ▸ hj)
          rw [hcoordK_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hne, zero_smul]
        have hzero_v : ∀ idx ∉ sv, coordK idx v = 0 := fun idx hni => by
          rw [hv, map_sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : idx ≠ j := fun h => hni (h.symm ▸ hj)
          rw [hcoordK_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hne, zero_smul]
        have hu' : u = ∑ idx ∈ su ∪ sv, (bP idx) ⊗ₜ[ℚ] (coordK idx u) := by
          conv_lhs => rw [hu]
          refine Finset.sum_subset (f := fun idx => (bP idx) ⊗ₜ[ℚ] (coordK idx u))
            Finset.subset_union_left fun idx _ hni => ?_
          rw [hzero_u idx hni, TensorProduct.tmul_zero]
        have hv' : v = ∑ idx ∈ su ∪ sv, (bP idx) ⊗ₜ[ℚ] (coordK idx v) := by
          conv_lhs => rw [hv]
          refine Finset.sum_subset (f := fun idx => (bP idx) ⊗ₜ[ℚ] (coordK idx v))
            Finset.subset_union_right fun idx _ hni => ?_
          rw [hzero_v idx hni, TensorProduct.tmul_zero]
        conv_lhs => rw [hu', hv']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => by rw [map_add, TensorProduct.tmul_add]
    obtain ⟨s, hs⟩ := hex_fin x
    refine ⟨∑ idx ∈ s, q idx • bP idx, ?_⟩
    rw [hs, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hq idx]
    have h1 : algebraMap ℚ K (q idx) = q idx • (1 : K) := by rw [Algebra.smul_def, mul_one]
    rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  -- Orbit of i₀ covers all of Fin r
  intro i₀ j
  let O : Set (Fin r) := {k | ∃ σ : K ≃ₐ[ℚ] K, Φ σ (Pi.single i₀ 1) = Pi.single k 1}
  let eO : (i : Fin r) → F i := fun k => if k ∈ O then 1 else 0
  have heO_fix : ∀ σ : K ≃ₐ[ℚ] K, Φ σ eO = eO := by
    intro σ
    have hdecomp : eO = ∑ k ∈ Finset.univ.filter (· ∈ O), Pi.single k (1 : F k) := by
      ext k
      simp [eO, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum]
    have hσT : ∀ (τ : K ≃ₐ[ℚ] K) (b : ℚ_[p]) (a : K),
        σTensor τ (b ⊗ₜ[ℚ] a) = b ⊗ₜ[ℚ] τ a := fun _ _ _ => rfl
    have hσT_symm : ∀ (τ : K ≃ₐ[ℚ] K) (b : ℚ_[p]) (a : K),
        (σTensor τ).symm (b ⊗ₜ[ℚ] a) = b ⊗ₜ[ℚ] τ.symm a := fun τ b a => by
      apply (σTensor τ).injective
      rw [AlgEquiv.apply_symm_apply, hσT, AlgEquiv.apply_symm_apply]
    have hact_O : ∀ k ∈ O, ∃ k' ∈ O, Φ σ (Pi.single k 1) = Pi.single k' 1 := by
      rintro k ⟨τ, hτ⟩
      obtain ⟨k', hk'⟩ := hperm (τ.trans σ) i₀
      have hcomp : Φ (τ.trans σ) (Pi.single i₀ 1) = Φ σ (Φ τ (Pi.single i₀ 1)) := by
        apply e.symm.injective
        simp only [Φ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
        refine TensorProduct.induction_on (e.symm (Pi.single i₀ 1)) (by simp)
          (fun b a => by rw [hσT, hσT, hσT]; rfl) (fun u v hu hv => by simp [map_add, hu, hv])
      refine ⟨k', ⟨τ.trans σ, hk'⟩, ?_⟩
      rw [← hτ, ← hcomp, hk']
    have hact_O_symm : ∀ k' ∈ O, ∃ k ∈ O, Φ σ (Pi.single k 1) = Pi.single k' 1 := by
      rintro k' ⟨τ, hτ⟩
      obtain ⟨k, hk⟩ := hperm (τ.trans σ.symm) i₀
      have hcomp : Φ (τ.trans σ.symm) (Pi.single i₀ 1) = (Φ σ).symm (Φ τ (Pi.single i₀ 1)) := by
        apply e.symm.injective
        simp only [Φ, AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply, AlgEquiv.symm_apply_apply,
          AlgEquiv.apply_symm_apply]
        refine TensorProduct.induction_on (e.symm (Pi.single i₀ 1)) (by simp)
          (fun b a => by rw [hσT, hσT, hσT_symm]; rfl) (fun u v hu hv => by simp [map_add, hu, hv])
      refine ⟨k, ⟨τ.trans σ.symm, hk⟩, ?_⟩
      rw [← hk, hcomp, hτ, AlgEquiv.apply_symm_apply]
    ext m
    rw [Finset.sum_apply]
    by_cases hm : m ∈ O
    · rcases hact_O_symm m hm with ⟨k₀, hk₀_O, hk₀_eq⟩
      have hmem : k₀ ∈ Finset.univ.filter (· ∈ O) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_O⟩
      rw [Finset.sum_eq_single k₀]
      · simp [eO, hm, hk₀_eq]
      · intro k hk hkne
        rcases hact_O k (Finset.mem_filter.mp hk).2 with ⟨k', _, hk'⟩
        rw [hk']
        have hne' : k' ≠ m := by
          intro heq; subst heq
          have hinj : Pi.single k (1 : F k) = Pi.single k₀ (1 : F k₀) :=
            (Φ σ).injective (by rw [hk', hk₀_eq])
          have := congrFun hinj k
          simp [Pi.single_apply, hkne] at this
        simp [Pi.single_apply, hne'.symm]
      · intro hnot; exact (hnot hmem).elim
    · rw [Finset.sum_apply]
      have hlhs0 : ∑ k ∈ Finset.univ.filter (· ∈ O), (Φ σ (Pi.single k 1)) m = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rcases hact_O k (Finset.mem_filter.mp hk).2 with ⟨k', hk'_O, hk'⟩
        rw [hk']
        have hne' : m ≠ k' := fun heq => hm (heq ▸ hk'_O)
        simp [Pi.single_apply, hne']
      have hrhs0 : ∑ k ∈ Finset.univ.filter (· ∈ O), (Pi.single k (1 : F k) : (i : Fin r) → F i) m = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne' : m ≠ k := fun heq => hm (heq ▸ (Finset.mem_filter.mp hk).2)
        simp [Pi.single_apply, hne']
      rw [hlhs0, hrhs0]
  have hx_fix : ∀ σ : K ≃ₐ[ℚ] K, σTensor σ (e.symm eO) = e.symm eO := fun σ => by
    have := congrArg e.symm (heO_fix σ)
    simpa [Φ] using this
  obtain ⟨y, hy⟩ := hfixed_tensor (e.symm eO) hx_fix
  have heO_eq : eO = algebraMap ℚ_[p] ((i : Fin r) → F i) y := by
    have := congrArg e hy
    rw [AlgEquiv.apply_symm_apply] at this
    rw [this]
    exact e.commutes y
  have hy_id : y * y = y := by
    have heO_id : eO * eO = eO := by ext k; simp only [Pi.mul_apply, eO]; split_ifs <;> simp
    have : algebraMap ℚ_[p] ((i : Fin r) → F i) (y * y) =
        algebraMap ℚ_[p] ((i : Fin r) → F i) y := by
      rw [map_mul, ← heO_eq, heO_id]
    have hi0_eq := congrFun this i₀
    exact (algebraMap ℚ_[p] (F i₀)).injective hi0_eq
  have hi₀_O : i₀ ∈ O := ⟨AlgEquiv.refl, by
    change e (σTensor AlgEquiv.refl (e.symm (Pi.single i₀ 1))) = Pi.single i₀ 1
    have h1 : ∀ z : ℚ_[p] ⊗[ℚ] K, σTensor AlgEquiv.refl z = z := fun z =>
      TensorProduct.induction_on z (map_zero _) (fun b a => by simp [σTensor])
        (fun u v hu hv => by rw [map_add, hu, hv])
    rw [h1, AlgEquiv.apply_symm_apply]⟩
  have hy_ne0 : y ≠ 0 := by
    intro h0
    have := congrFun heO_eq i₀
    simp [eO, hi₀_O, h0] at this
  have hy1 : y = 1 := by
    have h2 : y * (y - 1) = 0 := by rw [mul_sub, mul_one, hy_id, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hy_ne0)
  have hj_O : j ∈ O := by
    have hj_eq := congrFun heO_eq j
    simp only [eO, hy1, map_one, Pi.one_apply] at hj_eq
    by_contra hnot
    rw [if_neg hnot] at hj_eq
    exact zero_ne_one hj_eq
  rcases hj_O with ⟨σ, hσ⟩
  exact hfinrank_orbit σ i₀ j hσ

/-! Module 8: Independence of the mod-p reduction from the integral conjugate -/

lemma lattice_independence {G : Type} [Group G] [Fintype G] {n p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ Fintype.card G)
    (ρ₁ ρ₂ : G →* Mat n ℤ)
    (hconj : ∃ P : (Mat n ℚ)ˣ,
      ∀ g : G, (P : Mat n ℚ) * castMat ℚ (ρ₁ g) * (P⁻¹ : Mat n ℚ) = castMat ℚ (ρ₂ g)) :
    Nonempty ((intRep (ZMod p) ρ₁).asModule ≃ₗ[MonoidAlgebra (ZMod p) G]
      (intRep (ZMod p) ρ₂).asModule) := by
  classical
  let A_Fp := MonoidAlgebra (ZMod p) G
  let V₁ := (intRep (ZMod p) ρ₁).asModule
  let V₂ := (intRep (ZMod p) ρ₂).asModule
  have hcard_ne : (Nat.card G : ZMod p) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    intro h
    exact hp ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
  haveI : NeZero (Nat.card G : ZMod p) := ⟨hcard_ne⟩
  haveI : IsSemisimpleModule A_Fp A_Fp := MonoidAlgebra.Submodule.instIsSemisimpleModule
  haveI : IsSemisimpleRing A_Fp := inferInstance
  haveI : IsSemisimpleModule A_Fp V₁ := MonoidAlgebra.Submodule.instIsSemisimpleModule
  haveI : IsSemisimpleModule A_Fp V₂ := MonoidAlgebra.Submodule.instIsSemisimpleModule
  haveI : Module.Finite (ZMod p) A_Fp :=
    Module.Finite.of_surjective
      (Fintype.linearCombination (ZMod p) (fun g : G => MonoidAlgebra.single g (1 : ZMod p)))
      (fun x => ⟨fun g => x.coeff g, by
        ext g
        have hlin : Fintype.linearCombination (ZMod p) (fun c : G => MonoidAlgebra.single c (1 : ZMod p))
            (fun c => x.coeff c) = ∑ c : G, MonoidAlgebra.single c (x.coeff c) := by
          rw [Fintype.linearCombination_apply]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hlin, MonoidAlgebra.coeff_sum]
        simp [MonoidAlgebra.coeff_single]⟩)
  obtain ⟨s, D, d, hD_div, hD_alg, hD_fin, hd_nz, ⟨eAlg⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite (ZMod p) A_Fp
  let ebar : Fin s → A_Fp := fun j => eAlg.symm (Pi.single j 1)
  have hebar_id : ∀ j, ebar j * ebar j = ebar j := fun j => by
    apply eAlg.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    ext k a b
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  have hebar_orth : ∀ j₁ j₂, j₁ ≠ j₂ → ebar j₁ * ebar j₂ = 0 := fun j₁ j₂ hne => by
    apply eAlg.injective
    rw [map_mul, map_zero, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    ext k a b
    by_cases hk : k = j₁
    · subst hk; simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hk]
  have hebar_sum : ∑ j : Fin s, ebar j = 1 := by
    apply eAlg.injective
    rw [map_sum, map_one]
    funext k
    rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single k]
    · simp [ebar]
    · intro j _ hjk; simp [ebar, Pi.single_eq_of_ne hjk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hebar_cent : ∀ j (a : A_Fp), ebar j * a = a * ebar j := fun j a => by
    apply eAlg.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    ext k x y
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  -- Left regular representation subring A_Zp ⊆ Matrix G G ℤ_[p]
  let A_Zp : ClosedPadicSubrng p G :=
    { carrier := {M : Matrix G G ℤ_[p] | ∀ g h k : G, M (g * k) (h * k) = M g h}
      u := 1
      u_mem := fun g h k => by
        by_cases hgh : g = h
        · subst hgh; simp
        · have hne : g * k ≠ h * k := fun h => hgh (mul_right_cancel h)
          simp [Matrix.one_apply_ne hgh, Matrix.one_apply_ne hne]
      u_mul := fun x _ => one_mul x
      mul_u := fun x _ => mul_one x
      zero_mem := fun _ _ _ => rfl
      add_mem := fun hx hy g h k => by
        simp only [Matrix.add_apply]; rw [hx g h k, hy g h k]
      neg_mem := fun hx g h k => by
        simp only [Matrix.neg_apply]; rw [hx g h k]
      mul_mem := fun {x y} hx hy g h k => by
        simp only [Matrix.mul_apply]
        refine (Fintype.sum_equiv (Equiv.mulRight k) _ _ fun t => ?_).symm
        change x g t * y t h = x (g * k) (t * k) * y (t * k) (h * k)
        rw [hx g t k, hy t h k]
      smul_mem := fun c {x} hx g h k => by
        simp only [Matrix.smul_apply, smul_eq_mul]; rw [hx g h k]
      isClosed := fun seq e hseq hlim g h k =>
        tendsto_nhds_unique (hlim (g * k) (h * k))
          ((hlim g h).congr fun m => (hseq m g h k).symm)
      p_sat := fun x hx g h k => by
        have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        exact mul_left_cancel₀ hp_ne (hx g h k) }
  -- Lift each ebar j to an idempotent z j : G → ℤ_[p]
  have hlift_j : ∀ j : Fin s, ∃ z : G → ℤ_[p],
      (∀ g : G, ∑ k : G, z (g * k⁻¹) * z k = z g) ∧
      (∀ g : G, PadicInt.toZMod (z g) = (ebar j).coeff g) := by
    intro j
    let M0 : Matrix G G ℤ_[p] := Matrix.of fun g h => (((ebar j).coeff (g * h⁻¹)).val : ℤ_[p])
    have hM0_mem : M0 ∈ A_Zp.carrier := fun g h k => by
      simp [M0, mul_assoc]
    have hM0_mod : ∀ g h, toZModMat M0 g h = (ebar j).coeff (g * h⁻¹) := fun g h => by
      simp [toZModMat, M0, ZMod.natCast_zmod_val]
    have hM0_id : toZModMat (M0 * M0 - M0) = 0 := by
      rw [toZModMat_sub, toZModMat_mul, sub_eq_zero]
      ext g h
      rw [Matrix.mul_apply, hM0_mod g h]
      have hprod : (ebar j * ebar j).coeff (g * h⁻¹) = (ebar j).coeff (g * h⁻¹) := by
        rw [hebar_id j]
      rw [← hprod]
      have hebar_sum_g : ebar j = ∑ a : G, MonoidAlgebra.single a ((ebar j).coeff a) := by
        ext a; rw [MonoidAlgebra.coeff_sum]; simp [MonoidAlgebra.coeff_single]
      have hcoeff_mul : (ebar j * ebar j).coeff (g * h⁻¹) =
          ∑ k : G, (ebar j).coeff (g * k⁻¹) * (ebar j).coeff (k * h⁻¹) := by
        have hmul_eq : ebar j * ebar j =
            ∑ a : G, ∑ b : G, MonoidAlgebra.single (a * b) ((ebar j).coeff a * (ebar j).coeff b) := by
          conv_lhs => rw [hebar_sum_g]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          exact MonoidAlgebra.single_mul_single a b ((ebar j).coeff a) ((ebar j).coeff b)
        rw [hmul_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        have hinner : ∀ a : G,
            (∑ b : G, MonoidAlgebra.single (a * b) ((ebar j).coeff a * (ebar j).coeff b)).coeff (g * h⁻¹) =
            (ebar j).coeff a * (ebar j).coeff (a⁻¹ * (g * h⁻¹)) := fun a => by
          rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (a⁻¹ * (g * h⁻¹))]
          · simp [MonoidAlgebra.coeff_single]
          · intro b _ hb
            have hne : a * b ≠ g * h⁻¹ := fun heq => hb (by rw [← heq, inv_mul_cancel_left])
            simp [MonoidAlgebra.coeff_single]
            left; exact Finsupp.single_eq_of_ne hne.symm
          · intro hni; exact (hni (Finset.mem_univ _)).elim
        simp_rw [hinner]
        let eqvG : G ≃ G :=
          { toFun := fun a => a⁻¹ * g
            invFun := fun k => g * k⁻¹
            left_inv := fun a => by simp [mul_assoc]
            right_inv := fun k => by simp [mul_assoc] }
        refine Fintype.sum_equiv eqvG _ _ fun a => ?_
        have h1 : g * (eqvG a)⁻¹ = a := by simp [eqvG, mul_assoc]
        have h2 : eqvG a * h⁻¹ = a⁻¹ * (g * h⁻¹) := by simp [eqvG, mul_assoc]
        rw [h1, h2]
      rw [hcoeff_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hM0_mod g k, hM0_mod k h]
    obtain ⟨c, hc_mem, hc_id, hc_mod⟩ := A_Zp.lift_idempotent hM0_mem hM0_id
    refine ⟨fun g => c g 1, fun g => ?_, fun g => ?_⟩
    · have hmul := congrFun (congrFun hc_id g) 1
      rw [Matrix.mul_apply] at hmul
      dsimp only
      rw [← hmul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc1 : c g k = c (g * k⁻¹) 1 := by
        have := hc_mem (g * k⁻¹) 1 k
        simpa using this
      rw [hc1]
    · have hm := congrFun (congrFun hc_mod g) 1
      have h1 := hM0_mod g 1
      simp only [inv_one, mul_one] at h1
      simpa [toZModMat] using hm.trans h1
  choose z hz_id hz_mod using hlift_j
  -- Compare finrank (ZMod p) of the j-th block of V₁ and V₂
  rcases hconj with ⟨P, hP⟩
  let P_Qp : Mat n ℚ_[p] := (Rat.castHom ℚ_[p]).mapMatrix (P : Mat n ℚ)
  let Pinv_Qp : Mat n ℚ_[p] := (Rat.castHom ℚ_[p]).mapMatrix ((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ)
  have hPPinv : P_Qp * Pinv_Qp = 1 := by rw [← map_mul]; simp
  have hPinvP : Pinv_Qp * P_Qp = 1 := by rw [← map_mul]; simp
  have hP_Qp : ∀ g : G, P_Qp * castMat ℚ_[p] (ρ₁ g) * Pinv_Qp = castMat ℚ_[p] (ρ₂ g) := fun g => by
    have h1 := congrArg (Rat.castHom ℚ_[p]).mapMatrix (hP g)
    have hcast : ∀ M : Mat n ℤ, (Rat.castHom ℚ_[p]).mapMatrix (castMat ℚ M) = castMat ℚ_[p] M := by
      intro M; ext i j; simp [castMat]
    have hPinv_eq : (P : Mat n ℚ)⁻¹ = ((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ) :=
      Matrix.inv_eq_right_inv P.mul_inv
    rw [hPinv_eq] at h1
    simpa only [map_mul, hcast] using h1
  have hrank_eq : ∀ j : Fin s,
      Module.finrank (ZMod p) (LinearMap.range ((intRep (ZMod p) ρ₁).asAlgebraHom (ebar j))) =
      Module.finrank (ZMod p) (LinearMap.range ((intRep (ZMod p) ρ₂).asAlgebraHom (ebar j))) := by
    intro j
    let C₁ : Mat n ℤ_[p] := ∑ g : G, z j g • castMat ℤ_[p] (ρ₁ g)
    let C₂ : Mat n ℤ_[p] := ∑ g : G, z j g • castMat ℤ_[p] (ρ₂ g)
    have hC_id : ∀ (ρ : G →* Mat n ℤ),
        (∑ g : G, z j g • castMat ℤ_[p] (ρ g)) * (∑ g : G, z j g • castMat ℤ_[p] (ρ g)) =
          ∑ g : G, z j g • castMat ℤ_[p] (ρ g) := fun ρ => by
      have hprod : (∑ g : G, z j g • castMat ℤ_[p] (ρ g)) * (∑ h : G, z j h • castMat ℤ_[p] (ρ h)) =
          ∑ g : G, ∑ h : G, (z j g * z j h) • castMat ℤ_[p] (ρ (g * h)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul (castMat ℤ_[p]), ← map_mul ρ]
      rw [hprod, Finset.sum_comm]
      have hre : ∀ h : G, ∑ g : G, (z j g * z j h) • castMat ℤ_[p] (ρ (g * h)) =
          ∑ g' : G, (z j (g' * h⁻¹) * z j h) • castMat ℤ_[p] (ρ g') := fun h =>
        Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => by simp [mul_assoc]
      simp_rw [hre]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g' _ => ?_
      rw [← Finset.sum_smul, hz_id j g']
    have hC1_id : C₁ * C₁ = C₁ := hC_id ρ₁
    have hC2_id : C₂ * C₂ = C₂ := hC_id ρ₂
    let C₁_Qp : Mat n ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix C₁
    let C₂_Qp : Mat n ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix C₂
    have hC_conj : P_Qp * C₁_Qp * Pinv_Qp = C₂_Qp := by
      have hcoe : ∀ (ρ : G →* Mat n ℤ),
          PadicInt.Coe.ringHom.mapMatrix (∑ g : G, z j g • castMat ℤ_[p] (ρ g)) =
            ∑ g : G, (z j g : ℚ_[p]) • castMat ℚ_[p] (ρ g) := fun ρ => by
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          map_mul, castMat]
        rfl
      rw [show C₁_Qp = _ from hcoe ρ₁, show C₂_Qp = _ from hcoe ρ₂]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun g _ => by rw [hP_Qp g]
    have hrank_Qp : Module.finrank ℚ_[p] (LinearMap.range C₁_Qp.mulVecLin) =
        Module.finrank ℚ_[p] (LinearMap.range C₂_Qp.mulVecLin) := by
      have hC2P : C₂_Qp * P_Qp = P_Qp * C₁_Qp := by
        rw [← hC_conj, mul_assoc, hPinvP, mul_one]
      have hC1Pinv : C₁_Qp * Pinv_Qp = Pinv_Qp * C₂_Qp := by
        rw [← hC_conj, ← mul_assoc, ← mul_assoc, hPinvP, one_mul]
      let eR : LinearMap.range C₁_Qp.mulVecLin ≃ₗ[ℚ_[p]] LinearMap.range C₂_Qp.mulVecLin :=
        LinearEquiv.ofLinearMap
          { toFun := fun v => ⟨P_Qp.mulVec v.1, by
              rcases v.2 with ⟨x, hx⟩
              refine ⟨P_Qp.mulVec x, ?_⟩
              simp only [mulVecLin_apply, mulVec_mulVec, ← hx, hC2P]⟩
            map_add' := fun x y => Subtype.ext (by
              change P_Qp.mulVec (x.1 + y.1) = _; exact mulVec_add _ _ _)
            map_smul' := fun c x => Subtype.ext (by
              change P_Qp.mulVec (c • x.1) = _; exact mulVec_smul _ _ _) }
          { toFun := fun v => ⟨Pinv_Qp.mulVec v.1, by
              rcases v.2 with ⟨x, hx⟩
              refine ⟨Pinv_Qp.mulVec x, ?_⟩
              simp only [mulVecLin_apply, mulVec_mulVec, ← hx, hC1Pinv]⟩
            map_add' := fun x y => Subtype.ext (by
              change Pinv_Qp.mulVec (x.1 + y.1) = _; exact mulVec_add _ _ _)
            map_smul' := fun c x => Subtype.ext (by
              change Pinv_Qp.mulVec (c • x.1) = _; exact mulVec_smul _ _ _) }
          (LinearMap.ext fun v => Subtype.ext (by
            change P_Qp.mulVec (Pinv_Qp.mulVec v.1) = v.1
            rw [mulVec_mulVec, hPPinv, one_mulVec]))
          (LinearMap.ext fun v => Subtype.ext (by
            change Pinv_Qp.mulVec (P_Qp.mulVec v.1) = v.1
            rw [mulVec_mulVec, hPinvP, one_mulVec]))
      exact LinearEquiv.finrank_eq eR
    have hC_Fp : ∀ (ρ : G →* Mat n ℤ),
        (PadicInt.toZMod.mapMatrix (∑ g : G, z j g • castMat ℤ_[p] (ρ g))).mulVecLin =
          (intRep (ZMod p) ρ).asAlgebraHom (ebar j) := fun ρ => by
      have hebar_eq : ebar j = ∑ g : G, MonoidAlgebra.single g ((ebar j).coeff g) := by
        ext g; rw [MonoidAlgebra.coeff_sum]; simp [MonoidAlgebra.coeff_single]
      rw [hebar_eq, map_sum, map_sum]
      apply LinearMap.ext; intro x; funext a
      simp only [LinearMap.sum_apply, mulVecLin_apply, Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hterm : PadicInt.toZMod.mapMatrix (z j g • castMat ℤ_[p] (ρ g)) =
          (ebar j).coeff g • castMat (ZMod p) (ρ g) := by
        ext b c
        simp [castMat, hz_mod j g]
      rw [hterm]
      have hrep : (intRep (ZMod p) ρ).asAlgebraHom (MonoidAlgebra.single g ((ebar j).coeff g)) =
          (ebar j).coeff g • (castMat (ZMod p) (ρ g)).mulVecLin := by
        rw [Representation.asAlgebraHom_single]
        rfl
      rw [hrep, LinearMap.smul_apply, mulVecLin_apply, Matrix.smul_mulVec]
    rw [← hC_Fp ρ₁, ← hC_Fp ρ₂, ← idempotent_finrank_padic_eq_zmod C₁ hC1_id,
      ← idempotent_finrank_padic_eq_zmod C₂ hC2_id, hrank_Qp]
  -- Define block submodules W ρ j = {v | ebar j • v = v}
  let W (ρ : G →* Mat n ℤ) (j : Fin s) : Submodule A_Fp (intRep (ZMod p) ρ).asModule :=
    { carrier := {v | ebar j • v = v}
      zero_mem' := smul_zero _
      add_mem' := fun hx hy => by change ebar j • (_ + _) = _; rw [smul_add, hx, hy]
      smul_mem' := fun r x hx => by
        change ebar j • (r • x) = r • x
        rw [← mul_smul, hebar_cent j r, mul_smul, hx] }
  let decompW (ρ : G →* Mat n ℤ) :
      (intRep (ZMod p) ρ).asModule ≃ₗ[A_Fp] ((j : Fin s) → W ρ j) :=
    LinearEquiv.ofLinearMap
      { toFun := fun v j => ⟨ebar j • v, by
          change ebar j • (ebar j • v) = ebar j • v
          rw [← mul_smul, hebar_id j]⟩
        map_add' := fun u v => funext fun j => Subtype.ext (smul_add _ u v)
        map_smul' := fun r v => funext fun j => Subtype.ext (by
          change ebar j • (r • v) = r • (ebar j • v)
          rw [← mul_smul, ← mul_smul, hebar_cent j r]) }
      { toFun := fun w => ∑ j : Fin s, (w j).1
        map_add' := fun u v => by
          change ∑ j : Fin s, ((u j).1 + (v j).1) = _
          rw [Finset.sum_add_distrib]
        map_smul' := fun r w => by
          change ∑ j : Fin s, r • (w j).1 = r • ∑ j : Fin s, (w j).1
          rw [Finset.smul_sum] }
      (LinearMap.ext fun w => funext fun j => Subtype.ext (by
        change ebar j • ∑ k : Fin s, (w k).1 = (w j).1
        rw [Finset.smul_sum, Finset.sum_eq_single j]
        · exact (w j).2
        · intro k _ hkj
          have hwk := (w k).2
          change ebar k • (w k).1 = (w k).1 at hwk
          rw [← hwk, ← mul_smul, hebar_orth j k (Ne.symm hkj), zero_smul]
        · intro hni; exact (hni (Finset.mem_univ _)).elim))
      (LinearMap.ext fun v => by
        change ∑ j : Fin s, ebar j • v = v
        rw [← Finset.sum_smul, hebar_sum, one_smul])
  -- Show finrank (ZMod p) (W ρ j) = finrank (ZMod p) (range (asAlgebraHom (ebar j)))
  have hfinrank_W : ∀ (ρ : G →* Mat n ℤ) (j : Fin s),
      Module.finrank (ZMod p) (W ρ j) =
        Module.finrank (ZMod p) (LinearMap.range ((intRep (ZMod p) ρ).asAlgebraHom (ebar j))) := by
    intro ρ j
    let eqv := (intRep (ZMod p) ρ).asModuleEquiv
    let eW : W ρ j ≃ₗ[ZMod p] LinearMap.range ((intRep (ZMod p) ρ).asAlgebraHom (ebar j)) :=
      LinearEquiv.ofLinearMap
        { toFun := fun v => ⟨eqv v.1, ⟨eqv v.1, by
            rw [← Representation.asModuleEquiv_map_smul, v.2]⟩⟩
          map_add' := fun x y => Subtype.ext (map_add eqv x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul eqv c x.1) }
        { toFun := fun w => ⟨eqv.symm w.1, by
            rcases w.2 with ⟨x, hx⟩
            apply eqv.injective
            rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, ← hx]
            have hcomp : ((intRep (ZMod p) ρ).asAlgebraHom (ebar j))
                (((intRep (ZMod p) ρ).asAlgebraHom (ebar j)) x) =
                ((intRep (ZMod p) ρ).asAlgebraHom (ebar j)) x := by
              change ((intRep (ZMod p) ρ).asAlgebraHom (ebar j) *
                (intRep (ZMod p) ρ).asAlgebraHom (ebar j)) x = _
              rw [← map_mul, hebar_id j]
            exact hcomp⟩
          map_add' := fun x y => Subtype.ext (map_add eqv.symm x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul eqv.symm c x.1) }
        (LinearMap.ext fun w => Subtype.ext (LinearEquiv.apply_symm_apply eqv w.1))
        (LinearMap.ext fun v => Subtype.ext (LinearEquiv.symm_apply_apply eqv v.1))
    exact LinearEquiv.finrank_eq eW
  -- For each j : Fin s, construct a simple A_Fp-module I_j and show W₁ j ≃ₗ[A_Fp] W₂ j
  have hblock_iso : ∀ j : Fin s, Nonempty (W ρ₁ j ≃ₗ[A_Fp] W ρ₂ j) := by
    intro j
    haveI : NeZero (d j) := hd_nz j
    let u_j : A_Fp := eAlg.symm (Pi.single j (Matrix.single 0 0 (1 : D j)))
    let I_j : Submodule A_Fp A_Fp := Submodule.span A_Fp {u_j}
    have hI_mem : ∀ x : A_Fp, x ∈ I_j ↔ ∃ r : A_Fp, x = r * u_j := fun x => by
      rw [Submodule.mem_span_singleton]
      exact exists_congr fun r => eq_comm
    have hI_simple : IsSimpleModule A_Fp I_j := by
      have hne : (⊥ : Submodule A_Fp I_j) ≠ ⊤ := by
        intro h
        have hu_mem : (⟨u_j, Submodule.subset_span rfl⟩ : I_j) ∈ (⊥ : Submodule A_Fp I_j) := by
          rw [h]; trivial
        have hu0 : u_j = 0 := congrArg Subtype.val ((Submodule.mem_bot A_Fp).mp hu_mem)
        have h1 := congrArg (fun a => eAlg a j 0 0) hu0
        simp [u_j] at h1
      refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun N => ?_ }
      by_cases hbot : N = ⊥
      · exact Or.inl hbot
      · right
        rw [eq_top_iff]
        have hex : ∃ y : I_j, y ∈ N ∧ y ≠ 0 := by
          by_contra hall; push Not at hall
          apply hbot; rw [eq_bot_iff]; intro y hy; exact hall y hy
        rcases hex with ⟨⟨y, hy_mem⟩, hyN, hy_ne⟩
        have hy0 : y ≠ 0 := fun h => hy_ne (Subtype.ext h)
        rcases (hI_mem y).mp hy_mem with ⟨r, rfl⟩
        -- Some (a, 0) entry of eAlg (r * u_j) j is nonzero
        have hent : ∃ a : Fin (d j), eAlg (r * u_j) j a 0 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hy0; apply eAlg.injective
          rw [map_zero, map_mul, AlgEquiv.apply_symm_apply]
          ext k a b
          by_cases hkj : k = j
          · subst k
            by_cases hb : b = 0
            · subst hb
              have := hall a
              simpa [u_j, map_mul] using this
            · simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Matrix.single_apply]
              exact Finset.sum_eq_zero fun t _ => by simp [Ne.symm hb]
          · simp [Pi.single_eq_of_ne hkj]
        rcases hent with ⟨a₀, ha₀⟩
        intro ⟨z, hz_mem⟩ _
        rcases (hI_mem z).mp hz_mem with ⟨q, rfl⟩
        -- Express q * u_j = s * (r * u_j)
        let M_s : Matrix (Fin (d j)) (Fin (d j)) (D j) :=
          Matrix.of fun b c => if c = a₀ then (eAlg (q * u_j) j b 0) * (eAlg (r * u_j) j a₀ 0)⁻¹ else 0
        let s_elem : A_Fp := eAlg.symm (Pi.single j M_s)
        have hseq : s_elem * (r * u_j) = q * u_j := by
          apply eAlg.injective
          rw [map_mul, AlgEquiv.apply_symm_apply]
          ext k b c
          by_cases hkj : k = j
          · subst k
            simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, M_s, Matrix.of_apply]
            rw [Finset.sum_eq_single a₀]
            · simp only [↓reduceIte]
              by_cases hc : c = 0
              · subst hc
                rw [mul_assoc, inv_mul_cancel₀ ha₀, mul_one]
              · have hru0 : eAlg (r * u_j) j a₀ c = 0 := by
                  rw [map_mul, AlgEquiv.apply_symm_apply]
                  simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Matrix.single_apply]
                  exact Finset.sum_eq_zero fun t _ => by simp [Ne.symm hc]
                have hqu0 : eAlg (q * u_j) j b c = 0 := by
                  rw [map_mul, AlgEquiv.apply_symm_apply]
                  simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Matrix.single_apply]
                  exact Finset.sum_eq_zero fun t _ => by simp [Ne.symm hc]
                rw [hru0, mul_zero, hqu0]
            · intro t _ hta; simp [hta]
            · intro hni; exact (hni (Finset.mem_univ _)).elim
          · have hqu0 : eAlg (q * u_j) k b c = 0 := by
              rw [map_mul, AlgEquiv.apply_symm_apply]
              simp [Pi.single_eq_of_ne hkj]
            simp [Pi.single_eq_of_ne hkj, hqu0]
        have hmemN : s_elem • (⟨r * u_j, hy_mem⟩ : I_j) ∈ N := N.smul_mem s_elem hyN
        have heqSub : (⟨q * u_j, hz_mem⟩ : I_j) = s_elem • (⟨r * u_j, hy_mem⟩ : I_j) :=
          Subtype.ext hseq.symm
        rw [heqSub]
        exact hmemN
    -- Every simple A_Fp-module T with ebar j • x = x is isomorphic to I_j
    have huniq_simple : ∀ {T : Type} [AddCommGroup T] [Module A_Fp T] [IsSimpleModule A_Fp T],
        (∀ x : T, ebar j • x = x) → Nonempty (I_j ≃ₗ[A_Fp] T) := by
      intro T _ _ hT hact
      have hex0 : ∃ x : T, x ≠ 0 := by
        have hbot : (⊥ : Submodule A_Fp T) ≠ ⊤ := bot_ne_top
        by_contra hall; push_neg at hall
        apply hbot; ext x; simp [hall x]
      rcases hex0 with ⟨x₀, hx₀⟩
      have hebar_decomp : ebar j = ∑ a : Fin (d j),
          eAlg.symm (Pi.single j (Matrix.single a 0 (1 : D j))) * u_j *
            eAlg.symm (Pi.single j (Matrix.single 0 a (1 : D j))) := by
        apply eAlg.injective
        rw [map_sum, AlgEquiv.apply_symm_apply]
        funext k
        rw [Finset.sum_apply]
        by_cases hkj : k = j
        · subst k
          rw [Pi.single_eq_same]
          ext b c
          rw [Matrix.sum_apply, Matrix.one_apply]
          have hterm : ∀ a : Fin (d j),
              (eAlg (eAlg.symm (Pi.single j (Matrix.single a 0 (1 : D j))) * u_j *
                eAlg.symm (Pi.single j (Matrix.single 0 a (1 : D j)))) j) b c =
              if b = a ∧ c = a then 1 else 0 := fun a => by
            rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
              AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same,
              Pi.single_eq_same, Pi.single_eq_same, Matrix.single_mul_single_same,
              Matrix.single_mul_single_same, mul_one, mul_one]
            simp [Matrix.single, eq_comm]
          simp_rw [hterm]
          rw [Finset.sum_eq_single b]
          · simp [eq_comm]
          · intro a _ hab; simp [hab.symm]
          · intro hni; exact (hni (Finset.mem_univ _)).elim
        · rw [Pi.single_eq_of_ne hkj]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
          simp [Pi.single_eq_of_ne hkj]
      have hex1 : ∃ x₁ : T, u_j • x₁ ≠ 0 := by
        by_contra hall; push_neg at hall
        apply hx₀
        rw [← hact x₀, hebar_decomp, Finset.sum_smul]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [mul_smul, mul_smul, hall, smul_zero]
      rcases hex1 with ⟨x₁, hx₁⟩
      let φ : I_j →ₗ[A_Fp] T :=
        { toFun := fun r => r.1 • x₁
          map_add' := fun a b => add_smul a.1 b.1 x₁
          map_smul' := fun r a => mul_smul r a.1 x₁ }
      have hφ_ne : φ ≠ 0 := fun h => hx₁ (congrArg (fun l : I_j →ₗ[A_Fp] T => l ⟨u_j, Submodule.subset_span rfl⟩) h)
      exact ⟨LinearEquiv.ofBijective φ (LinearMap.bijective_of_ne_zero hφ_ne)⟩
    -- Decompose W ρ₁ j and W ρ₂ j into copies of I_j and compare ZMod p-finranks
    have hcopies : ∀ (ρ : G →* Mat n ℤ), ∃ m : ℕ, Nonempty (W ρ j ≃ₗ[A_Fp] (Fin m → I_j)) := fun ρ => by
      haveI : IsSemisimpleModule A_Fp (intRep (ZMod p) ρ).asModule :=
        MonoidAlgebra.Submodule.instIsSemisimpleModule
      haveI : IsSemisimpleModule A_Fp (W ρ j) := inferInstance
      haveI : Module.Finite (ZMod p) (intRep (ZMod p) ρ).asModule :=
        Module.Finite.equiv (intRep (ZMod p) ρ).asModuleEquiv.symm
      haveI : Module.Finite (ZMod p) (W ρ j) :=
        Module.Finite.of_injective ((W ρ j).subtype.restrictScalars (ZMod p)) (Submodule.subtype_injective _)
      haveI : Module.Finite A_Fp (W ρ j) := Module.Finite.of_restrictScalars_finite (ZMod p) A_Fp (W ρ j)
      obtain ⟨m, T, eT, hT⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (R := A_Fp) (M := W ρ j)
      have hisoT : ∀ a : Fin m, Nonempty (T a ≃ₗ[A_Fp] I_j) := fun a => by
        haveI := hT a
        letI : AddCommGroup ↥(W ρ j) := Submodule.addCommGroup (W ρ j)
        letI : AddCommGroup ↥(T a) := Submodule.addCommGroup (T a)
        obtain ⟨eI⟩ := huniq_simple (T := ↥(T a)) (fun x => Subtype.ext (Subtype.ext (show ebar j • x.1.1 = x.1.1 from x.1.2)))
        exact ⟨eI.symm⟩
      let isoT : ∀ a : Fin m, T a ≃ₗ[A_Fp] I_j := fun a => Classical.choice (hisoT a)
      let e1 : (Π₀ a : Fin m, T a) ≃ₗ[A_Fp] ((a : Fin m) → T a) :=
        DFinsupp.linearEquivFunOnFintype (R := A_Fp) (M := fun a => T a)
      let e2 : ((a : Fin m) → T a) ≃ₗ[A_Fp] (Fin m → I_j) :=
        LinearEquiv.piCongrRight isoT
      exact ⟨m, ⟨eT.trans (e1.trans e2)⟩⟩
    obtain ⟨m₁, ⟨e1⟩⟩ := hcopies ρ₁
    obtain ⟨m₂, ⟨e2⟩⟩ := hcopies ρ₂
    have hI_pos : 0 < Module.finrank (ZMod p) I_j := by
      haveI : Nontrivial I_j := ⟨⟨0, ⟨u_j, Submodule.subset_span rfl⟩, fun h => by
        have hu0 : u_j = 0 := (congrArg Subtype.val h).symm
        have h1 := congrArg (fun a => eAlg a j 0 0) hu0
        simp [u_j] at h1⟩⟩
      exact Module.finrank_pos
    have hm1 : Module.finrank (ZMod p) (W ρ₁ j) = m₁ * Module.finrank (ZMod p) I_j := by
      rw [LinearEquiv.finrank_eq (e1.restrictScalars (ZMod p)), Module.finrank_pi_fintype]
      simp
    have hm2 : Module.finrank (ZMod p) (W ρ₂ j) = m₂ * Module.finrank (ZMod p) I_j := by
      rw [LinearEquiv.finrank_eq (e2.restrictScalars (ZMod p)), Module.finrank_pi_fintype]
      simp
    have hW_eq : Module.finrank (ZMod p) (W ρ₁ j) = Module.finrank (ZMod p) (W ρ₂ j) := by
      rw [hfinrank_W ρ₁ j, hfinrank_W ρ₂ j, hrank_eq j]
    have hm_eq : m₁ = m₂ := by
      rw [hm1, hm2] at hW_eq
      exact Nat.eq_of_mul_eq_mul_right hI_pos hW_eq
    subst hm_eq
    exact ⟨e1.trans e2.symm⟩
  let isoBlock : ∀ j : Fin s, W ρ₁ j ≃ₗ[A_Fp] W ρ₂ j := fun j => Classical.choice (hblock_iso j)
  exact ⟨(decompW ρ₁).trans ((LinearEquiv.piCongrRight isoBlock).trans (decompW ρ₂).symm)⟩

/-! Module 4c & 5: Commuting matrix subalgebras, base change, and p-adic block lift -/

def CommMat (K : Type) [Field K] {G : Type} [Group G] {n : ℕ}
    (ρ : G →* Mat n K) : Subalgebra K (Mat n K) where
  carrier := {A : Mat n K | ∀ g : G, ρ g * A = A * ρ g}
  mul_mem' := fun {A B} hA hB g => by
    calc ρ g * (A * B) = (ρ g * A) * B := (mul_assoc _ _ _).symm
      _ = (A * ρ g) * B := by rw [hA g]
      _ = A * (ρ g * B) := mul_assoc _ _ _
      _ = A * (B * ρ g) := by rw [hB g]
      _ = (A * B) * ρ g := (mul_assoc _ _ _).symm
  one_mem' := fun g => by simp
  add_mem' := fun {A B} hA hB g => by rw [mul_add, add_mul, hA g, hB g]
  zero_mem' := fun g => by simp
  algebraMap_mem' := fun c g => by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul]

noncomputable def commMatAlgEquivEnd (K : Type) [Field K] {G : Type} [Group G] {n : ℕ}
    (ρ : G →* Mat n K) :
    CommMat K ρ ≃ₐ[K] Module.End (MonoidAlgebra K G) (matRep K ρ).asModule := by
  let eqv := (matRep K ρ).asModuleEquiv
  let toEnd (A : CommMat K ρ) : Module.End (MonoidAlgebra K G) (matRep K ρ).asModule :=
    { toFun := fun v => eqv.symm (A.1.mulVec (eqv v))
      map_add' := fun u v => by simp [map_add, mulVec_add]
      map_smul' := fun r v => by
        simp only [RingHom.id_apply]
        refine MonoidAlgebra.induction_linear r (by simp) (fun r1 r2 h1 h2 => by
          simp only [add_smul, map_add, mulVec_add, h1, h2]) (fun g c => ?_)
        apply eqv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
        change A.1.mulVec ((matRep K ρ).asAlgebraHom (MonoidAlgebra.single g c) (eqv v)) =
          (matRep K ρ).asAlgebraHom (MonoidAlgebra.single g c) (A.1.mulVec (eqv v))
        rw [Representation.asAlgebraHom_single]
        change A.1.mulVec (c • (ρ g).mulVec (eqv v)) = c • (ρ g).mulVec (A.1.mulVec (eqv v))
        rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, A.2 g] }
  let fromEnd (f : Module.End (MonoidAlgebra K G) (matRep K ρ).asModule) : CommMat K ρ :=
    let fK : Module.End K (Fin n → K) :=
      eqv.toLinearMap.comp ((f.restrictScalars K).comp eqv.symm.toLinearMap)
    ⟨Matrix.toLinAlgEquiv'.symm fK, fun g => by
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      apply LinearMap.ext; intro x; funext i
      have hsm := f.map_smul (MonoidAlgebra.single g (1 : K)) (eqv.symm x)
      have hsm' := congrArg (fun v => eqv v i) hsm
      dsimp only [eqv] at hsm'
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single] at hsm'
      change ((ρ g).mulVec (eqv (f (eqv.symm x)))) i =
        (eqv (f (eqv.symm ((ρ g).mulVec x)))) i
      have h1 : eqv (MonoidAlgebra.single g (1 : K) • eqv.symm x) = (ρ g).mulVec x := by
        dsimp only [eqv]
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
          LinearEquiv.apply_symm_apply]
        simp [matRep]
      have h2 : eqv.symm ((ρ g).mulVec x) = MonoidAlgebra.single g (1 : K) • eqv.symm x := by
        apply eqv.injective; rw [LinearEquiv.apply_symm_apply, h1]
      rw [h2]
      dsimp only [eqv]
      simpa [matRep, one_smul] using hsm'.symm⟩
  refine AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap
      { toFun := toEnd
        map_add' := fun A B => LinearMap.ext fun v => by
          apply eqv.injective; simp [toEnd, add_mulVec]
        map_smul' := fun c A => LinearMap.ext fun v => by
          apply eqv.injective; simp [toEnd, smul_mulVec] }
      { toFun := fromEnd
        map_add' := fun f g => Subtype.ext (by
          apply Matrix.toLinAlgEquiv'.injective
          ext x i; simp [fromEnd, map_add])
        map_smul' := fun c f => Subtype.ext (by
          apply Matrix.toLinAlgEquiv'.injective
          ext x i; simp [fromEnd, map_smul]) }
      (LinearMap.ext fun f => LinearMap.ext fun v => by
        apply eqv.injective
        change (Matrix.toLinAlgEquiv' (fromEnd f).1) (eqv v) = eqv (f v)
        simp [fromEnd])
      (LinearMap.ext fun A => Subtype.ext (by
        apply Matrix.toLinAlgEquiv'.injective
        ext x i
        simp [fromEnd, toEnd])))
    (LinearMap.ext fun v => by apply eqv.injective; simp [toEnd])
    (fun A B => LinearMap.ext fun v => by
      apply eqv.injective; simp [toEnd, mulVec_mulVec])

/-- Linear-system base change: a `ℚ`-basis of the kernel of a finite linear system over `ℚ`
maps entrywise to an `L`-basis of the kernel over any field `L` with `φ : ℚ →+* L`. -/
lemma kernel_baseChange_basis {L : Type} [Field L] (φ : ℚ →+* L)
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix κ ι ℚ)
    (bK : Module.Basis (Fin (Module.finrank ℚ (LinearMap.ker M.mulVecLin))) ℚ
      (LinearMap.ker M.mulVecLin)) :
    let ML : Matrix κ ι L := M.map φ
    let vL : Fin (Module.finrank ℚ (LinearMap.ker M.mulVecLin)) → LinearMap.ker ML.mulVecLin :=
      fun j => ⟨fun i => φ ((bK j).1 i), by
        change ML.mulVec (fun i => φ ((bK j).1 i)) = 0
        ext k
        have hk : (M.mulVec (bK j).1) k = 0 := congrFun (bK j).2 k
        have h1 := congrArg φ hk
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero] at h1 ⊢
        exact h1⟩
    LinearIndependent L vL ∧ Submodule.span L (Set.range vL) = ⊤ := by
  classical
  intro ML vL
  let k0 := Module.finrank ℚ (LinearMap.ker M.mulVecLin)
  let u : Fin k0 → (ι → ℚ) := fun j => (bK j).1
  have hu_li : LinearIndependent ℚ u :=
    bK.linearIndependent.map' (Submodule.subtype _) (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hvL_li : LinearIndependent L vL := by
    have h1 := linearIndependent_map_fun φ hu_li
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc
    apply h1 c
    funext i
    have hi := congrArg (fun x : LinearMap.ker ML.mulVecLin => x.1 i) hc
    simpa [vL, Finset.sum_apply] using hi
  have hs : LinearIndepOn ℚ id (Set.range u) := by
    rw [linearIndepOn_id_range_iff hu_li.injective]; exact hu_li
  obtain ⟨t, _, hst, hsp, ht⟩ := exists_linearIndepOn_id_extension hs (Set.subset_univ _)
  have hsp_top : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : t → (ι → ℚ))) := by
    rw [Subtype.range_coe]; intro x _; exact hsp (Set.mem_univ x)
  let bAll : Module.Basis t ℚ (ι → ℚ) := Module.Basis.mk ht hsp_top
  haveI : Fintype t := FiniteDimensional.fintypeBasisIndex bAll
  let tComp := {x : t // x.1 ∉ Set.range u}
  have hM_comp_li : LinearIndependent ℚ (fun x : tComp => M.mulVec x.1.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let y : ι → ℚ := ∑ x : tComp, c x • x.1.1
    have hy_ker : y ∈ LinearMap.ker M.mulVecLin := by
      change M.mulVec y = 0
      rw [mulVec_sum]
      simpa [mulVec_smul] using hc
    have hy_span : y ∈ Submodule.span ℚ (Set.range u) := by
      have hrepr := bK.sum_repr ⟨y, hy_ker⟩
      have hy_eq : y = ∑ j : Fin k0, bK.repr ⟨y, hy_ker⟩ j • u j := by
        have h1 : y = (∑ j : Fin k0, bK.repr ⟨y, hy_ker⟩ j • bK j).1 := congrArg Subtype.val hrepr.symm
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hy_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hrepr_u : ∀ z ∈ Submodule.span ℚ (Set.range u), ∀ x : tComp, bAll.repr z x.1 = 0 := by
      intro z hz x
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun q a _ ha => by simp [ha]) hz
      rintro _ ⟨j, rfl⟩
      have hmem : u j ∈ t := hst ⟨j, rfl⟩
      have hbj : bAll ⟨u j, hmem⟩ = u j := Module.Basis.mk_apply ht hsp_top ⟨u j, hmem⟩
      rw [← hbj, Module.Basis.repr_self]
      have hne : x.1 ≠ ⟨u j, hmem⟩ := fun heq => x.2 ⟨j, (congrArg Subtype.val heq).symm⟩
      exact Finsupp.single_eq_of_ne hne
    intro x
    have hx0 := hrepr_u y hy_span x
    have hx1 : bAll.repr y x.1 = c x := by
      simp only [y, map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · have hbx : bAll x.1 = x.1.1 := Module.Basis.mk_apply ht hsp_top x.1
        rw [← hbx, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro x' _ hne
        have hbx' : bAll x'.1 = x'.1.1 := Module.Basis.mk_apply ht hsp_top x'.1
        rw [← hbx', Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm)), mul_zero]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    rw [← hx1, hx0]
  have hbAll_L_li : LinearIndependent L (fun x : t => fun i : ι => φ (x.1 i)) :=
    linearIndependent_map_fun φ (ht : LinearIndependent ℚ (fun x : t => x.1))
  have hcard_t : Fintype.card t = Fintype.card ι := by
    have := Module.finrank_eq_card_basis bAll
    simpa [Module.finrank_fintype_fun_eq_card] using this.symm
  have hbAll_L_sp : Submodule.span L (Set.range (fun x : t => fun i : ι => φ (x.1 i))) = ⊤ := by
    rcases isEmpty_or_nonempty t with hE | hNE
    · have hci : Fintype.card ι = 0 := by rw [← hcard_t]; exact Fintype.card_eq_zero
      haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hci
      rw [eq_top_iff]; intro v _; rw [Subsingleton.elim v 0]; exact zero_mem _
    · exact hbAll_L_li.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_fintype_fun_eq_card, hcard_t])
  have hML_comp_li : LinearIndependent L (fun x : tComp => ML.mulVec (fun i => φ (x.1.1 i))) := by
    have h1 := linearIndependent_map_fun φ hM_comp_li
    have heq : (fun x : tComp => ML.mulVec (fun i => φ (x.1.1 i))) =
        (fun x : tComp => fun k : κ => φ ((M.mulVec x.1.1) k)) := by
      funext x k
      simp only [ML, Matrix.mulVec, dotProduct, Matrix.map_apply,
        map_sum, map_mul]
    rw [heq]; exact h1
  refine ⟨hvL_li, ?_⟩
  rw [eq_top_iff]
  intro w _
  let bAllL : Module.Basis t L (ι → L) := Module.Basis.mk hbAll_L_li (le_of_eq hbAll_L_sp.symm)
  have hw_repr : w.1 = ∑ x : t, bAllL.repr w.1 x • (fun i => φ (x.1 i)) := by
    have h1 := (bAllL.sum_repr w.1).symm
    simpa [bAllL, Module.Basis.mk_apply] using h1
  have hcomp_zero : ∀ x : tComp, bAllL.repr w.1 x.1 = 0 := by
    apply Fintype.linearIndependent_iff.mp hML_comp_li
    have hw0 : ML.mulVec w.1 = 0 := w.2
    rw [hw_repr, mulVec_sum] at hw0
    rw [← hw0]
    have hsplit : ∑ x : t, ML.mulVec (bAllL.repr w.1 x • fun i => φ (x.1 i)) =
        ∑ x ∈ Finset.univ.filter (fun x : t => x.1 ∉ Set.range u),
          bAllL.repr w.1 x • ML.mulVec (fun i => φ (x.1 i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : t => x.1 ∉ Set.range u)]
      have hker0 : ∑ x ∈ Finset.univ.filter (fun x : t => ¬ x.1 ∉ Set.range u),
          ML.mulVec (bAllL.repr w.1 x • fun i => φ (x.1 i)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hmem := (Finset.mem_filter.mp hx).2
        push_neg at hmem
        rcases hmem with ⟨j, hj⟩
        rw [mulVec_smul, ← hj]
        have hvk := (vL j).2
        change ML.mulVec (fun i => φ (u j i)) = 0 at hvk
        rw [hvk, smul_zero]
      rw [hker0, add_zero]
      refine Finset.sum_congr rfl fun x _ => mulVec_smul _ _ _
    rw [hsplit]
    symm
    exact Finset.sum_subtype (Finset.univ.filter fun x : t => x.1 ∉ Set.range u)
      (fun x => by simp) (fun x => bAllL.repr w.1 x • ML.mulVec (fun i => φ (x.1 i)))
  have hw_eq : w = ∑ j : Fin k0, bAllL.repr w.1 ⟨u j, hst ⟨j, rfl⟩⟩ • vL j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [hw_repr]
    have hzero_out : ∀ x : t, x ∉ Finset.univ.image (fun j : Fin k0 => (⟨u j, hst ⟨j, rfl⟩⟩ : t)) →
        bAllL.repr w.1 x • (fun i => φ (x.1 i)) = 0 := fun x hx => by
      have hnot : x.1 ∉ Set.range u := by
        rintro ⟨j, hj⟩
        apply hx
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Subtype.ext hj⟩
      rw [hcomp_zero ⟨x, hnot⟩, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hzero_out x hx)]
    rw [Finset.sum_image (f := fun x : t => bAllL.repr w.1 x • fun i => φ (x.1 i))
      (g := fun j : Fin k0 => (⟨u j, hst ⟨j, rfl⟩⟩ : t))
      (fun j1 _ j2 _ h => hu_li.injective (congrArg (Subtype.val : t → (ι → ℚ)) h))]
    rfl
  rw [hw_eq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

set_option maxHeartbeats 800000 in
/-- Base change for `CommMat` and its center from `ℚ` to `ℚ_[p]`. -/
lemma commMat_and_center_baseChange {G : Type} [Group G] [Fintype G] {n p : ℕ} [Fact p.Prime]
    (ρZ : G →* Mat n ℤ) :
    let E_Q := CommMat ℚ ((castMat ℚ).toMonoidHom.comp ρZ)
    let E_Qp := CommMat ℚ_[p] ((castMat ℚ_[p]).toMonoidHom.comp ρZ)
    let emb : E_Q →ₐ[ℚ] E_Qp :=
      { toFun := fun A => ⟨(Rat.castHom ℚ_[p]).mapMatrix A.1, fun g => by
          have hA : castMat ℚ (ρZ g) * A.1 = A.1 * castMat ℚ (ρZ g) := A.2 g
          have h := congrArg (Rat.castHom ℚ_[p]).mapMatrix hA
          have hc : (Rat.castHom ℚ_[p]).mapMatrix (castMat ℚ (ρZ g)) = castMat ℚ_[p] (ρZ g) := by
            ext i j; simp [castMat]
          change castMat ℚ_[p] (ρZ g) * _ = _ * castMat ℚ_[p] (ρZ g)
          simpa only [map_mul, hc] using h⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        commutes' := fun q => Subtype.ext (by
          ext i j
          change (Rat.castHom ℚ_[p]) ((algebraMap ℚ (Mat n ℚ) q) i j) =
            (algebraMap ℚ_[p] (Mat n ℚ_[p]) (algebraMap ℚ ℚ_[p] q)) i j
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero]
          split_ifs <;> simp) }
    Module.finrank ℚ_[p] E_Qp = Module.finrank ℚ E_Q ∧
    (∀ (bQ : Module.Basis (Fin (Module.finrank ℚ E_Q)) ℚ E_Q),
      Submodule.span ℚ_[p] (Set.range (fun j => emb (bQ j))) = ⊤) ∧
    (∀ (bZ : Module.Basis (Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q))) ℚ
        (Subalgebra.center ℚ E_Q)),
      ∃ (hmem : ∀ j, emb (bZ j).1 ∈ Subalgebra.center ℚ_[p] E_Qp),
      let vZ : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)) → Subalgebra.center ℚ_[p] E_Qp :=
        fun j => ⟨emb (bZ j).1, hmem j⟩
      LinearIndependent ℚ_[p] vZ ∧ Submodule.span ℚ_[p] (Set.range vZ) = ⊤) := by
  classical
  intro E_Q E_Qp emb
  -- Commutator linear system helper: for a finite family F : κ0 → Mat n K,
  -- A commutes with all F k iff uncurry A ∈ ker (commSys F).mulVecLin
  let commSys (K : Type) [Field K] {κ0 : Type} [Fintype κ0] [DecidableEq κ0]
      (F : κ0 → Mat n K) : Matrix (κ0 × Fin n × Fin n) (Fin n × Fin n) K :=
    Matrix.of fun k_ij ab =>
      (if ab.2 = k_ij.2.2 then F k_ij.1 k_ij.2.1 ab.1 else 0) -
      (if ab.1 = k_ij.2.1 then F k_ij.1 ab.2 k_ij.2.2 else 0)
  have hcommSys_apply : ∀ (K : Type) [Field K] {κ0 : Type} [Fintype κ0] [DecidableEq κ0]
      (F : κ0 → Mat n K) (A : Mat n K) (k : κ0) (i j : Fin n),
      (commSys K F).mulVec (fun ab => A ab.1 ab.2) (k, i, j) = (F k * A - A * F k) i j := by
    intro K _ κ0 _ _ F A k i j
    simp only [Matrix.mulVec, dotProduct, commSys, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.sub_apply, Matrix.mul_apply]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro a _ hai; simp [hai]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
  -- Part 1: Base change for E_Q -> E_Qp
  let FQ : G → Mat n ℚ := fun g => castMat ℚ (ρZ g)
  let FQp : G → Mat n ℚ_[p] := fun g => castMat ℚ_[p] (ρZ g)
  let M1 := commSys ℚ FQ
  have hM1_map : M1.map (Rat.castHom ℚ_[p]) = commSys ℚ_[p] FQp := by
    ext ⟨g, i, j⟩ ⟨a, b⟩
    simp only [M1, commSys, Matrix.map_apply, Matrix.of_apply, map_sub]
    have hcast : ∀ x y, (Rat.castHom ℚ_[p]) (FQ g x y) = FQp g x y := fun x y => by
      simp [FQ, FQp, castMat]
    split_ifs <;> simp [hcast]
  let eqvE (K : Type) [Field K] (F : G → Mat n K) (ρ : G →* Mat n K) (hF : ∀ g, F g = ρ g) :
      CommMat K ρ ≃ₗ[K] LinearMap.ker (commSys K F).mulVecLin :=
    LinearEquiv.ofLinearMap
      { toFun := fun A => ⟨fun ab => A.1 ab.1 ab.2, by
          change (commSys K F).mulVec (fun ab => A.1 ab.1 ab.2) = 0
          ext ⟨g, i, j⟩
          rw [hcommSys_apply, hF g, A.2 g, sub_self, Matrix.zero_apply, Pi.zero_apply]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun v => ⟨Matrix.of fun i j => v.1 (i, j), fun g => by
          ext i j
          have hv : (commSys K F).mulVec (fun ab => (Matrix.of fun i' j' => v.1 (i', j')) ab.1 ab.2) (g, i, j) = 0 :=
            congrFun v.2 (g, i, j)
          rw [hcommSys_apply, hF g, Matrix.sub_apply, sub_eq_zero] at hv
          exact hv⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (LinearMap.ext fun _ => rfl)
      (LinearMap.ext fun _ => rfl)
  let eEQ := eqvE ℚ FQ ((castMat ℚ).toMonoidHom.comp ρZ) (fun _ => rfl)
  let eEQp := eqvE ℚ_[p] FQp ((castMat ℚ_[p]).toMonoidHom.comp ρZ) (fun _ => rfl)
  have hfin_ker1 : Module.finrank ℚ E_Q = Module.finrank ℚ (LinearMap.ker M1.mulVecLin) :=
    LinearEquiv.finrank_eq eEQ
  let bQ0 : Module.Basis (Fin (Module.finrank ℚ E_Q)) ℚ E_Q := Module.finBasis ℚ E_Q
  let bKer1 : Module.Basis (Fin (Module.finrank ℚ (LinearMap.ker M1.mulVecLin))) ℚ
      (LinearMap.ker M1.mulVecLin) := (bQ0.map eEQ).reindex (finCongr hfin_ker1)
  obtain ⟨hv1_li, hv1_sp⟩ := kernel_baseChange_basis (Rat.castHom ℚ_[p]) M1 bKer1
  have hfin_EQp : Module.finrank ℚ_[p] E_Qp = Module.finrank ℚ E_Q := by
    let bKer1L : Module.Basis (Fin (Module.finrank ℚ (LinearMap.ker M1.mulVecLin))) ℚ_[p]
        (LinearMap.ker (M1.map (Rat.castHom ℚ_[p])).mulVecLin) :=
      Module.Basis.mk hv1_li (le_of_eq hv1_sp.symm)
    have h1 := Module.finrank_eq_card_basis bKer1L
    rw [Fintype.card_fin] at h1
    rw [LinearEquiv.finrank_eq eEQp, ← hM1_map, h1, ← hfin_ker1]
  have hspan_EQp : ∀ (bQ : Module.Basis (Fin (Module.finrank ℚ E_Q)) ℚ E_Q),
      Submodule.span ℚ_[p] (Set.range (fun j => emb (bQ j))) = ⊤ := by
    intro bQ
    have hli_bQ : LinearIndependent ℚ_[p] (fun j => emb (bQ j)) := by
      have hli0 : LinearIndependent ℚ (fun j : Fin (Module.finrank ℚ E_Q) => fun ab : Fin n × Fin n => (bQ j).1 ab.1 ab.2) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        apply Fintype.linearIndependent_iff.mp bQ.linearIndependent c
        apply Subtype.ext; ext a b
        have h1 := congrFun hc (a, b)
        simpa [AddSubmonoidClass.coe_finset_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply] using h1
      have hliL := linearIndependent_map_fun (Rat.castHom ℚ_[p]) hli0
      rw [Fintype.linearIndependent_iff] at hliL ⊢
      intro c hc
      apply hliL c
      funext ⟨a, b⟩
      have hab := congrArg (fun X : E_Qp => X.1 a b) hc
      simpa [emb, AddSubmonoidClass.coe_finset_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply] using hab
    rcases isEmpty_or_nonempty (Fin (Module.finrank ℚ E_Q)) with hE | hNE
    · have h0 : Module.finrank ℚ_[p] E_Qp = 0 := by
        have hfin0 : Module.finrank ℚ E_Q = 0 := by
          haveI := hE
          have hc0 : Fintype.card (Fin (Module.finrank ℚ E_Q)) = 0 := Fintype.card_eq_zero
          rwa [Fintype.card_fin] at hc0
        rw [hfin_EQp, hfin0]
      haveI : Subsingleton E_Qp := Module.finrank_zero_iff.mp h0
      rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact zero_mem _
    · exact hli_bQ.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfin_EQp])
  -- Part 2: Base change for center ℚ E_Q -> center ℚ_[p] E_Qp
  have hmem_cent : ∀ (A : Subalgebra.center ℚ E_Q), emb A.1 ∈ Subalgebra.center ℚ_[p] E_Qp := by
    intro A
    rw [Subalgebra.mem_center_iff]
    intro X
    have hX_mem : X ∈ Submodule.span ℚ_[p] (Set.range (fun j => emb (bQ0 j))) := by
      rw [hspan_EQp bQ0]; trivial
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => by
      rw [add_mul, mul_add, hu, hv]) (fun q u _ hu => by
      rw [smul_mul_assoc, mul_smul_comm, hu]) hX_mem
    rintro _ ⟨j, rfl⟩
    rw [← map_mul, ← map_mul, (Subalgebra.mem_center_iff.mp A.2) (bQ0 j)]
  let dQ := Module.finrank ℚ E_Q
  let F2Q : G ⊕ Fin dQ → Mat n ℚ := Sum.elim FQ (fun k => (bQ0 k).1)
  let F2Qp : G ⊕ Fin dQ → Mat n ℚ_[p] := Sum.elim FQp (fun k => (emb (bQ0 k)).1)
  let M2 := commSys ℚ F2Q
  have hM2_map : M2.map (Rat.castHom ℚ_[p]) = commSys ℚ_[p] F2Qp := by
    ext ⟨s, i, j⟩ ⟨a, b⟩
    simp only [M2, commSys, Matrix.map_apply, Matrix.of_apply, map_sub]
    have hcast : ∀ x y, (Rat.castHom ℚ_[p]) (F2Q s x y) = F2Qp s x y := fun x y => by
      cases s with
      | inl g => simp [F2Q, F2Qp, FQ, FQp, castMat]
      | inr k => simp [F2Q, F2Qp, emb]
    split_ifs <;> simp [hcast]
  let eqvZQ : Subalgebra.center ℚ E_Q ≃ₗ[ℚ] LinearMap.ker M2.mulVecLin :=
    LinearEquiv.ofLinearMap
      { toFun := fun A => ⟨fun ab => A.1.1 ab.1 ab.2, by
          change M2.mulVec (fun ab => A.1.1 ab.1 ab.2) = 0
          ext ⟨s, i, j⟩
          rw [hcommSys_apply]
          cases s with
          | inl g =>
            change (FQ g * A.1.1 - A.1.1 * FQ g) i j = 0
            have hAg : FQ g * A.1.1 = A.1.1 * FQ g := A.1.2 g
            rw [hAg, sub_self, Matrix.zero_apply]
          | inr k =>
            have hc : (bQ0 k).1 * A.1.1 = A.1.1 * (bQ0 k).1 :=
              congrArg Subtype.val ((Subalgebra.mem_center_iff.mp A.2) (bQ0 k))
            change ((bQ0 k).1 * A.1.1 - A.1.1 * (bQ0 k).1) i j = 0
            rw [hc, sub_self, Matrix.zero_apply]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun v =>
          let Mv : Mat n ℚ := Matrix.of fun i j => v.1 (i, j)
          have hMv_E : Mv ∈ E_Q := fun g => by
            ext i j
            have hv : M2.mulVec (fun ab => Mv ab.1 ab.2) (Sum.inl g, i, j) = 0 :=
              congrFun v.2 (Sum.inl g, i, j)
            rw [hcommSys_apply, Matrix.sub_apply, sub_eq_zero] at hv
            exact hv
          ⟨⟨Mv, hMv_E⟩, by
            rw [Subalgebra.mem_center_iff]
            intro X
            have hX : X = ∑ k : Fin dQ, bQ0.repr X k • bQ0 k := (bQ0.sum_repr X).symm
            rw [hX, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_mul_assoc, mul_smul_comm]
            congr 1
            apply Subtype.ext; ext i j
            have hv : M2.mulVec (fun ab => Mv ab.1 ab.2) (Sum.inr k, i, j) = 0 :=
              congrFun v.2 (Sum.inr k, i, j)
            rw [hcommSys_apply, Matrix.sub_apply, sub_eq_zero] at hv
            exact hv⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (LinearMap.ext fun _ => Subtype.ext (funext fun ⟨_, _⟩ => rfl))
      (LinearMap.ext fun _ => Subtype.ext (Subtype.ext (by ext _ _; rfl)))
  let eqvZQp : Subalgebra.center ℚ_[p] E_Qp ≃ₗ[ℚ_[p]] LinearMap.ker (commSys ℚ_[p] F2Qp).mulVecLin :=
    LinearEquiv.ofLinearMap
      { toFun := fun A => ⟨fun ab => A.1.1 ab.1 ab.2, by
          change (commSys ℚ_[p] F2Qp).mulVec (fun ab => A.1.1 ab.1 ab.2) = 0
          ext ⟨s, i, j⟩
          rw [hcommSys_apply]
          cases s with
          | inl g =>
            change (FQp g * A.1.1 - A.1.1 * FQp g) i j = 0
            have hAg : FQp g * A.1.1 = A.1.1 * FQp g := A.1.2 g
            rw [hAg, sub_self, Matrix.zero_apply]
          | inr k =>
            have hc : (emb (bQ0 k)).1 * A.1.1 = A.1.1 * (emb (bQ0 k)).1 :=
              congrArg Subtype.val ((Subalgebra.mem_center_iff.mp A.2) (emb (bQ0 k)))
            change ((emb (bQ0 k)).1 * A.1.1 - A.1.1 * (emb (bQ0 k)).1) i j = 0
            rw [hc, sub_self, Matrix.zero_apply]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun v =>
          let Mv : Mat n ℚ_[p] := Matrix.of fun i j => v.1 (i, j)
          have hMv_E : Mv ∈ E_Qp := fun g => by
            ext i j
            have hv : (commSys ℚ_[p] F2Qp).mulVec (fun ab => Mv ab.1 ab.2) (Sum.inl g, i, j) = 0 :=
              congrFun v.2 (Sum.inl g, i, j)
            rw [hcommSys_apply, Matrix.sub_apply, sub_eq_zero] at hv
            exact hv
          ⟨⟨Mv, hMv_E⟩, by
            rw [Subalgebra.mem_center_iff]
            intro X
            have hX_mem : X ∈ Submodule.span ℚ_[p] (Set.range (fun j => emb (bQ0 j))) := by
              rw [hspan_EQp bQ0]; trivial
            refine Submodule.span_induction ?_ (by simp) (fun u w _ _ hu hw => by
              rw [add_mul, mul_add, hu, hw]) (fun q u _ hu => by
              rw [smul_mul_assoc, mul_smul_comm, hu]) hX_mem
            rintro _ ⟨k, rfl⟩
            apply Subtype.ext; ext i j
            have hv : (commSys ℚ_[p] F2Qp).mulVec (fun ab => Mv ab.1 ab.2) (Sum.inr k, i, j) = 0 :=
              congrFun v.2 (Sum.inr k, i, j)
            rw [hcommSys_apply, Matrix.sub_apply, sub_eq_zero] at hv
            exact hv⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (LinearMap.ext fun _ => Subtype.ext (funext fun ⟨_, _⟩ => rfl))
      (LinearMap.ext fun _ => Subtype.ext (Subtype.ext (by ext _ _; rfl)))
  refine ⟨hfin_EQp, hspan_EQp, fun bZ => ?_⟩
  refine ⟨fun j => hmem_cent (bZ j), ?_⟩
  have hfin_Z : Module.finrank ℚ (Subalgebra.center ℚ E_Q) = Module.finrank ℚ (LinearMap.ker M2.mulVecLin) :=
    LinearEquiv.finrank_eq eqvZQ
  let bKer2 : Module.Basis (Fin (Module.finrank ℚ (LinearMap.ker M2.mulVecLin))) ℚ
      (LinearMap.ker M2.mulVecLin) := (bZ.map eqvZQ).reindex (finCongr hfin_Z)
  obtain ⟨hv2_li, hv2_sp⟩ := kernel_baseChange_basis (Rat.castHom ℚ_[p]) M2 bKer2
  have hfin_ZQp : Module.finrank ℚ_[p] (Subalgebra.center ℚ_[p] E_Qp) =
      Module.finrank ℚ (Subalgebra.center ℚ E_Q) := by
    let bKer2L : Module.Basis (Fin (Module.finrank ℚ (LinearMap.ker M2.mulVecLin))) ℚ_[p]
        (LinearMap.ker (M2.map (Rat.castHom ℚ_[p])).mulVecLin) :=
      Module.Basis.mk hv2_li (le_of_eq hv2_sp.symm)
    have h1 := Module.finrank_eq_card_basis bKer2L
    rw [Fintype.card_fin] at h1
    rw [LinearEquiv.finrank_eq eqvZQp, ← hM2_map, h1, ← hfin_Z]
  let vKer2 : Fin (Module.finrank ℚ (LinearMap.ker M2.mulVecLin)) →
      LinearMap.ker (M2.map (Rat.castHom ℚ_[p])).mulVecLin :=
    fun j => ⟨fun ab => (Rat.castHom ℚ_[p]) ((bKer2 j).1 ab), by
      change (M2.map (Rat.castHom ℚ_[p])).mulVec _ = 0
      ext k
      have hk : (M2.mulVec (bKer2 j).1) k = 0 := congrFun (bKer2 j).2 k
      have h1 := congrArg (Rat.castHom ℚ_[p]) hk
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_zero] at h1 ⊢
      exact h1⟩
  let toCent : LinearMap.ker (M2.map (Rat.castHom ℚ_[p])).mulVecLin →ₗ[ℚ_[p]]
      Subalgebra.center ℚ_[p] E_Qp :=
    { toFun := fun z => eqvZQp.symm ⟨z.1, by rw [← hM2_map]; exact z.2⟩
      map_add' := fun u v => by
        have h : (⟨(u + v).1, by rw [← hM2_map]; exact (u + v).2⟩ : LinearMap.ker (commSys ℚ_[p] F2Qp).mulVecLin) =
            ⟨u.1, by rw [← hM2_map]; exact u.2⟩ + ⟨v.1, by rw [← hM2_map]; exact v.2⟩ := rfl
        rw [h, map_add]
      map_smul' := fun c u => by
        have h : (⟨(c • u).1, by rw [← hM2_map]; exact (c • u).2⟩ : LinearMap.ker (commSys ℚ_[p] F2Qp).mulVecLin) =
            c • ⟨u.1, by rw [← hM2_map]; exact u.2⟩ := rfl
        rw [h, map_smul]; rfl }
  have htoCent_eq : ∀ j : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)),
      toCent (vKer2 (finCongr hfin_Z j)) = ⟨emb (bZ j).1, hmem_cent (bZ j)⟩ := fun j => by
    apply Subtype.ext; apply Subtype.ext; ext a b
    change (Rat.castHom ℚ_[p]) ((bKer2 (finCongr hfin_Z j)).1 (a, b)) = (Rat.castHom ℚ_[p]) ((bZ j).1.1 a b)
    have hb : bKer2 (finCongr hfin_Z j) = eqvZQ (bZ j) := by
      simp [bKer2]
    rw [hb]; rfl
  have hvZ_li : LinearIndependent ℚ_[p]
      (fun j => (⟨emb (bZ j).1, hmem_cent (bZ j)⟩ : Subalgebra.center ℚ_[p] E_Qp)) := by
    have hli0 : LinearIndependent ℚ (fun j : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)) =>
        fun ab : Fin n × Fin n => (bZ j).1.1 ab.1 ab.2) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : ∑ j : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)), c j • bZ j = 0 := by
        apply Subtype.ext; apply Subtype.ext; ext a b
        have h1 := congrFun hc (a, b)
        simpa [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_apply] using h1
      have hrep := congrArg bZ.repr h0
      intro j
      have hj := congrArg (fun f => f j) hrep
      simp only [map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.coe_zero, Pi.zero_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · simpa using hj
      · intro i _ hij; simp [Finsupp.single_eq_of_ne hij.symm]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    have hliL := linearIndependent_map_fun (Rat.castHom ℚ_[p]) hli0
    intro l1 l2 h
    have hzero := (Fintype.linearIndependent_iff.mp hliL) (fun j => l1 j - l2 j) (by
      funext ⟨a, b⟩
      have h1 := congrArg (fun X : Subalgebra.center ℚ_[p] E_Qp => X.1.1 a b) h
      simp only [Finsupp.linearCombination_apply] at h1
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ_[p] (⟨emb (bZ j).1, hmem_cent (bZ j)⟩ : Subalgebra.center ℚ_[p] E_Qp)),
        Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ_[p] (⟨emb (bZ j).1, hmem_cent (bZ j)⟩ : Subalgebra.center ℚ_[p] E_Qp))] at h1
      have h2 : (∑ j, l1 j * (Rat.castHom ℚ_[p]) ((bZ j).1.1 a b)) =
          ∑ j, l2 j * (Rat.castHom ℚ_[p]) ((bZ j).1.1 a b) := by
        simpa [emb, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_apply] using h1
      have h3 : ∑ j, (l1 j - l2 j) * (Rat.castHom ℚ_[p]) ((bZ j).1.1 a b) = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, h2, sub_self]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3)
    ext j
    exact sub_eq_zero.mp (hzero j)
  refine ⟨hvZ_li, ?_⟩
  rw [eq_top_iff]
  intro x _
  let yKer : LinearMap.ker (M2.map (Rat.castHom ℚ_[p])).mulVecLin :=
    ⟨(eqvZQp x).1, by rw [hM2_map]; exact (eqvZQp x).2⟩
  have hy_mem : yKer ∈ Submodule.span ℚ_[p] (Set.range vKer2) := by
    rw [hv2_sp]; trivial
  have hmap : toCent yKer ∈ Submodule.span ℚ_[p]
      (Set.range fun j => (⟨emb (bZ j).1, hmem_cent (bZ j)⟩ : Subalgebra.center ℚ_[p] E_Qp)) := by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu => by rw [map_smul]; exact Submodule.smul_mem _ c hu) hy_mem
    rintro _ ⟨j, rfl⟩
    have hj : toCent (vKer2 j) = ⟨emb (bZ ((finCongr hfin_Z).symm j)).1, hmem_cent _⟩ := by
      have h := htoCent_eq ((finCongr hfin_Z).symm j)
      simpa using h
    rw [hj]
    exact Submodule.subset_span ⟨(finCongr hfin_Z).symm j, rfl⟩
  have hx_eq : toCent yKer = x := eqvZQp.symm_apply_apply x
  rwa [hx_eq] at hmap

/-! Wrapper Field for a p-adic block `T` -/

structure PadicBlockField {p n : ℕ} [Fact p.Prime] (T : ClosedPadicSubrng p (Fin n)) where
  mat : Mat n ℚ_[p]
  mem : ∃ (m : ℕ) (t : Mat n ℤ_[p]), t ∈ T.carrier ∧ (p : ℚ_[p]) ^ m • mat = PadicInt.Coe.ringHom.mapMatrix t

namespace PadicBlockField

variable {p n : ℕ} [Fact p.Prime] {T : ClosedPadicSubrng p (Fin n)}

lemma ext {x y : PadicBlockField T} (h : x.mat = y.mat) : x = y := by
  cases x; cases y; congr

lemma coe_injective_mat :
    Function.Injective ((PadicInt.Coe.ringHom (p := p)).mapMatrix : Mat n ℤ_[p] →+* Mat n ℚ_[p]) := by
  intro A B h
  ext i j
  have hij := congrFun (congrFun h i) j
  exact Subtype.ext hij

/-- Build `Field`, `Algebra ℚ_[p]`, and `finrank ℚ_[p] = f` on `PadicBlockField T` from `padic_field_lift`. -/
lemma structure_of_lift {f : ℕ} (hf : 0 < f) (α : Mat n ℤ_[p]) (hα : α ∈ T.carrier)
    (hcomm : ∀ x ∈ T.carrier, ∀ y ∈ T.carrier, x * y = y * x)
    (huniq : ∀ x ∈ T.carrier, ∃! c : Fin f → ℤ_[p], x = ∑ j : Fin f, c j • T.powU α j)
    (hinv : ∀ x ∈ T.carrier, toZModMat x ≠ 0 → ∃ y ∈ T.carrier, x * y = T.u ∧ y * x = T.u)
    (hu_ne : T.u ≠ 0) :
    ∃ (instF : Field (PadicBlockField T)) (instA : @Algebra ℚ_[p] (PadicBlockField T) _ instF.toSemiring),
      letI : Field (PadicBlockField T) := instF
      letI : Algebra ℚ_[p] (PadicBlockField T) := instA
      (∀ x y : PadicBlockField T, (x + y).mat = x.mat + y.mat) ∧
      (∀ x y : PadicBlockField T, (x * y).mat = x.mat * y.mat) ∧
      ((1 : PadicBlockField T).mat = PadicInt.Coe.ringHom.mapMatrix T.u) ∧
      (∀ (q : ℚ_[p]) (x : PadicBlockField T), (q • x).mat = q • x.mat) ∧
      Module.finrank ℚ_[p] (PadicBlockField T) = f ∧
      (∀ x : PadicBlockField T, IsIntegral ℤ x →
        ∃ t ∈ T.carrier, x.mat = PadicInt.Coe.ringHom.mapMatrix t) ∧
      (∃ b : Module.Basis (Fin f) ℚ_[p] (PadicBlockField T),
        (∀ j, ∃ t ∈ T.carrier, (b j).mat = PadicInt.Coe.ringHom.mapMatrix t) ∧
        (∀ x : PadicBlockField T,
          (∃ t ∈ T.carrier, x.mat = PadicInt.Coe.ringHom.mapMatrix t) ↔
            ∀ j : Fin f, ‖b.repr x j‖ ≤ 1)) := by
  classical
  let coeM : Mat n ℤ_[p] →+* Mat n ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
  have hpQ_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- Operations on PadicBlockField T
  let addF (x y : PadicBlockField T) : PadicBlockField T :=
    ⟨x.mat + y.mat, by
      rcases x.mem with ⟨mx, tx, htx, hx⟩
      rcases y.mem with ⟨my, ty, hty, hy⟩
      refine ⟨mx + my, (p : ℤ_[p]) ^ my • tx + (p : ℤ_[p]) ^ mx • ty,
        T.add_mem (T.smul_mem _ htx) (T.smul_mem _ hty), ?_⟩
      rw [smul_add, map_add]
      congr 1
      · calc (p : ℚ_[p]) ^ (mx + my) • x.mat
            = (p : ℚ_[p]) ^ my • ((p : ℚ_[p]) ^ mx • x.mat) := by rw [pow_add, mul_comm, mul_smul]
          _ = (p : ℚ_[p]) ^ my • coeM tx := by rw [hx]
          _ = coeM ((p : ℤ_[p]) ^ my • tx) := by ext i j; simp [coeM]
      · calc (p : ℚ_[p]) ^ (mx + my) • y.mat
            = (p : ℚ_[p]) ^ mx • ((p : ℚ_[p]) ^ my • y.mat) := by rw [pow_add, mul_smul]
          _ = (p : ℚ_[p]) ^ mx • coeM ty := by rw [hy]
          _ = coeM ((p : ℤ_[p]) ^ mx • ty) := by ext i j; simp [coeM]⟩
  let negF (x : PadicBlockField T) : PadicBlockField T :=
    ⟨-x.mat, by
      rcases x.mem with ⟨m, t, ht, hx⟩
      exact ⟨m, -t, T.neg_mem ht, by rw [smul_neg, hx, map_neg]⟩⟩
  let zeroF : PadicBlockField T := ⟨0, ⟨0, 0, T.zero_mem, by simp⟩⟩
  let oneF : PadicBlockField T := ⟨coeM T.u, ⟨0, T.u, T.u_mem, by simp [coeM]⟩⟩
  let mulF (x y : PadicBlockField T) : PadicBlockField T :=
    ⟨x.mat * y.mat, by
      rcases x.mem with ⟨mx, tx, htx, hx⟩
      rcases y.mem with ⟨my, ty, hty, hy⟩
      refine ⟨mx + my, tx * ty, T.mul_mem htx hty, ?_⟩
      calc (p : ℚ_[p]) ^ (mx + my) • (x.mat * y.mat)
          = ((p : ℚ_[p]) ^ mx • x.mat) * ((p : ℚ_[p]) ^ my • y.mat) := by
            rw [pow_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = coeM tx * coeM ty := by rw [hx, hy]
        _ = coeM (tx * ty) := (map_mul coeM tx ty).symm⟩
  let smulF (q : ℚ_[p]) (x : PadicBlockField T) : PadicBlockField T :=
    ⟨q • x.mat, by
      rcases x.mem with ⟨mx, tx, htx, hx⟩
      -- Find k such that ‖p^k * q‖ ≤ 1
      have hexk : ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * q‖ ≤ 1 := by
        by_cases hq : q = 0
        · exact ⟨0, by simp [hq]⟩
        · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (mat_p_inv_nonneg (p := p)) (mat_p_inv_lt_one (p := p))
          have hpos : 0 < ‖q‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hq)
          obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp ht) ‖q‖⁻¹ hpos
          refine ⟨k, ?_⟩
          have h1 := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg mat_p_inv_nonneg _)] at h1
          rw [norm_mul, norm_pow, Padic.norm_p]
          exact (mul_le_mul_of_nonneg_right h1.le (norm_nonneg q)).trans
            (by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)])
      rcases hexk with ⟨k, hk⟩
      let cZ : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * q, hk⟩
      refine ⟨k + mx, cZ • tx, T.smul_mem cZ htx, ?_⟩
      rw [pow_add, mul_smul, smul_comm ((p : ℚ_[p]) ^ mx), smul_smul, hx]
      ext i j; simp [cZ]; rfl⟩
  -- Basis elements eB j = coeM (T.powU α j)
  let eB (j : Fin f) : PadicBlockField T :=
    ⟨coeM (T.powU α j), ⟨0, T.powU α j, T.powU_mem hα j, by simp [coeM]⟩⟩
  -- Every x ∈ PadicBlockField T has a unique ℚ_[p]-expansion ∑ j, c j • (eB j).mat
  have hcoord_ex : ∀ x : PadicBlockField T,
      ∃! c : Fin f → ℚ_[p], x.mat = ∑ j : Fin f, c j • (eB j).mat := by
    intro x
    rcases x.mem with ⟨m, t, ht, hxt⟩
    obtain ⟨cZ, hcZ, _⟩ := huniq t ht
    refine ⟨fun j => ((p : ℚ_[p]) ^ m)⁻¹ * (cZ j : ℚ_[p]), ?_, ?_⟩
    · have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m hpQ_ne
      apply smul_right_injective (Mat n ℚ_[p]) hpm
      dsimp only
      rw [hxt, hcZ, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_inv_cancel_left₀ hpm]
      ext a b; simp [coeM, eB]; left; rfl
    · intro c' hc'
      -- Show c' = fun j => p^m⁻¹ * cZ j via clearing denominators
      have hexN : ∃ N : ℕ, ∀ j : Fin f, ‖(p : ℚ_[p]) ^ N * (c' j - ((p : ℚ_[p]) ^ m)⁻¹ * (cZ j : ℚ_[p]))‖ ≤ 1 := by
        let diff : Fin f → ℚ_[p] := fun j => c' j - ((p : ℚ_[p]) ^ m)⁻¹ * (cZ j : ℚ_[p])
        have h1 : ∀ j : Fin f, ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * diff j‖ ≤ 1 := fun j => by
          by_cases h0 : diff j = 0
          · exact ⟨0, by simp [h0]⟩
          · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (mat_p_inv_nonneg (p := p)) (mat_p_inv_lt_one (p := p))
            obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp ht) ‖diff j‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr h0))
            refine ⟨k, ?_⟩
            have hlt := hk k le_rfl
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg mat_p_inv_nonneg _)] at hlt
            rw [norm_mul, norm_pow, Padic.norm_p]
            exact (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)).trans
              (by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)])
        choose ks hks using h1
        let N := Finset.univ.sup ks
        refine ⟨N, fun j => ?_⟩
        have hle : ks j ≤ N := Finset.le_sup (Finset.mem_univ j)
        rw [show (p : ℚ_[p]) ^ N = (p : ℚ_[p]) ^ (N - ks j) * (p : ℚ_[p]) ^ (ks j) by
          rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc, norm_mul, norm_pow, Padic.norm_p]
        calc ((p : ℝ)⁻¹) ^ (N - ks j) * ‖(p : ℚ_[p]) ^ ks j * diff j‖
            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ mat_p_inv_nonneg mat_p_inv_lt_one.le) (hks j)
              (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      rcases hexN with ⟨N, hN⟩
      let dZ : Fin f → ℤ_[p] := fun j => ⟨(p : ℚ_[p]) ^ N * (c' j - ((p : ℚ_[p]) ^ m)⁻¹ * (cZ j : ℚ_[p])), hN j⟩
      have hsum0 : ∑ j : Fin f, dZ j • T.powU α j = 0 := by
        apply coe_injective_mat
        rw [map_sum, map_zero]
        have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m hpQ_ne
        have hdiff0 : ∑ j : Fin f, (c' j - ((p : ℚ_[p]) ^ m)⁻¹ * (cZ j : ℚ_[p])) • (eB j).mat = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, ← hc']
          have hr : ∑ j : Fin f, (((p : ℚ_[p]) ^ m)⁻¹ * (cZ j : ℚ_[p])) • (eB j).mat = x.mat := by
            apply smul_right_injective (Mat n ℚ_[p]) hpm
            dsimp only
            rw [hxt, hcZ, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, mul_inv_cancel_left₀ hpm]
            ext a b; simp [coeM, eB]; left; rfl
          rw [hr, sub_self]
        have h1 := congrArg ((p : ℚ_[p]) ^ N • ·) hdiff0
        rw [Finset.smul_sum, smul_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        ext a b; simp [coeM, eB, dZ]; rfl
      have hdZ0 : dZ = 0 := by
        obtain ⟨c0, hc0, hcu⟩ := huniq 0 T.zero_mem
        have h1 := hcu dZ hsum0.symm
        have h2 := hcu 0 (by simp)
        rw [h1, ← h2]
      funext j
      have hj0 : (dZ j : ℚ_[p]) = 0 := congrArg (fun u : ℤ_[p] => (u : ℚ_[p])) (congrFun hdZ0 j)
      have hpN : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N hpQ_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left hpN)
  -- Commutativity and multiplicative inverses
  have hmul_comm : ∀ x y : PadicBlockField T, x.mat * y.mat = y.mat * x.mat := by
    intro x y
    rcases x.mem with ⟨mx, tx, htx, hx⟩
    rcases y.mem with ⟨my, ty, hty, hy⟩
    have hpm : (p : ℚ_[p]) ^ (mx + my) ≠ 0 := pow_ne_zero _ hpQ_ne
    apply smul_right_injective (Mat n ℚ_[p]) hpm
    dsimp only
    calc (p : ℚ_[p]) ^ (mx + my) • (x.mat * y.mat)
        = ((p : ℚ_[p]) ^ mx • x.mat) * ((p : ℚ_[p]) ^ my • y.mat) := by
          rw [pow_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = coeM (tx * ty) := by rw [hx, hy, map_mul]
      _ = coeM (ty * tx) := by rw [hcomm tx htx ty hty]
      _ = ((p : ℚ_[p]) ^ my • y.mat) * ((p : ℚ_[p]) ^ mx • x.mat) := by rw [map_mul, hx, hy]
      _ = (p : ℚ_[p]) ^ (mx + my) • (y.mat * x.mat) := by
          rw [pow_add, mul_comm ((p : ℚ_[p]) ^ mx), Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul_one : ∀ x : PadicBlockField T, x.mat * coeM T.u = x.mat := by
    intro x
    rcases x.mem with ⟨mx, tx, htx, hx⟩
    have hpm : (p : ℚ_[p]) ^ mx ≠ 0 := pow_ne_zero _ hpQ_ne
    apply smul_right_injective (Mat n ℚ_[p]) hpm
    dsimp only
    rw [← Matrix.smul_mul, hx, ← map_mul, T.mul_u tx htx]
  have hone_mul : ∀ x : PadicBlockField T, coeM T.u * x.mat = x.mat := fun x => by
    rw [hmul_comm oneF x, hmul_one x]
  have hex_inv : ∀ x : PadicBlockField T, x ≠ zeroF → ∃ y : PadicBlockField T, mulF x y = oneF := by
    intro x hx
    obtain ⟨c, hc, _⟩ := hcoord_ex x
    have hc_ne : ∃ j : Fin f, c j ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hx; apply ext
      rw [hc]; exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    have hne_set : (Finset.univ.filter fun j : Fin f => c j ≠ 0).Nonempty := by
      rcases hc_ne with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image _ (fun j => ‖c j‖) hne_set
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hnorm_pos : 0 < ‖c j₀‖ := norm_pos_iff.mpr hj₀_ne
    let dZ : Fin f → ℤ_[p] := fun j =>
      ⟨c j / c j₀, by
        by_cases hcj : c j = 0
        · simp [hcj]
        · rw [norm_div, div_le_one hnorm_pos]
          exact hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)⟩
    have hdZ_j0 : dZ j₀ = 1 := Subtype.ext (div_self hj₀_ne)
    let t : Mat n ℤ_[p] := ∑ j : Fin f, dZ j • T.powU α j
    have ht_mem : t ∈ T.carrier := T.sum_mem _ fun j _ => T.smul_mem _ (T.powU_mem hα j)
    have ht_mod : toZModMat t ≠ 0 := by
      intro h0
      rcases (toZModMat_eq_zero_iff_exists_smul t).mp h0 with ⟨t', ht'⟩
      have ht'_mem : t' ∈ T.carrier := T.p_sat t' (by rw [← ht']; exact ht_mem)
      obtain ⟨c', hc', _⟩ := huniq t' ht'_mem
      have heq1 : t = ∑ j : Fin f, ((p : ℤ_[p]) * c' j) • T.powU α j := by
        rw [ht', hc', Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
      obtain ⟨_, _, hcu⟩ := huniq t ht_mem
      have hd_eq : dZ = fun j => (p : ℤ_[p]) * c' j := (hcu dZ rfl).trans (hcu _ heq1).symm
      have hj0_eq : (1 : ℤ_[p]) = (p : ℤ_[p]) * c' j₀ := by
        rw [← hdZ_j0]; exact congrFun hd_eq j₀
      have hmod1 := congrArg PadicInt.toZMod hj0_eq
      simp at hmod1
    obtain ⟨yZ, hyZ_mem, hty, _⟩ := hinv t ht_mem ht_mod
    let y : PadicBlockField T := smulF (c j₀)⁻¹ ⟨coeM yZ, ⟨0, yZ, hyZ_mem, by simp [coeM]⟩⟩
    refine ⟨y, ext ?_⟩
    have hx_eq : x.mat = c j₀ • coeM t := by
      rw [hc, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext a b
      simp only [Matrix.smul_apply, smul_eq_mul, coeM, eB, RingHom.mapMatrix_apply, Matrix.map_apply]
      change c j * (T.powU α j a b : ℚ_[p]) = c j₀ * ((c j / c j₀) * (T.powU α j a b : ℚ_[p]))
      rw [← mul_assoc, mul_div_cancel₀ _ hj₀_ne]
    change x.mat * ((c j₀)⁻¹ • coeM yZ) = coeM T.u
    rw [hx_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hj₀_ne, one_smul,
      ← map_mul, hty]
  -- Assemble Field and Algebra ℚ_[p] instances on PadicBlockField T
  let invF (x : PadicBlockField T) : PadicBlockField T :=
    if hx : x = zeroF then zeroF else Classical.choose (hex_inv x hx)
  letI : Zero (PadicBlockField T) := ⟨zeroF⟩
  letI : Add (PadicBlockField T) := ⟨addF⟩
  letI : Neg (PadicBlockField T) := ⟨negF⟩
  letI instCR : CommRing (PadicBlockField T) :=
    { add := addF
      zero := zeroF
      neg := negF
      mul := mulF
      one := oneF
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      add_assoc := fun a b c => ext (add_assoc _ _ _)
      zero_add := fun a => ext (zero_add _)
      add_zero := fun a => ext (add_zero _)
      neg_add_cancel := fun a => ext (neg_add_cancel _)
      add_comm := fun a b => ext (add_comm _ _)
      mul_assoc := fun a b c => ext (mul_assoc _ _ _)
      one_mul := fun a => ext (hone_mul a)
      mul_one := fun a => ext (hmul_one a)
      left_distrib := fun a b c => ext (mul_add _ _ _)
      right_distrib := fun a b c => ext (add_mul _ _ _)
      zero_mul := fun a => ext (zero_mul _)
      mul_zero := fun a => ext (mul_zero _)
      mul_comm := fun a b => ext (hmul_comm a b) }
  letI instF : Field (PadicBlockField T) :=
    { instCR with
      inv := invF
      exists_pair_ne := ⟨zeroF, oneF, fun h => hu_ne (coe_injective_mat (by
        have := congrArg PadicBlockField.mat h
        simpa [zeroF, oneF, coeM] using this.symm))⟩
      mul_inv_cancel := fun x hx => by
        have hx' : x ≠ zeroF := hx
        change mulF x (invF x) = oneF
        simp only [invF, dif_neg hx']
        exact Classical.choose_spec (hex_inv x hx')
      inv_zero := by change invF zeroF = zeroF; simp [invF]
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  letI instA : @Algebra ℚ_[p] (PadicBlockField T) _ instF.toSemiring :=
    { algebraMap :=
        { toFun := fun q => smulF q oneF
          map_one' := ext (one_smul _ _)
          map_mul' := fun a b => ext (by
            change (a * b) • coeM T.u = (a • coeM T.u) * (b • coeM T.u)
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, T.u_mul _ T.u_mem])
          map_zero' := ext (zero_smul _ _)
          map_add' := fun a b => ext (add_smul _ _ _) }
      smul := smulF
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun q x => ext (by
        change q • x.mat = (q • coeM T.u) * x.mat
        rw [Matrix.smul_mul, hone_mul x]) }
  -- Construct a ℚ_[p]-basis of PadicBlockField T of size f
  let bF : Module.Basis (Fin f) ℚ_[p] (PadicBlockField T) :=
    Module.Basis.mk
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hmat : (0 : Mat n ℚ_[p]) = ∑ j : Fin f, c j • (eB j).mat := by
          have h0 := congrArg PadicBlockField.mat hc
          have hsum_mat : ∀ (s : Finset (Fin f)) (g : Fin f → PadicBlockField T),
              (∑ j ∈ s, g j).mat = ∑ j ∈ s, (g j).mat := fun s g => by
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((g a).mat + ·) ih
          rw [hsum_mat] at h0
          exact h0.symm
        obtain ⟨_, _, hcu⟩ := hcoord_ex zeroF
        have h1 := hcu c hmat
        have h2 := hcu 0 (by simp [zeroF])
        intro j; exact congrFun (h1.trans h2.symm) j)
      (by
        intro x _
        obtain ⟨c, hc, _⟩ := hcoord_ex x
        have hx_eq : x = ∑ j : Fin f, c j • eB j := by
          apply ext
          have hsum_mat : ∀ (s : Finset (Fin f)) (g : Fin f → PadicBlockField T),
              (∑ j ∈ s, g j).mat = ∑ j ∈ s, (g j).mat := fun s g => by
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((g a).mat + ·) ih
          rw [hsum_mat]; exact hc
        rw [hx_eq]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hsum_mat_gen : ∀ {ι : Type} (s : Finset ι) (g : ι → PadicBlockField T),
      (∑ j ∈ s, g j).mat = ∑ j ∈ s, (g j).mat := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).mat + ·) ih
  have hpow_mat : ∀ (t : Mat n ℤ_[p]) (ht : t ∈ T.carrier) (k : ℕ),
      ((⟨coeM t, ⟨0, t, ht, by simp [coeM]⟩⟩ : PadicBlockField T) ^ k).mat = coeM (T.powU t k) := by
    intro t ht k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      change ((⟨coeM t, ⟨0, t, ht, by simp [coeM]⟩⟩ : PadicBlockField T) ^ k).mat * coeM t = _
      rw [ih, ← map_mul]
      rfl
  have hint_T : ∀ x : PadicBlockField T, IsIntegral ℤ x → ∃ t ∈ T.carrier, x.mat = coeM t := by
    intro x hx_int
    obtain ⟨c, hc, _⟩ := hcoord_ex x
    by_cases hle : ∀ j : Fin f, ‖c j‖ ≤ 1
    · let cZ : Fin f → ℤ_[p] := fun j => ⟨c j, hle j⟩
      refine ⟨∑ j : Fin f, cZ j • T.powU α j,
        T.sum_mem _ fun j _ => T.smul_mem _ (T.powU_mem hα j), ?_⟩
      rw [hc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext a b
      change c j * (T.powU α j a b : ℚ_[p]) = ((cZ j * T.powU α j a b : ℤ_[p]) : ℚ_[p])
      rfl
    · exfalso
      push_neg at hle
      rcases hle with ⟨j₁, hj₁⟩
      have hne_set : (Finset.univ.filter fun j : Fin f => c j ≠ 0).Nonempty :=
        ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
          rw [h0, norm_zero] at hj₁; linarith⟩⟩
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image _ (fun j => ‖c j‖) hne_set
      have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      have hnorm_pos : 0 < ‖c j₀‖ := norm_pos_iff.mpr hj₀_ne
      have hj₁_mem : j₁ ∈ Finset.univ.filter fun j : Fin f => c j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by rw [h0, norm_zero] at hj₁; linarith⟩
      have hj₀_gt1 : 1 < ‖c j₀‖ := lt_of_lt_of_le hj₁ (hj₀_max j₁ hj₁_mem)
      let dZ : Fin f → ℤ_[p] := fun j =>
        ⟨c j / c j₀, by
          by_cases hcj : c j = 0
          · simp [hcj]
          · rw [norm_div, div_le_one hnorm_pos]
            exact hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)⟩
      have hdZ_j0 : dZ j₀ = 1 := Subtype.ext (div_self hj₀_ne)
      let t : Mat n ℤ_[p] := ∑ j : Fin f, dZ j • T.powU α j
      have ht_mem : t ∈ T.carrier := T.sum_mem _ fun j _ => T.smul_mem _ (T.powU_mem hα j)
      have ht_mod : toZModMat t ≠ 0 := by
        intro h0
        rcases (toZModMat_eq_zero_iff_exists_smul t).mp h0 with ⟨t', ht'⟩
        have ht'_mem : t' ∈ T.carrier := T.p_sat t' (by rw [← ht']; exact ht_mem)
        obtain ⟨c', hc', _⟩ := huniq t' ht'_mem
        have heq1 : t = ∑ j : Fin f, ((p : ℤ_[p]) * c' j) • T.powU α j := by
          rw [ht', hc', Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
        obtain ⟨_, _, hcu⟩ := huniq t ht_mem
        have hd_eq : dZ = fun j => (p : ℤ_[p]) * c' j := (hcu dZ rfl).trans (hcu _ heq1).symm
        have hj0_eq : (1 : ℤ_[p]) = (p : ℤ_[p]) * c' j₀ := by
          rw [← hdZ_j0]; exact congrFun hd_eq j₀
        have hmod1 := congrArg PadicInt.toZMod hj0_eq
        simp at hmod1
      let u : PadicBlockField T := ⟨coeM t, ⟨0, t, ht_mem, by simp [coeM]⟩⟩
      have hx_eq : x = c j₀ • u := by
        apply ext
        change x.mat = c j₀ • coeM t
        rw [hc, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ext a b
        simp only [Matrix.smul_apply, smul_eq_mul, coeM, eB, RingHom.mapMatrix_apply, Matrix.map_apply]
        change c j * (T.powU α j a b : ℚ_[p]) = c j₀ * ((c j / c j₀) * (T.powU α j a b : ℚ_[p]))
        rw [← mul_assoc, mul_div_cancel₀ _ hj₀_ne]
      let r : ℚ_[p] := (c j₀)⁻¹
      have hr_lt : ‖r‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hj₀_gt1
      let rZ : ℤ_[p] := ⟨r, hr_lt.le⟩
      have hrZ_mod : PadicInt.toZMod rZ = 0 :=
        (toZMod_eq_zero_iff_dvd rZ).mpr ((PadicInt.norm_lt_one_iff_dvd rZ).mp hr_lt)
      rcases hx_int with ⟨P, hP_monic, hP_eval⟩
      let d := P.natDegree
      have haeval : Polynomial.aeval x P =
          ∑ k ∈ Finset.range (d + 1), ((P.coeff k : ℤ) : ℚ_[p]) • x ^ k := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.smul_def]
        congr 1
        change algebraMap ℤ (PadicBlockField T) (P.coeff k) =
          algebraMap ℚ_[p] (PadicBlockField T) (P.coeff k : ℚ_[p])
        rw [eq_intCast, map_intCast]
      have hscaled : (∑ k ∈ Finset.range d,
          (((P.coeff k : ℤ_[p]) * rZ ^ (d - k) : ℤ_[p]) : ℚ_[p]) • u ^ k) + u ^ d = 0 := by
        have h0 : r ^ d • (∑ k ∈ Finset.range (d + 1), ((P.coeff k : ℤ) : ℚ_[p]) • x ^ k) = 0 := by
          rw [← haeval, Polynomial.aeval_def, hP_eval, smul_zero]
        rw [Finset.smul_sum, Finset.sum_range_succ] at h0
        have hterm : ∀ k ∈ Finset.range d,
            r ^ d • (((P.coeff k : ℤ) : ℚ_[p]) • x ^ k) =
              (((P.coeff k : ℤ_[p]) * rZ ^ (d - k) : ℤ_[p]) : ℚ_[p]) • u ^ k := by
          intro k hk
          have hkd : k ≤ d := le_of_lt (Finset.mem_range.mp hk)
          rw [hx_eq, smul_pow, smul_smul, smul_smul]
          congr 1
          have hpow_r : r ^ d * (c j₀) ^ k = r ^ (d - k) := by
            conv_lhs => rw [show d = (d - k) + k from (Nat.sub_add_cancel hkd).symm]
            rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hj₀_ne, one_pow, mul_one]
          push_cast [rZ]
          calc r ^ d * (P.coeff k : ℚ_[p]) * (c j₀) ^ k
              = (P.coeff k : ℚ_[p]) * (r ^ d * (c j₀) ^ k) := by ring
            _ = (P.coeff k : ℚ_[p]) * r ^ (d - k) := by rw [hpow_r]
        have hlast : r ^ d • (((P.coeff d : ℤ) : ℚ_[p]) • x ^ d) = u ^ d := by
          rw [hP_monic.coeff_natDegree, Int.cast_one, one_smul, hx_eq, smul_pow, smul_smul,
            ← mul_pow, inv_mul_cancel₀ hj₀_ne, one_pow, one_smul]
        rw [Finset.sum_congr rfl hterm, hlast] at h0
        exact h0
      have hmat0 : coeM ((∑ k ∈ Finset.range d,
          ((P.coeff k : ℤ_[p]) * rZ ^ (d - k)) • T.powU t k) + T.powU t d) = 0 := by
        have hm := congrArg PadicBlockField.mat hscaled
        change ((∑ k ∈ Finset.range d,
          (((P.coeff k : ℤ_[p]) * rZ ^ (d - k) : ℤ_[p]) : ℚ_[p]) • u ^ k).mat) + (u ^ d).mat = 0 at hm
        rw [hsum_mat_gen, hpow_mat t ht_mem d] at hm
        rw [map_add, map_sum, ← hm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        change coeM (((P.coeff k : ℤ_[p]) * rZ ^ (d - k)) • T.powU t k) =
          (((P.coeff k : ℤ_[p]) * rZ ^ (d - k) : ℤ_[p]) : ℚ_[p]) • (u ^ k).mat
        rw [hpow_mat t ht_mem k]
        ext a b
        change ((((P.coeff k : ℤ_[p]) * rZ ^ (d - k)) * T.powU t k a b : ℤ_[p]) : ℚ_[p]) =
          ((((P.coeff k : ℤ_[p]) * rZ ^ (d - k) : ℤ_[p]) : ℚ_[p]) * (T.powU t k a b : ℚ_[p]))
        rw [PadicInt.coe_mul]
      have hZp0 : (∑ k ∈ Finset.range d,
          ((P.coeff k : ℤ_[p]) * rZ ^ (d - k)) • T.powU t k) + T.powU t d = 0 :=
        coe_injective_mat (hmat0.trans (map_zero coeM).symm)
      have hpow_mod0 : toZModMat (T.powU t d) = 0 := by
        have h1 := congrArg toZModMat hZp0
        rw [toZModMat_add, toZModMat_zero] at h1
        have hsum0 : toZModMat (∑ k ∈ Finset.range d,
            ((P.coeff k : ℤ_[p]) * rZ ^ (d - k)) • T.powU t k) = 0 := by
          change PadicInt.toZMod.mapMatrix _ = 0
          rw [map_sum]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hpos : 0 < d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
          ext a b
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
            map_mul, map_pow, hrZ_mod, zero_pow hpos.ne', mul_zero, zero_mul, Matrix.zero_apply]
        rw [hsum0, zero_add] at h1
        exact h1
      obtain ⟨yZ, hyZ_mem, hty, _⟩ := hinv t ht_mem ht_mod
      have hpow_inv : ∀ k : ℕ, T.powU t k * T.powU yZ k = T.u := by
        intro k
        induction k with
        | zero => exact T.u_mul _ T.u_mem
        | succ k ih =>
          change (T.powU t k * t) * (T.powU yZ k * yZ) = T.u
          have hcomm_ty : t * T.powU yZ k = T.powU yZ k * t :=
            hcomm t ht_mem (T.powU yZ k) (T.powU_mem hyZ_mem k)
          calc (T.powU t k * t) * (T.powU yZ k * yZ)
              = T.powU t k * (t * T.powU yZ k) * yZ := by simp only [mul_assoc]
            _ = T.powU t k * (T.powU yZ k * t) * yZ := by rw [hcomm_ty]
            _ = (T.powU t k * T.powU yZ k) * (t * yZ) := by simp only [mul_assoc]
            _ = T.u * T.u := by rw [ih, hty]
            _ = T.u := T.u_mul _ T.u_mem
      have hu_mod0 : toZModMat T.u = 0 := by
        rw [← hpow_inv d, toZModMat_mul, hpow_mod0, zero_mul]
      exact hu_ne (T.eq_zero_of_idemp_of_mod_zero T.u_mem (T.u_mul _ T.u_mem) hu_mod0)
  have hbasis_T : (∀ j : Fin f, ∃ t ∈ T.carrier, (bF j).mat = coeM t) ∧
      (∀ x : PadicBlockField T,
        (∃ t ∈ T.carrier, x.mat = coeM t) ↔ ∀ j : Fin f, ‖bF.repr x j‖ ≤ 1) := by
    refine ⟨fun j => ⟨T.powU α j, T.powU_mem hα j, by simp [bF, eB]⟩, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨t, ht, hxt⟩
      obtain ⟨cZ, hcZ, _⟩ := huniq t ht
      have hx_eq : x = ∑ j : Fin f, (cZ j : ℚ_[p]) • bF j := by
        apply ext
        rw [hsum_mat_gen, hxt, hcZ, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ext a b
        have hbFj : (bF j).mat = (eB j).mat := by simp [bF]
        change ((cZ j * T.powU α j a b : ℤ_[p]) : ℚ_[p]) = (cZ j : ℚ_[p]) * (bF j).mat a b
        rw [hbFj, PadicInt.coe_mul]; rfl
      intro j
      have hrepr : bF.repr x j = (cZ j : ℚ_[p]) := by
        rw [hx_eq, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
        · simp [bF.repr_self]
        · intro k _ hkj; simp [bF.repr_self, hkj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hrepr]
      exact cZ j |>.2
    · intro hle
      let cZ : Fin f → ℤ_[p] := fun j => ⟨bF.repr x j, hle j⟩
      refine ⟨∑ j : Fin f, cZ j • T.powU α j,
        T.sum_mem _ fun j _ => T.smul_mem _ (T.powU_mem hα j), ?_⟩
      have hx_eq : x = ∑ j : Fin f, bF.repr x j • bF j := (bF.sum_repr x).symm
      conv_lhs => rw [hx_eq]
      rw [hsum_mat_gen, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext a b
      have hbFj : (bF j).mat = (eB j).mat := by simp [bF]
      change bF.repr x j * (bF j).mat a b = ((cZ j * T.powU α j a b : ℤ_[p]) : ℚ_[p])
      rw [hbFj, PadicInt.coe_mul]; rfl
  refine ⟨instF, instA, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, ?_, hint_T,
    ⟨bF, hbasis_T⟩⟩
  simpa using Module.finrank_eq_card_basis bF

end PadicBlockField

/-! Module 7 & Main Decomposition: p-adic block lift and mod-p structure -/

lemma padicInt_isUnit_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] (c : ℤ_[p])
    (hc : PadicInt.toZMod c ≠ 0) :
    ∃ d : ℤ_[p], d * c = 1 ∧ c * d = 1 := by
  have hc0 : (c : ℚ_[p]) ≠ 0 := fun h => hc (by
    have h0 : c = 0 := Subtype.ext h
    rw [h0, map_zero])
  have hnorm_ge : (1 : ℝ) ≤ ‖(c : ℚ_[p])‖ := by
    by_contra hlt
    push Not at hlt
    have hdvd : (p : ℤ_[p]) ∣ c := (PadicInt.norm_lt_one_iff_dvd c).mp hlt
    exact hc ((toZMod_eq_zero_iff_dvd c).mpr hdvd)
  have hnorm_eq : ‖(c : ℚ_[p])‖ = 1 := le_antisymm c.2 hnorm_ge
  let d : ℤ_[p] := ⟨(c : ℚ_[p])⁻¹, by rw [norm_inv, hnorm_eq, inv_one]⟩
  refine ⟨d, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact inv_mul_cancel₀ hc0
  · exact mul_inv_cancel₀ hc0

/-- Lifting the block-matrix decomposition of `E_Fp` over `ZMod p` to `E_Qp` over `ℚ_[p]`. -/
lemma padic_lift_block_structure {G : Type} [Group G] [Fintype G] {n p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ Fintype.card G)
    (ρZ : G →* Mat n ℤ)
    {r : ℕ} (e : Fin r → ℕ) (he_pos : ∀ i, 0 < e i)
    (k : Fin r → Type) [∀ i, Field (k i)] [∀ i, Fintype (k i)] [∀ i, Algebra (ZMod p) (k i)]
    (eMatFp : CommMat (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) ≃ₐ[ZMod p]
      ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (k i))) :
    let E_Qp := CommMat ℚ_[p] ((castMat ℚ_[p]).toMonoidHom.comp ρZ)
    ∃ (cZ : Fin r → Mat n ℤ_[p])
      (hcZ_id : ∀ i, cZ i * cZ i = cZ i)
      (hcZ_comm : ∀ i (g : G), castMat ℤ_[p] (ρZ g) * cZ i = cZ i * castMat ℤ_[p] (ρZ g))
      (hcZ_mod : ∀ i, toZModMat (cZ i) = (eMatFp.symm (Pi.single i 1)).1)
      (T : Fin r → ClosedPadicSubrng p (Fin n))
      (instF : ∀ i, Field (PadicBlockField (T i)))
      (instA : ∀ i, @Algebra ℚ_[p] (PadicBlockField (T i)) _ (instF i).toSemiring)
      (eQp : @AlgEquiv ℚ_[p] E_Qp ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i)))
        _ _ (Pi.semiring (f := fun i => Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i))))
        _ (Pi.algebra _ _)),
      letI : ∀ i, Field (PadicBlockField (T i)) := instF
      letI : ∀ i, Algebra ℚ_[p] (PadicBlockField (T i)) := instA
      (∀ i,
        let cQp : E_Qp := ⟨PadicInt.Coe.ringHom.mapMatrix (cZ i), fun g => by
          have h := congrArg PadicInt.Coe.ringHom.mapMatrix (hcZ_comm i g)
          have hcast : PadicInt.Coe.ringHom.mapMatrix (castMat ℤ_[p] (ρZ g)) = castMat ℚ_[p] (ρZ g) := by
            ext a b; simp [castMat]
          change castMat ℚ_[p] (ρZ g) * _ = _ * castMat ℚ_[p] (ρZ g)
          simpa only [map_mul, hcast] using h⟩
        eQp cQp = Pi.single i 1) ∧
      (∀ i, Module.finrank ℚ_[p] (PadicBlockField (T i)) =
        Module.finrank (ZMod p) (k i)) ∧
      (∀ i (x y : PadicBlockField (T i)), (x * y).mat = x.mat * y.mat) ∧
      (∀ i (q : ℚ_[p]) (x : PadicBlockField (T i)), (q • x).mat = q • x.mat) ∧
      (∀ i (x : PadicBlockField (T i)), IsIntegral ℤ x →
        ∃ t ∈ (T i).carrier, x.mat = PadicInt.Coe.ringHom.mapMatrix t) ∧
      (∀ i, ∃ b : Module.Basis (Fin (Module.finrank (ZMod p) (k i))) ℚ_[p] (PadicBlockField (T i)),
        (∀ j, ∃ t ∈ (T i).carrier, (b j).mat = PadicInt.Coe.ringHom.mapMatrix t) ∧
        (∀ x : PadicBlockField (T i),
          (∃ t ∈ (T i).carrier, x.mat = PadicInt.Coe.ringHom.mapMatrix t) ↔
            ∀ j, ‖b.repr x j‖ ≤ 1)) ∧
      (∀ (xs : (i : Fin r) → PadicBlockField (T i)),
        (∀ i, ∃ t ∈ (T i).carrier, (xs i).mat = PadicInt.Coe.ringHom.mapMatrix t) →
        ∃ (M_Zp : Mat n ℤ_[p]) (α : ∀ i, k i),
          (eQp.symm (fun i => Matrix.scalar (Fin (e i)) (xs i))).1 =
            PadicInt.Coe.ringHom.mapMatrix M_Zp ∧
          (∀ g : G, castMat ℤ_[p] (ρZ g) * M_Zp = M_Zp * castMat ℤ_[p] (ρZ g)) ∧
          (∀ (hM : ∀ g : G, castMat (ZMod p) (ρZ g) * toZModMat M_Zp =
              toZModMat M_Zp * castMat (ZMod p) (ρZ g)),
            eMatFp ⟨toZModMat M_Zp, hM⟩ = fun i => Matrix.scalar (Fin (e i)) (α i)) ∧
          (∀ i, α i = 0 ↔ ∃ t ∈ (T i).carrier,
            (xs i).mat = (p : ℚ_[p]) • PadicInt.Coe.ringHom.mapMatrix t)) := by
  classical
  intro E_Qp
  let E_Fp := CommMat (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ)
  let coeM : Mat n ℤ_[p] →+* Mat n ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
  have hcast_Zp_Fp : ∀ g : G, toZModMat (castMat ℤ_[p] (ρZ g)) = castMat (ZMod p) (ρZ g) := fun g => by
    ext a b; simp [toZModMat, castMat]
  have hcast_Zp_Qp : ∀ g : G, coeM (castMat ℤ_[p] (ρZ g)) = castMat ℚ_[p] (ρZ g) := fun g => by
    ext a b; simp [coeM, castMat]
  have hp_ne_Zp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_ne_Qp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- Closed p-adic subring E_Zp of matrices commuting with ρZ
  let E_Zp : ClosedPadicSubrng p (Fin n) :=
    { carrier := {A : Mat n ℤ_[p] | ∀ g : G, castMat ℤ_[p] (ρZ g) * A = A * castMat ℤ_[p] (ρZ g)}
      u := 1
      zero_mem := fun g => by simp
      add_mem := fun hA hB g => by rw [mul_add, add_mul, hA g, hB g]
      neg_mem := fun hA g => by rw [mul_neg, neg_mul, hA g]
      mul_mem := fun {A B} hA hB g => by
        calc castMat ℤ_[p] (ρZ g) * (A * B) = (castMat ℤ_[p] (ρZ g) * A) * B := (mul_assoc _ _ _).symm
          _ = (A * castMat ℤ_[p] (ρZ g)) * B := by rw [hA g]
          _ = A * (castMat ℤ_[p] (ρZ g) * B) := mul_assoc _ _ _
          _ = A * (B * castMat ℤ_[p] (ρZ g)) := by rw [hB g]
          _ = (A * B) * castMat ℤ_[p] (ρZ g) := (mul_assoc _ _ _).symm
      u_mem := fun g => by simp
      u_mul := fun _ _ => one_mul _
      mul_u := fun _ _ => mul_one _
      smul_mem := fun c _ hA g => by rw [Matrix.mul_smul, Matrix.smul_mul, hA g]
      p_sat := fun A hA g => by
        ext a b
        have h := congrFun (congrFun (hA g) a) b
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h
        exact mul_left_cancel₀ hp_ne_Zp h
      isClosed := fun seq A hseq hlim g => by
        have hconst : ∀ a b, Filter.Tendsto (fun _ : ℕ => castMat ℤ_[p] (ρZ g) a b)
            Filter.atTop (nhds (castMat ℤ_[p] (ρZ g) a b)) := fun _ _ => tendsto_const_nhds
        have h1 := mat_tendsto_mul hconst hlim
        have h2 := mat_tendsto_mul hlim hconst
        ext a b
        have heq : (fun m => (castMat ℤ_[p] (ρZ g) * seq m) a b) =
            (fun m => (seq m * castMat ℤ_[p] (ρZ g)) a b) := by
          funext m; exact congrFun (congrFun (hseq m g) a) b
        have h1ab := h1 a b
        rw [heq] at h1ab
        exact tendsto_nhds_unique h1ab (h2 a b) }
  -- Map E_Zp -> E_Fp
  have hmod_mem : ∀ {A : Mat n ℤ_[p]}, A ∈ E_Zp.carrier → toZModMat A ∈ E_Fp := fun {A} hA g => by
    have h := congrArg toZModMat (hA g)
    change castMat (ZMod p) (ρZ g) * toZModMat A = toZModMat A * castMat (ZMod p) (ρZ g)
    simpa only [toZModMat_mul, hcast_Zp_Fp] using h
  -- Surjectivity of E_Zp -> E_Fp via Maschke averaging
  have hcard_mod_ne : PadicInt.toZMod (Fintype.card G : ℤ_[p]) ≠ 0 := by
    rw [map_natCast]
    intro h
    exact hp ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
  obtain ⟨cInv, hcInv_l, hcInv_r⟩ := padicInt_isUnit_of_toZMod_ne_zero _ hcard_mod_ne
  have hsurj_mod : ∀ A : E_Fp, ∃ L : Mat n ℤ_[p], L ∈ E_Zp.carrier ∧ toZModMat L = A.1 := by
    intro A
    have hex_entry : ∀ a b : Fin n, ∃ x : ℤ_[p], PadicInt.toZMod x = A.1 a b :=
      fun a b => ⟨((A.1 a b).val : ℤ_[p]), by simp⟩
    choose L0 hL0 using hex_entry
    let Lmat : Mat n ℤ_[p] := Matrix.of L0
    have hLmat_mod : toZModMat Lmat = A.1 := by
      ext a b; exact hL0 a b
    let Lavg : Mat n ℤ_[p] := cInv • ∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)
    refine ⟨Lavg, ?_, ?_⟩
    · intro h
      have hsum_eq : castMat ℤ_[p] (ρZ h) * (∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) =
          (∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) * castMat ℤ_[p] (ρZ h) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
        have h1 : castMat ℤ_[p] (ρZ h) * castMat ℤ_[p] (ρZ g) = castMat ℤ_[p] (ρZ (h * g)) := by
          rw [← map_mul, ← map_mul]
        have h2 : castMat ℤ_[p] (ρZ (h * g)⁻¹) * castMat ℤ_[p] (ρZ h) = castMat ℤ_[p] (ρZ g⁻¹) := by
          rw [← map_mul, ← map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        calc castMat ℤ_[p] (ρZ h) * (castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹))
            = (castMat ℤ_[p] (ρZ h) * castMat ℤ_[p] (ρZ g)) * Lmat * castMat ℤ_[p] (ρZ g⁻¹) := by
              simp only [mul_assoc]
          _ = castMat ℤ_[p] (ρZ (h * g)) * Lmat * (castMat ℤ_[p] (ρZ (h * g)⁻¹) * castMat ℤ_[p] (ρZ h)) := by
              rw [h1, h2]
          _ = castMat ℤ_[p] (ρZ (h * g)) * Lmat * castMat ℤ_[p] (ρZ (h * g)⁻¹) * castMat ℤ_[p] (ρZ h) := by
              simp only [mul_assoc]
      simp only [Lavg, Matrix.mul_smul, Matrix.smul_mul, hsum_eq]
    · have hcInv_mod : PadicInt.toZMod cInv * (Fintype.card G : ZMod p) = 1 := by
        have h := congrArg PadicInt.toZMod hcInv_l
        simpa using h
      have hterm : ∀ g : G, toZModMat (castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) = A.1 := fun g => by
        rw [toZModMat_mul, toZModMat_mul, hcast_Zp_Fp, hcast_Zp_Fp, hLmat_mod]
        have hcomm_g : castMat (ZMod p) (ρZ g) * A.1 = A.1 * castMat (ZMod p) (ρZ g) := A.2 g
        rw [hcomm_g, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one]
      have hsum_mod : toZModMat (∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) =
          (Fintype.card G : ZMod p) • A.1 := by
        have h1 : toZModMat (∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) =
            ∑ g : G, toZModMat (castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) := by
          dsimp only [toZModMat]; exact map_sum PadicInt.toZMod.mapMatrix _ _
        rw [h1]
        simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p)]
      have hsm : toZModMat Lavg = PadicInt.toZMod cInv •
          toZModMat (∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) := by
        ext a b
        change PadicInt.toZMod (cInv * (∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) a b) =
          PadicInt.toZMod cInv * PadicInt.toZMod ((∑ g : G, castMat ℤ_[p] (ρZ g) * Lmat * castMat ℤ_[p] (ρZ g⁻¹)) a b)
        exact map_mul PadicInt.toZMod _ _
      rw [hsm, hsum_mod, smul_smul, hcInv_mod, one_smul]
  -- Helper: clear denominators in E_Qp to land in E_Zp
  have hclear_EQp : ∀ X : E_Qp, ∃ (m : ℕ) (XZ : Mat n ℤ_[p]),
      XZ ∈ E_Zp.carrier ∧ (p : ℚ_[p]) ^ m • X.1 = coeM XZ := by
    intro X
    have hentry : ∀ ab : Fin n × Fin n, ∃ m : ℕ, ‖(p : ℚ_[p]) ^ m * X.1 ab.1 ab.2‖ ≤ 1 := fun ab => by
      by_cases h0 : X.1 ab.1 ab.2 = 0
      · exact ⟨0, by simp [h0]⟩
      · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (mat_p_inv_nonneg (p := p)) (mat_p_inv_lt_one (p := p))
        obtain ⟨k0, hk0⟩ := (Metric.tendsto_atTop.mp ht) ‖X.1 ab.1 ab.2‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr h0))
        refine ⟨k0, ?_⟩
        have hlt := hk0 k0 le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg mat_p_inv_nonneg _)] at hlt
        rw [norm_mul, norm_pow, Padic.norm_p]
        exact (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)).trans
          (by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)])
    choose ms hms using hentry
    let N := Finset.univ.sup ms
    have hN : ∀ a b : Fin n, ‖(p : ℚ_[p]) ^ N * X.1 a b‖ ≤ 1 := fun a b => by
      have hle : ms (a, b) ≤ N := Finset.le_sup (Finset.mem_univ (a, b))
      rw [show (p : ℚ_[p]) ^ N = (p : ℚ_[p]) ^ (N - ms (a, b)) * (p : ℚ_[p]) ^ (ms (a, b)) by
        rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc, norm_mul, norm_pow, Padic.norm_p]
      calc ((p : ℝ)⁻¹) ^ (N - ms (a, b)) * ‖(p : ℚ_[p]) ^ ms (a, b) * X.1 a b‖
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ mat_p_inv_nonneg mat_p_inv_lt_one.le) (hms (a, b))
            (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    let XZ : Mat n ℤ_[p] := Matrix.of fun a b => ⟨(p : ℚ_[p]) ^ N * X.1 a b, hN a b⟩
    have hcoe : (p : ℚ_[p]) ^ N • X.1 = coeM XZ := by
      ext a b; rfl
    refine ⟨N, XZ, ?_, hcoe⟩
    intro g
    apply PadicBlockField.coe_injective_mat
    have hXg : castMat ℚ_[p] (ρZ g) * X.1 = X.1 * castMat ℚ_[p] (ρZ g) := X.2 g
    rw [map_mul, map_mul, hcast_Zp_Qp g, ← hcoe, Matrix.mul_smul, Matrix.smul_mul, hXg]
  -- Step 1: Lift central orthogonal idempotents cZ : Fin r -> Mat n ℤ_[p]
  have hex_c0 : ∀ i : Fin r, ∃ x : Mat n ℤ_[p], x ∈ E_Zp.carrier ∧
      toZModMat x = (eMatFp.symm (Pi.single i 1)).1 :=
    fun i => hsurj_mod (eMatFp.symm (Pi.single i 1))
  choose c0 hc0_mem hc0_mod using hex_c0
  obtain ⟨cZ, hcZ_mem, hcZ_id, hcZ_orth, hcZ_sum, hcZ_mod0⟩ :=
    ClosedPadicSubrng.lift_orthog_idemps r E_Zp c0 hc0_mem
      (fun i => by
        rw [toZModMat_mul, hc0_mod i]
        change (eMatFp.symm (Pi.single i 1) * eMatFp.symm (Pi.single i 1)).1 =
          (eMatFp.symm (Pi.single i 1)).1
        rw [← map_mul]
        apply congrArg (fun x => (eMatFp.symm x).1)
        funext j; by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji])
      (fun i j hij => by
        rw [toZModMat_mul, hc0_mod i, hc0_mod j]
        change (eMatFp.symm (Pi.single i 1) * eMatFp.symm (Pi.single j 1)).1 = 0
        rw [← map_mul]
        have h0 : (Pi.single i (1 : Matrix (Fin (e i)) (Fin (e i)) (k i)) :
            (u : Fin r) → Matrix (Fin (e u)) (Fin (e u)) (k u)) * Pi.single j 1 = 0 := by
          funext u; by_cases hui : u = i
          · subst hui; simp [Pi.single_eq_of_ne hij]
          · simp [Pi.single_eq_of_ne hui]
        rw [h0, map_zero]; rfl)
      (by
        have hms : toZModMat (∑ i : Fin r, c0 i) = ∑ i : Fin r, toZModMat (c0 i) := by
          dsimp only [toZModMat]; exact map_sum PadicInt.toZMod.mapMatrix _ _
        rw [hms]
        have h1 : ∑ i : Fin r, toZModMat (c0 i) = (∑ i : Fin r, eMatFp.symm (Pi.single i 1)).1 := by
          rw [AddSubmonoidClass.coe_finset_sum]
          exact Finset.sum_congr rfl fun i _ => hc0_mod i
        rw [h1, ← map_sum]
        have hsum1 : (∑ i : Fin r, (Pi.single i (1 : Matrix (Fin (e i)) (Fin (e i)) (k i)) :
            (j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (k j))) = 1 := by
          funext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum1, map_one]; exact toZModMat_one.symm)
  have hcZ_mod : ∀ i : Fin r, toZModMat (cZ i) = (eMatFp.symm (Pi.single i 1)).1 :=
    fun i => (hcZ_mod0 i).trans (hc0_mod i)
  have hcZ_central : ∀ i : Fin r, ∀ x ∈ E_Zp.carrier, x * cZ i = cZ i * x := fun i x hx => by
    have h := E_Zp.central_of_mod_central (hcZ_mem i) (hcZ_id i) (fun a ha => by
      rw [toZModMat_sub, toZModMat_mul, toZModMat_mul, hcZ_mod i, sub_eq_zero]
      let aF : E_Fp := ⟨toZModMat a, hmod_mem ha⟩
      change (eMatFp.symm (Pi.single i 1) * aF).1 = (aF * eMatFp.symm (Pi.single i 1)).1
      congr 1
      apply eMatFp.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]) x hx
    exact h.symm
  -- Step 2: For each block i, lift diagonal matrix units u i a and off-diagonal units y i a, z i a
  let R (i : Fin r) : ClosedPadicSubrng p (Fin n) := E_Zp.corner (hcZ_mem i) (hcZ_id i)
  let a₀ (i : Fin r) : Fin (e i) := ⟨0, he_pos i⟩
  have hex_block : ∀ i : Fin r,
      ∃ (u : Fin (e i) → Mat n ℤ_[p]) (y z : Fin (e i) → Mat n ℤ_[p]),
        (∀ a, u a ∈ (R i).carrier) ∧
        (∀ a, u a * u a = u a) ∧
        (∀ a b, a ≠ b → u a * u b = 0) ∧
        (∑ a, u a = cZ i) ∧
        (∀ a, toZModMat (u a) = (eMatFp.symm (Pi.single i (Matrix.single a a 1))).1) ∧
        (∀ a, y a ∈ (R i).carrier ∧ z a ∈ (R i).carrier) ∧
        (∀ a, u a * y a = y a ∧ y a * u (a₀ i) = y a) ∧
        (∀ a, u (a₀ i) * z a = z a ∧ z a * u a = z a) ∧
        (∀ a, z a * y a = u (a₀ i) ∧ y a * z a = u a) ∧
        (∀ a, toZModMat (y a) = (eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1))).1 ∧
          toZModMat (z a) = (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1))).1) := by
    intro i
    have hex_u0 : ∀ a : Fin (e i), ∃ x : Mat n ℤ_[p], x ∈ (R i).carrier ∧
        toZModMat x = (eMatFp.symm (Pi.single i (Matrix.single a a 1))).1 := fun a => by
      obtain ⟨x0, hx0_mem, hx0_mod⟩ := hsurj_mod (eMatFp.symm (Pi.single i (Matrix.single a a 1)))
      refine ⟨cZ i * x0 * cZ i, ⟨E_Zp.mul_mem (E_Zp.mul_mem (hcZ_mem i) hx0_mem) (hcZ_mem i),
        by rw [← mul_assoc, ← mul_assoc, hcZ_id i], by rw [mul_assoc, hcZ_id i]⟩, ?_⟩
      rw [toZModMat_mul, toZModMat_mul, hcZ_mod i, hx0_mod]
      change (eMatFp.symm (Pi.single i 1) * eMatFp.symm (Pi.single i (Matrix.single a a 1)) *
        eMatFp.symm (Pi.single i 1)).1 = (eMatFp.symm (Pi.single i (Matrix.single a a 1))).1
      congr 1; apply eMatFp.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    choose u0 hu0_mem hu0_mod using hex_u0
    obtain ⟨u, hu_mem, hu_id, hu_orth, hu_sum, hu_mod0⟩ :=
      ClosedPadicSubrng.lift_orthog_idemps (e i) (R i) u0 hu0_mem
        (fun a => by
          rw [toZModMat_mul, hu0_mod a]
          change (eMatFp.symm (Pi.single i (Matrix.single a a 1)) *
            eMatFp.symm (Pi.single i (Matrix.single a a 1))).1 = _
          congr 1; apply eMatFp.injective
          rw [map_mul, AlgEquiv.apply_symm_apply]
          funext j
          by_cases hji : j = i
          · subst hji; simp [Matrix.single_mul_single_same]
          · simp [Pi.single_eq_of_ne hji])
        (fun a b hab => by
          rw [toZModMat_mul, hu0_mod a, hu0_mod b]
          change (eMatFp.symm (Pi.single i (Matrix.single a a 1)) *
            eMatFp.symm (Pi.single i (Matrix.single b b 1))).1 = 0
          rw [← map_mul]
          have h0 : (Pi.single i (Matrix.single a a (1 : k i)) :
              (j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (k j)) *
              Pi.single i (Matrix.single b b 1) = 0 := by
            funext j
            by_cases hji : j = i
            · subst hji
              ext x y
              simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Matrix.single,
                Matrix.of_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h1 h2
              · exact (hab (h1.2.trans h2.1.symm)).elim
              · simp
              · simp
              · simp
            · simp [Pi.single_eq_of_ne hji]
          rw [h0, map_zero]; rfl)
        (by
          have hms : toZModMat (∑ a : Fin (e i), u0 a) = ∑ a : Fin (e i), toZModMat (u0 a) := by
            dsimp only [toZModMat]; exact map_sum PadicInt.toZMod.mapMatrix _ _
          rw [hms]
          have h1 : ∑ a : Fin (e i), toZModMat (u0 a) =
              (∑ a : Fin (e i), eMatFp.symm (Pi.single i (Matrix.single a a 1))).1 := by
            rw [AddSubmonoidClass.coe_finset_sum]
            exact Finset.sum_congr rfl fun a _ => hu0_mod a
          change ∑ a : Fin (e i), toZModMat (u0 a) = toZModMat (cZ i)
          rw [h1, ← map_sum, hcZ_mod i]
          congr 1
          apply eMatFp.injective
          rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
          funext j
          by_cases hji : j = i
          · subst hji
            ext a b
            simp only [Finset.sum_apply, Pi.single_eq_same, Matrix.sum_apply, Matrix.one_apply,
              Matrix.single]
            rw [Finset.sum_eq_single a]
            · simp [Matrix.of_apply]
            · intro c _ hca; simp [Matrix.of_apply, hca]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Pi.single_eq_of_ne hji, Finset.sum_apply]
            exact Finset.sum_eq_zero fun a _ => Pi.single_eq_of_ne hji _)
    have hu_mod : ∀ a, toZModMat (u a) = (eMatFp.symm (Pi.single i (Matrix.single a a 1))).1 :=
      fun a => (hu_mod0 a).trans (hu0_mod a)
    let Ti := (R i).corner (hu_mem (a₀ i)) (hu_id (a₀ i))
    have hex_yz : ∀ a : Fin (e i), ∃ (ya za : Mat n ℤ_[p]),
        ya ∈ (R i).carrier ∧ za ∈ (R i).carrier ∧
        u a * ya = ya ∧ ya * u (a₀ i) = ya ∧
        u (a₀ i) * za = za ∧ za * u a = za ∧
        za * ya = u (a₀ i) ∧ ya * za = u a ∧
        toZModMat ya = (eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1))).1 ∧
        toZModMat za = (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1))).1 := by
      intro a
      obtain ⟨y0, hy0_mem, hy0_mod⟩ :=
        hsurj_mod (eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1)))
      obtain ⟨z0, hz0_mem, hz0_mod⟩ :=
        hsurj_mod (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1)))
      let ya := u a * y0 * u (a₀ i)
      let z_tmp := u (a₀ i) * z0 * u a
      have hya_R : ya ∈ (R i).carrier :=
        ⟨E_Zp.mul_mem (E_Zp.mul_mem (hu_mem a).1 hy0_mem) (hu_mem (a₀ i)).1,
         by rw [← mul_assoc, ← mul_assoc, (hu_mem a).2.1],
         by rw [mul_assoc, (hu_mem (a₀ i)).2.2]⟩
      have hztmp_R : z_tmp ∈ (R i).carrier :=
        ⟨E_Zp.mul_mem (E_Zp.mul_mem (hu_mem (a₀ i)).1 hz0_mem) (hu_mem a).1,
         by rw [← mul_assoc, ← mul_assoc, (hu_mem (a₀ i)).2.1],
         by rw [mul_assoc, (hu_mem a).2.2]⟩
      have hya_l : u a * ya = ya := by simp only [ya, ← mul_assoc, hu_id a]
      have hya_r : ya * u (a₀ i) = ya := by simp only [ya, mul_assoc, hu_id (a₀ i)]
      have hztmp_l : u (a₀ i) * z_tmp = z_tmp := by simp only [z_tmp, ← mul_assoc, hu_id (a₀ i)]
      have hztmp_r : z_tmp * u a = z_tmp := by simp only [z_tmp, mul_assoc, hu_id a]
      let w := z_tmp * ya
      have hw_Ti : w ∈ Ti.carrier :=
        ⟨(R i).mul_mem hztmp_R hya_R,
         by rw [← mul_assoc, hztmp_l], by rw [mul_assoc, hya_r]⟩
      have hya_mod : toZModMat ya = (eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1))).1 := by
        simp only [ya, toZModMat_mul, hu_mod, hy0_mod]
        change (eMatFp.symm (Pi.single i (Matrix.single a a 1)) *
          eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1)) *
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1))).1 = _
        congr 1; apply eMatFp.injective
        rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply]
        funext j
        by_cases hji : j = i
        · subst hji; simp [Matrix.single_mul_single_same]
        · simp [Pi.single_eq_of_ne hji]
      have hztmp_mod : toZModMat z_tmp = (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1))).1 := by
        simp only [z_tmp, toZModMat_mul, hu_mod, hz0_mod]
        change (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1)) *
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1)) *
          eMatFp.symm (Pi.single i (Matrix.single a a 1))).1 = _
        congr 1; apply eMatFp.injective
        rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply]
        funext j
        by_cases hji : j = i
        · subst hji; simp [Matrix.single_mul_single_same]
        · simp [Pi.single_eq_of_ne hji]
      have hw_mod : toZModMat w = toZModMat Ti.u := by
        simp only [w, Ti, ClosedPadicSubrng.corner, toZModMat_mul, hztmp_mod, hya_mod, hu_mod]
        change (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1)) *
          eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1))).1 = _
        congr 1; apply eMatFp.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hji : j = i
        · subst hji; simp [Matrix.single_mul_single_same]
        · simp [Pi.single_eq_of_ne hji]
      obtain ⟨wInv, hwInv_Ti, hwInv_r, hwInv_l⟩ :=
        Ti.exists_inv_of_mod_u hw_Ti (by rw [toZModMat_sub, hw_mod, sub_self])
      let za := wInv * z_tmp
      have hza_R : za ∈ (R i).carrier := (R i).mul_mem hwInv_Ti.1 hztmp_R
      have hza_l : u (a₀ i) * za = za := by rw [← mul_assoc, hwInv_Ti.2.1]
      have hza_r : za * u a = za := by rw [mul_assoc, hztmp_r]
      have hzy : za * ya = u (a₀ i) := by
        calc za * ya = wInv * (z_tmp * ya) := mul_assoc _ _ _
          _ = u (a₀ i) := hwInv_l
      have hwInv_mod : toZModMat wInv = toZModMat (u (a₀ i)) := by
        have h1 := congrArg toZModMat hwInv_r
        rw [toZModMat_mul, hw_mod] at h1
        have h2 : toZModMat (u (a₀ i)) * toZModMat wInv = toZModMat wInv := by
          rw [← toZModMat_mul, hwInv_Ti.2.1]
        exact h2.symm.trans h1
      have hza_mod : toZModMat za = (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1))).1 := by
        simp only [za, toZModMat_mul, hwInv_mod, hztmp_mod, hu_mod]
        change (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1)) *
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1))).1 = _
        congr 1; apply eMatFp.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hji : j = i
        · subst hji; simp [Matrix.single_mul_single_same]
        · simp [Pi.single_eq_of_ne hji]
      have hyz : ya * za = u a := by
        let q := ya * za
        have hq_R : q ∈ (R i).carrier := (R i).mul_mem hya_R hza_R
        have hq_id : q * q = q := by
          calc (ya * za) * (ya * za) = ya * (za * ya) * za := by simp only [mul_assoc]
            _ = ya * u (a₀ i) * za := by rw [hzy]
            _ = ya * za := by rw [hya_r]
        have hq_l : u a * q = q := by rw [← mul_assoc, hya_l]
        have hq_r : q * u a = q := by rw [mul_assoc, hza_r]
        have hdiff_id : (u a - q) * (u a - q) = u a - q := by
          simp only [mul_sub, sub_mul, hu_id a, hq_l, hq_r, hq_id]
          abel
        have hq_mod : toZModMat q = toZModMat (u a) := by
          simp only [q, za, toZModMat_mul, hya_mod, hwInv_mod, hztmp_mod, hu_mod]
          change (eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1)) *
            (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1)) *
            eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1)))).1 = _
          congr 1; apply eMatFp.injective
          rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
            AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
          funext j
          by_cases hji : j = i
          · subst hji; simp [Matrix.single_mul_single_same]
          · simp [Pi.single_eq_of_ne hji]
        have hdiff0 : u a - q = 0 :=
          (R i).eq_zero_of_idemp_of_mod_zero ((R i).sub_mem (hu_mem a) hq_R) hdiff_id
            (by rw [toZModMat_sub, hq_mod, sub_self])
        exact (sub_eq_zero.mp hdiff0).symm
      exact ⟨ya, za, hya_R, hza_R, hya_l, hya_r, hza_l, hza_r, hzy, hyz, hya_mod, hza_mod⟩
    choose y z hy_R hz_R hy_l hy_r hz_l hz_r hzy hyz hy_mod hz_mod using hex_yz
    exact ⟨u, y, z, hu_mem, hu_id, hu_orth, hu_sum, hu_mod, fun a => ⟨hy_R a, hz_R a⟩,
      fun a => ⟨hy_l a, hy_r a⟩, fun a => ⟨hz_l a, hz_r a⟩, fun a => ⟨hzy a, hyz a⟩,
      fun a => ⟨hy_mod a, hz_mod a⟩⟩
  choose u y z hu_R hu_id hu_orth hu_sum hu_mod hyz_R hy_lr hz_lr hyz_inv hyz_mod using hex_block
  -- Step 3: Build corner subring T i = (R i).corner (u i (a₀ i)) and its Field structure
  let T (i : Fin r) : ClosedPadicSubrng p (Fin n) :=
    (R i).corner (hu_R i (a₀ i)) (hu_id i (a₀ i))
  have hT_struct : ∀ i : Fin r,
      ∃ (instF : Field (PadicBlockField (T i)))
        (instA : @Algebra ℚ_[p] (PadicBlockField (T i)) _ instF.toSemiring)
        (π : (T i).carrier → k i),
        letI : Field (PadicBlockField (T i)) := instF
        letI : Algebra ℚ_[p] (PadicBlockField (T i)) := instA
        (∀ x y : PadicBlockField (T i), (x + y).mat = x.mat + y.mat) ∧
        (∀ x y : PadicBlockField (T i), (x * y).mat = x.mat * y.mat) ∧
        ((1 : PadicBlockField (T i)).mat = coeM (u i (a₀ i))) ∧
        (∀ (q : ℚ_[p]) (x : PadicBlockField (T i)), (q • x).mat = q • x.mat) ∧
        Module.finrank ℚ_[p] (PadicBlockField (T i)) =
          Module.finrank (ZMod p) (k i) ∧
        (∀ x : PadicBlockField (T i), IsIntegral ℤ x →
          ∃ t ∈ (T i).carrier, x.mat = coeM t) ∧
        (∃ b : Module.Basis (Fin (Module.finrank (ZMod p) (k i))) ℚ_[p] (PadicBlockField (T i)),
          (∀ j, ∃ t ∈ (T i).carrier, (b j).mat = coeM t) ∧
          (∀ x : PadicBlockField (T i),
            (∃ t ∈ (T i).carrier, x.mat = coeM t) ↔ ∀ j, ‖b.repr x j‖ ≤ 1)) ∧
        (∀ x : (T i).carrier,
          eMatFp ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ =
            Pi.single i (Matrix.single (a₀ i) (a₀ i) (π x))) ∧
        (∀ x : (T i).carrier, π x = 0 ↔ toZModMat x.1 = 0) := by
    intro i
    let π : (T i).carrier → k i := fun x =>
      (eMatFp ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ i) (a₀ i) (a₀ i)
    have hT_supp : ∀ x : (T i).carrier,
        eMatFp ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ =
          Pi.single i (Matrix.single (a₀ i) (a₀ i) (π x)) := by
      intro x
      have huxu : u i (a₀ i) * x.1 * u i (a₀ i) = x.1 := by
        rw [x.2.2.1, x.2.2.2]
      have hmod_uxu : toZModMat (u i (a₀ i)) * toZModMat x.1 * toZModMat (u i (a₀ i)) = toZModMat x.1 := by
        rw [← toZModMat_mul, ← toZModMat_mul, huxu]
      have hF : eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1)) *
          ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ *
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1)) =
          ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ := by
        apply Subtype.ext
        change (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1))).1 * toZModMat x.1 *
          (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1))).1 = toZModMat x.1
        rw [← hu_mod i (a₀ i)]
        exact hmod_uxu
      have hM := congrArg eMatFp hF
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at hM
      rw [← hM]
      funext j
      by_cases hji : j = i
      · subst hji
        ext a b
        simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
        by_cases ha : a = a₀ j
        · subst ha
          by_cases hb : b = a₀ j
          · subst hb
            rw [Finset.sum_eq_single (a₀ j)]
            · rw [Finset.sum_eq_single (a₀ j)]
              · simp [π]
              · intro c _ hc; simp [hc.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro c _ hc; simp [hc.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [Ne.symm hb, and_false, if_false, mul_zero, Finset.sum_const_zero]
        · simp only [Ne.symm ha, false_and, if_false, zero_mul, Finset.sum_const_zero]
      · simp [Pi.single_eq_of_ne hji]
    have hπ_add : ∀ x y : (T i).carrier, π ⟨x.1 + y.1, (T i).add_mem x.2 y.2⟩ = π x + π y := by
      intro x y
      have h : (⟨toZModMat (x.1 + y.1), hmod_mem ((T i).add_mem x.2 y.2).1.1⟩ : E_Fp) =
          ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ + ⟨toZModMat y.1, hmod_mem y.2.1.1⟩ :=
        Subtype.ext (toZModMat_add x.1 y.1)
      simp only [π, h, map_add, Pi.add_apply, Matrix.add_apply]
    have hπ_mul : ∀ x y : (T i).carrier, π ⟨x.1 * y.1, (T i).mul_mem x.2 y.2⟩ = π x * π y := by
      intro x y
      have h : (⟨toZModMat (x.1 * y.1), hmod_mem ((T i).mul_mem x.2 y.2).1.1⟩ : E_Fp) =
          ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ * ⟨toZModMat y.1, hmod_mem y.2.1.1⟩ :=
        Subtype.ext (toZModMat_mul x.1 y.1)
      dsimp only [π]
      rw [h, map_mul, hT_supp x, hT_supp y, Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same,
        Matrix.single_mul_single_same]
      simp [Matrix.single]
    have hπ_u : π ⟨(T i).u, (T i).u_mem⟩ = 1 := by
      have h : (⟨toZModMat (u i (a₀ i)), hmod_mem (T i).u_mem.1.1⟩ : E_Fp) =
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1)) :=
        Subtype.ext (hu_mod i (a₀ i))
      simp only [π, T, ClosedPadicSubrng.corner, h, AlgEquiv.apply_symm_apply, Pi.single_eq_same,
        Matrix.single, Matrix.of_apply, and_self, ↓reduceIte]
    have hπ_smul : ∀ (c : ℤ_[p]) (x : (T i).carrier),
        π ⟨c • x.1, (T i).smul_mem c x.2⟩ = PadicInt.toZMod c • π x := by
      intro c x
      have h : (⟨toZModMat (c • x.1), hmod_mem ((T i).smul_mem c x.2).1.1⟩ : E_Fp) =
          PadicInt.toZMod c • ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ :=
        Subtype.ext (by ext a b; simp [toZModMat])
      simp only [π, h, map_smul, Pi.smul_apply, Matrix.smul_apply]
    have hπ_surj : Function.Surjective π := by
      intro c
      obtain ⟨x0, hx0_mem, hx0_mod⟩ :=
        hsurj_mod (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) c)))
      let x := u i (a₀ i) * x0 * u i (a₀ i)
      have hx_T : x ∈ (T i).carrier :=
        ⟨⟨E_Zp.mul_mem (E_Zp.mul_mem (hu_R i (a₀ i)).1 hx0_mem) (hu_R i (a₀ i)).1,
          by rw [← mul_assoc, ← mul_assoc, (hu_R i (a₀ i)).2.1],
          by rw [mul_assoc, (hu_R i (a₀ i)).2.2]⟩,
         by rw [← mul_assoc, ← mul_assoc, hu_id i (a₀ i)],
         by rw [mul_assoc, hu_id i (a₀ i)]⟩
      refine ⟨⟨x, hx_T⟩, ?_⟩
      have hx_F : (⟨toZModMat x, hmod_mem hx_T.1.1⟩ : E_Fp) =
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) c)) := by
        apply Subtype.ext
        simp only [x, toZModMat_mul, hu_mod, hx0_mod]
        change (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1)) *
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) c)) *
          eMatFp.symm (Pi.single i (Matrix.single (a₀ i) (a₀ i) 1))).1 = _
        congr 1; apply eMatFp.injective
        rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hji : j = i
        · subst hji; simp [Matrix.single_mul_single_same]
        · simp [Pi.single_eq_of_ne hji]
      simp only [π, hx_F, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Matrix.single,
        Matrix.of_apply, and_self, ↓reduceIte]
    have hπ_ker : ∀ x : (T i).carrier, π x = 0 ↔ toZModMat x.1 = 0 := by
      intro x
      constructor
      · intro h0
        have heq : eMatFp ⟨toZModMat x.1, hmod_mem x.2.1.1⟩ = 0 := by
          rw [hT_supp x, h0]
          funext j
          by_cases hji : j = i
          · subst hji; ext a b; simp [Matrix.single]
          · simp [Pi.single_eq_of_ne hji]
        exact congrArg Subtype.val (eMatFp.injective (heq.trans (map_zero eMatFp).symm))
      · intro h0
        have hF : (⟨toZModMat x.1, hmod_mem x.2.1.1⟩ : E_Fp) = 0 := Subtype.ext h0
        simp only [π, hF, map_zero, Pi.zero_apply, Matrix.zero_apply]
    obtain ⟨α, hα_mem, hcomm, huniq, hinv⟩ :=
      padic_field_lift (T i) π hπ_add hπ_mul hπ_u hπ_smul hπ_surj hπ_ker
    have hu_ne : (T i).u ≠ 0 := fun h0 => by
      have h1 := hπ_u
      have h2 : π ⟨(T i).u, (T i).u_mem⟩ = 0 := (hπ_ker _).mpr (by
        change toZModMat (T i).u = 0; rw [h0, toZModMat_zero])
      rw [h1] at h2; exact one_ne_zero h2
    haveI : Module.Finite (ZMod p) (k i) :=
      Module.Finite.of_surjective (Fintype.linearCombination (ZMod p) (id : k i → k i))
        (fun x => ⟨Pi.single x 1, by simp [Fintype.linearCombination_apply]⟩)
    have hf_pos : 0 < Module.finrank (ZMod p) (k i) := Module.finrank_pos
    obtain ⟨instF, instA, h1, h2, h3, h4, h5, h6, h7⟩ :=
      PadicBlockField.structure_of_lift hf_pos α hα_mem hcomm huniq hinv hu_ne
    exact ⟨instF, instA, π, h1, h2, h3, h4, h5, h6, h7, hT_supp, hπ_ker⟩
  choose instF instA π hF_add hF_mul hF_one hF_smul hF_finrank hint_T hbasis_T hT_supp hπ_ker using
    hT_struct
  letI : ∀ i, Field (PadicBlockField (T i)) := instF
  letI : ∀ i, Algebra ℚ_[p] (PadicBlockField (T i)) := instA
  -- Helper lemmas for matrix unit orthogonality
  have hz_y_orth : ∀ i a b, z i a * y i b = if a = b then u i (a₀ i) else 0 := fun i a b => by
    split_ifs with hab
    · subst hab; exact (hyz_inv i a).1
    · calc z i a * y i b = (z i a * u i a) * (u i b * y i b) := by
            rw [(hz_lr i a).2, (hy_lr i b).1]
        _ = z i a * (u i a * u i b) * y i b := by simp only [mul_assoc]
        _ = 0 := by rw [hu_orth i a b hab, mul_zero, zero_mul]
  have hz_y_diff : ∀ i j a b, i ≠ j → z i a * y j b = 0 := fun i j a b hij => by
    calc z i a * y j b = (z i a * cZ i) * (cZ j * y j b) := by
          rw [(hyz_R i a).2.2.2, (hyz_R j b).1.2.1]
      _ = z i a * (cZ i * cZ j) * y j b := by simp only [mul_assoc]
      _ = 0 := by rw [hcZ_orth i j hij, mul_zero, zero_mul]
  have hT_lr : ∀ i (x : PadicBlockField (T i)),
      coeM (u i (a₀ i)) * x.mat = x.mat ∧ x.mat * coeM (u i (a₀ i)) = x.mat := fun i x => by
    rcases x.mem with ⟨m, t, ht, hxt⟩
    have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m hp_ne_Qp
    constructor
    · apply smul_right_injective (Mat n ℚ_[p]) hpm
      dsimp only
      rw [← Matrix.mul_smul, hxt, ← map_mul, ht.2.1]
    · apply smul_right_injective (Mat n ℚ_[p]) hpm
      dsimp only
      rw [← Matrix.smul_mul, hxt, ← map_mul, ht.2.2]
  have hF_zero : ∀ i, (0 : PadicBlockField (T i)).mat = 0 := fun i => by
    have h := hF_add i 0 0
    rw [add_zero] at h
    simpa using (congrArg (· - (0 : PadicBlockField (T i)).mat) h).symm
  have hF_sum : ∀ i {ι : Type} (s : Finset ι) (g : ι → PadicBlockField (T i)),
      (∑ a ∈ s, g a).mat = ∑ a ∈ s, (g a).mat := fun i {ι} s g => by
    induction s using Finset.induction_on with
    | empty => simpa using hF_zero i
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hF_add i, ih]
  -- Step 4: Construct eQp : E_Qp ≃ₐ[ℚ_[p]] Π i, Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i))
  let toMat (X : E_Qp) : (i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i)) :=
    fun i a b =>
      ⟨coeM (z i a) * X.1 * coeM (y i b), by
        obtain ⟨m, XZ, hXZ_mem, hXZ_eq⟩ := hclear_EQp X
        refine ⟨m, z i a * XZ * y i b, ?_, ?_⟩
        · exact ⟨⟨E_Zp.mul_mem (E_Zp.mul_mem (hyz_R i a).2.1 hXZ_mem) (hyz_R i b).1.1,
            by rw [← mul_assoc, ← mul_assoc, (hyz_R i a).2.2.1],
            by rw [mul_assoc, (hyz_R i b).1.2.2]⟩,
           by rw [← mul_assoc, ← mul_assoc, (hz_lr i a).1],
           by rw [mul_assoc, (hy_lr i b).2]⟩
        · rw [← Matrix.smul_mul, ← Matrix.mul_smul, hXZ_eq, map_mul, map_mul]⟩
  let fromMat (M : (i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i))) : E_Qp :=
    ⟨∑ i : Fin r, ∑ a : Fin (e i), ∑ b : Fin (e i),
        coeM (y i a) * (M i a b).mat * coeM (z i b), by
      intro g
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcomm_M : castMat ℚ_[p] (ρZ g) * (M i a b).mat = (M i a b).mat * castMat ℚ_[p] (ρZ g) := by
        rcases (M i a b).mem with ⟨m, t, ht, hmt⟩
        have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m hp_ne_Qp
        apply smul_right_injective (Mat n ℚ_[p]) hpm
        dsimp only
        rw [← Matrix.mul_smul, ← Matrix.smul_mul, hmt, ← hcast_Zp_Qp g, ← map_mul, ← map_mul,
          ht.1.1 g]
      have hcomm_y : castMat ℚ_[p] (ρZ g) * coeM (y i a) = coeM (y i a) * castMat ℚ_[p] (ρZ g) := by
        rw [← hcast_Zp_Qp g, ← map_mul, ← map_mul, (hyz_R i a).1.1 g]
      have hcomm_z : castMat ℚ_[p] (ρZ g) * coeM (z i b) = coeM (z i b) * castMat ℚ_[p] (ρZ g) := by
        rw [← hcast_Zp_Qp g, ← map_mul, ← map_mul, (hyz_R i b).2.1 g]
      calc castMat ℚ_[p] (ρZ g) * (coeM (y i a) * (M i a b).mat * coeM (z i b))
          = (castMat ℚ_[p] (ρZ g) * coeM (y i a)) * (M i a b).mat * coeM (z i b) := by
            simp only [mul_assoc]
        _ = coeM (y i a) * (castMat ℚ_[p] (ρZ g) * (M i a b).mat) * coeM (z i b) := by
            rw [hcomm_y]; simp only [mul_assoc]
        _ = coeM (y i a) * (M i a b).mat * (castMat ℚ_[p] (ρZ g) * coeM (z i b)) := by
            rw [hcomm_M]; simp only [mul_assoc]
        _ = coeM (y i a) * (M i a b).mat * coeM (z i b) * castMat ℚ_[p] (ρZ g) := by
            rw [hcomm_z]; simp only [mul_assoc]⟩
  have hcentral_Qp : ∀ (i : Fin r) (X : E_Qp), X.1 * coeM (cZ i) = coeM (cZ i) * X.1 := by
    intro i X
    obtain ⟨m, XZ, hXZ_mem, hXZ_eq⟩ := hclear_EQp X
    have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m hp_ne_Qp
    apply smul_right_injective (Mat n ℚ_[p]) hpm
    dsimp only
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hXZ_eq, ← map_mul, ← map_mul, hcZ_central i XZ hXZ_mem]
  have htoMat_one : toMat 1 = 1 := by
    funext i
    ext a b
    apply PadicBlockField.ext
    change coeM (z i a) * 1 * coeM (y i b) = ((1 : Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i))) a b).mat
    rw [mul_one, ← map_mul, hz_y_orth i a b, Matrix.one_apply]
    split_ifs with hab
    · exact (hF_one i).symm
    · rw [map_zero, hF_zero i]
  have htoMat_mul : ∀ X Y : E_Qp, toMat (X * Y) = toMat X * toMat Y := by
    intro X Y
    funext i
    ext a b
    apply PadicBlockField.ext
    change coeM (z i a) * (X.1 * Y.1) * coeM (y i b) =
      (∑ c : Fin (e i), toMat X i a c * toMat Y i c b).mat
    rw [hF_sum i]
    have hsum_eq : ∑ c : Fin (e i), (toMat X i a c * toMat Y i c b).mat =
        coeM (z i a) * X.1 * (∑ c : Fin (e i), coeM (u i c)) * Y.1 * coeM (y i b) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hF_mul i]
      change (coeM (z i a) * X.1 * coeM (y i c)) * (coeM (z i c) * Y.1 * coeM (y i b)) = _
      have hyz_c : coeM (y i c) * coeM (z i c) = coeM (u i c) := by
        rw [← map_mul, (hyz_inv i c).2]
      calc (coeM (z i a) * X.1 * coeM (y i c)) * (coeM (z i c) * Y.1 * coeM (y i b))
          = coeM (z i a) * X.1 * (coeM (y i c) * coeM (z i c)) * Y.1 * coeM (y i b) := by
            simp only [mul_assoc]
        _ = coeM (z i a) * X.1 * coeM (u i c) * Y.1 * coeM (y i b) := by rw [hyz_c]
    rw [hsum_eq, ← map_sum, hu_sum i, mul_assoc (coeM (z i a)) X.1 (coeM (cZ i)),
      hcentral_Qp i X, ← mul_assoc (coeM (z i a)) (coeM (cZ i)), ← map_mul, (hyz_R i a).2.2.2]
    simp only [mul_assoc]
  have htoMat_add : ∀ X Y : E_Qp, toMat (X + Y) = toMat X + toMat Y := fun X Y => by
    funext i; ext a b; apply PadicBlockField.ext
    rw [Pi.add_apply, Matrix.add_apply, hF_add i]
    change coeM (z i a) * (X.1 + Y.1) * coeM (y i b) =
      coeM (z i a) * X.1 * coeM (y i b) + coeM (z i a) * Y.1 * coeM (y i b)
    rw [mul_add, add_mul]
  have htoMat_smul : ∀ (q : ℚ_[p]) (X : E_Qp), toMat (q • X) = q • toMat X := fun q X => by
    funext i; ext a b; apply PadicBlockField.ext
    rw [Pi.smul_apply, Matrix.smul_apply, hF_smul i]
    change coeM (z i a) * (q • X.1) * coeM (y i b) = q • (coeM (z i a) * X.1 * coeM (y i b))
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hleft_inv : ∀ X : E_Qp, fromMat (toMat X) = X := by
    intro X
    apply Subtype.ext
    change ∑ i : Fin r, ∑ a : Fin (e i), ∑ b : Fin (e i),
      coeM (y i a) * (coeM (z i a) * X.1 * coeM (y i b)) * coeM (z i b) = X.1
    have hinner : ∀ i : Fin r, ∑ a : Fin (e i), ∑ b : Fin (e i),
        coeM (y i a) * (coeM (z i a) * X.1 * coeM (y i b)) * coeM (z i b) =
        coeM (cZ i) * X.1 := fun i => by
      have h1 : ∀ a : Fin (e i), ∑ b : Fin (e i),
          coeM (y i a) * (coeM (z i a) * X.1 * coeM (y i b)) * coeM (z i b) =
          coeM (u i a) * X.1 * coeM (cZ i) := fun a => by
        rw [← hu_sum i, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hya : coeM (y i a) * coeM (z i a) = coeM (u i a) := by
          rw [← map_mul, (hyz_inv i a).2]
        have hyb : coeM (y i b) * coeM (z i b) = coeM (u i b) := by
          rw [← map_mul, (hyz_inv i b).2]
        calc coeM (y i a) * (coeM (z i a) * X.1 * coeM (y i b)) * coeM (z i b)
            = (coeM (y i a) * coeM (z i a)) * X.1 * (coeM (y i b) * coeM (z i b)) := by
              simp only [mul_assoc]
          _ = coeM (u i a) * X.1 * coeM (u i b) := by rw [hya, hyb]
      simp_rw [h1]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, hu_sum i, mul_assoc, hcentral_Qp i X,
        ← mul_assoc, ← map_mul, hcZ_id i]
    simp_rw [hinner]
    rw [← Finset.sum_mul, ← map_sum, hcZ_sum, map_one, one_mul]
  have hright_inv : ∀ M : (i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i)),
      toMat (fromMat M) = M := by
    intro M
    funext i; ext a b; apply PadicBlockField.ext
    change coeM (z i a) * (∑ j : Fin r, ∑ a' : Fin (e j), ∑ b' : Fin (e j),
      coeM (y j a') * (M j a' b').mat * coeM (z j b')) * coeM (y i b) = (M i a b).mat
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single a]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single b]
        · have h1 : coeM (z i a) * coeM (y i a) = coeM (u i (a₀ i)) := by
            rw [← map_mul, (hyz_inv i a).1]
          have h2 : coeM (z i b) * coeM (y i b) = coeM (u i (a₀ i)) := by
            rw [← map_mul, (hyz_inv i b).1]
          calc coeM (z i a) * (coeM (y i a) * (M i a b).mat * coeM (z i b)) * coeM (y i b)
              = (coeM (z i a) * coeM (y i a)) * (M i a b).mat * (coeM (z i b) * coeM (y i b)) := by
                simp only [mul_assoc]
            _ = coeM (u i (a₀ i)) * (M i a b).mat * coeM (u i (a₀ i)) := by rw [h1, h2]
            _ = (M i a b).mat := by rw [(hT_lr i (M i a b)).1, (hT_lr i (M i a b)).2]
        · intro b' _ hb'
          have h2 : coeM (z i b') * coeM (y i b) = 0 := by
            rw [← map_mul, hz_y_orth i b' b, if_neg hb', map_zero]
          calc coeM (z i a) * (coeM (y i a) * (M i a b').mat * coeM (z i b')) * coeM (y i b)
              = coeM (z i a) * coeM (y i a) * (M i a b').mat * (coeM (z i b') * coeM (y i b)) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h2, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a' _ ha'
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun b' _ => ?_
        have h1 : coeM (z i a) * coeM (y i a') = 0 := by
          rw [← map_mul, hz_y_orth i a a', if_neg ha'.symm, map_zero]
        calc coeM (z i a) * (coeM (y i a') * (M i a' b').mat * coeM (z i b')) * coeM (y i b)
            = (coeM (z i a) * coeM (y i a')) * (M i a' b').mat * coeM (z i b') * coeM (y i b) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h1, zero_mul, zero_mul, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hji
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun b' _ => ?_
      have h1 : coeM (z i a) * coeM (y j a') = 0 := by
        rw [← map_mul, hz_y_diff i j a a' hji.symm, map_zero]
      calc coeM (z i a) * (coeM (y j a') * (M j a' b').mat * coeM (z j b')) * coeM (y i b)
          = (coeM (z i a) * coeM (y j a')) * (M j a' b').mat * coeM (z j b') * coeM (y i b) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h1, zero_mul, zero_mul, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let eQp : E_Qp ≃ₐ[ℚ_[p]] ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (PadicBlockField (T i))) :=
    AlgEquiv.ofLinearEquiv
      (LinearEquiv.ofLinearMap
        { toFun := toMat
          map_add' := htoMat_add
          map_smul' := htoMat_smul }
        { toFun := fromMat
          map_add' := fun M1 M2 => by
            rw [← hleft_inv (fromMat M1 + fromMat M2), htoMat_add, hright_inv, hright_inv]
          map_smul' := fun q M => by
            dsimp only [RingHom.id_apply]
            rw [← hleft_inv (q • fromMat M), htoMat_smul, hright_inv] }
        (LinearMap.ext hright_inv)
        (LinearMap.ext hleft_inv))
      htoMat_one
      htoMat_mul
  refine ⟨cZ, hcZ_id, hcZ_mem, hcZ_mod, T, instF, instA, eQp, ?_, hF_finrank, hF_mul, hF_smul,
    hint_T, hbasis_T, ?_⟩
  · intro i
    funext j
    by_cases hji : j = i
    · subst hji
      ext a b
      apply PadicBlockField.ext
      rw [Pi.single_eq_same, Matrix.one_apply]
      change coeM (z j a) * coeM (cZ j) * coeM (y j b) = _
      rw [← map_mul, (hyz_R j a).2.2.2, ← map_mul, hz_y_orth j a b]
      split_ifs with hab
      · exact (hF_one j).symm
      · rw [map_zero, hF_zero j]
    · ext a b
      apply PadicBlockField.ext
      rw [Pi.single_eq_of_ne hji, Matrix.zero_apply, hF_zero j]
      change coeM (z j a) * coeM (cZ i) * coeM (y j b) = 0
      have h0 : z j a * cZ i = 0 := by
        calc z j a * cZ i = (z j a * cZ j) * cZ i := by rw [(hyz_R j a).2.2.2]
          _ = z j a * (cZ j * cZ i) := mul_assoc _ _ _
          _ = 0 := by rw [hcZ_orth j i hji, mul_zero]
      rw [← map_mul, h0, map_zero, zero_mul]
  · intro xs hxs
    choose ts hts_mem hts_eq using hxs
    let M_Zp : Mat n ℤ_[p] := ∑ i : Fin r, ∑ a : Fin (e i), y i a * ts i * z i a
    let α : ∀ i, k i := fun i => π i ⟨ts i, hts_mem i⟩
    have hM_mem : M_Zp ∈ E_Zp.carrier :=
      E_Zp.sum_mem _ fun i _ => E_Zp.sum_mem _ fun a _ =>
        E_Zp.mul_mem (E_Zp.mul_mem (hyz_R i a).1.1 (hts_mem i).1.1) (hyz_R i a).2.1
    refine ⟨M_Zp, α, ?_, hM_mem, ?_, ?_⟩
    · change (fromMat (fun i => Matrix.scalar (Fin (e i)) (xs i))).1 = coeM M_Zp
      change (∑ i : Fin r, ∑ a : Fin (e i), ∑ b : Fin (e i),
        coeM (y i a) * ((Matrix.scalar (Fin (e i)) (xs i)) a b).mat * coeM (z i b)) =
        coeM (∑ i : Fin r, ∑ a : Fin (e i), y i a * ts i * z i a)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, hts_eq i, map_mul]; rfl
      · intro b _ hba
        have h0 : ((Matrix.scalar (Fin (e i)) (xs i)) a b).mat = 0 := by
          simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (Ne.symm hba)]
          exact hF_zero i
        rw [h0, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro hM
      have hM_eq : (⟨toZModMat M_Zp, hM⟩ : E_Fp) =
          ∑ i : Fin r, ∑ a : Fin (e i),
            ⟨toZModMat (y i a * ts i * z i a),
              hmod_mem (E_Zp.mul_mem (E_Zp.mul_mem (hyz_R i a).1.1 (hts_mem i).1.1)
                (hyz_R i a).2.1)⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finset_sum]
        change PadicInt.toZMod.mapMatrix (∑ i : Fin r, ∑ a : Fin (e i), y i a * ts i * z i a) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]; rfl
      rw [hM_eq, map_sum]
      have hterm : ∀ i : Fin r,
          eMatFp (∑ a : Fin (e i),
            (⟨toZModMat (y i a * ts i * z i a),
              hmod_mem (E_Zp.mul_mem (E_Zp.mul_mem (hyz_R i a).1.1 (hts_mem i).1.1)
                (hyz_R i a).2.1)⟩ : E_Fp)) =
          Pi.single i (Matrix.scalar (Fin (e i)) (α i)) := by
        intro i
        rw [map_sum]
        have hterm_a : ∀ a : Fin (e i),
            eMatFp ⟨toZModMat (y i a * ts i * z i a),
              hmod_mem (E_Zp.mul_mem (E_Zp.mul_mem (hyz_R i a).1.1 (hts_mem i).1.1)
                (hyz_R i a).2.1)⟩ =
            Pi.single i (Matrix.single a a (α i)) := by
          intro a
          have hprod : (⟨toZModMat (y i a * ts i * z i a),
              hmod_mem (E_Zp.mul_mem (E_Zp.mul_mem (hyz_R i a).1.1 (hts_mem i).1.1)
                (hyz_R i a).2.1)⟩ : E_Fp) =
              eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1)) *
              ⟨toZModMat (ts i), hmod_mem (hts_mem i).1.1⟩ *
              eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1)) := by
            apply Subtype.ext
            simp only [toZModMat_mul]
            change toZModMat (y i a) * toZModMat (ts i) * toZModMat (z i a) =
              (eMatFp.symm (Pi.single i (Matrix.single a (a₀ i) 1))).1 * toZModMat (ts i) *
              (eMatFp.symm (Pi.single i (Matrix.single (a₀ i) a 1))).1
            rw [(hyz_mod i a).1, (hyz_mod i a).2]
          rw [hprod, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
            hT_supp i ⟨ts i, hts_mem i⟩]
          funext j
          by_cases hji : j = i
          · subst hji
            simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.single_mul_single_same, one_mul,
              mul_one, α]
          · simp [Pi.single_eq_of_ne hji]
        rw [Finset.sum_congr rfl fun a _ => hterm_a a]
        funext j
        by_cases hji : j = i
        · subst hji
          ext a b
          simp only [Finset.sum_apply, Pi.single_eq_same, Matrix.sum_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, Matrix.single, Matrix.of_apply]
          rw [Finset.sum_eq_single a]
          · by_cases hab : a = b
            · subst hab; simp
            · simp [hab]
          · intro c _ hca; simp [hca]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Pi.single_eq_of_ne hji, Finset.sum_apply]
          exact Finset.sum_eq_zero fun a _ => Pi.single_eq_of_ne hji _
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i
      rw [hπ_ker i ⟨ts i, hts_mem i⟩, toZModMat_eq_zero_iff_exists_smul]
      constructor
      · rintro ⟨t, ht⟩
        dsimp only at ht
        have ht_mem : t ∈ (T i).carrier := (T i).p_sat t (by rw [← ht]; exact hts_mem i)
        refine ⟨t, ht_mem, ?_⟩
        rw [hts_eq i, ht]
        ext a b; simp [coeM]
      · rintro ⟨t, _, hxt⟩
        refine ⟨t, PadicBlockField.coe_injective_mat ?_⟩
        rw [← hts_eq i, hxt]
        ext a b; simp [coeM]

/-- Center of a finite product of matrix algebras over fields is isomorphic to the product of fields. -/
noncomputable def centerPiMatrixAlgEquiv {K : Type} [Field K] {r : ℕ}
    (e : Fin r → ℕ) (he : ∀ i, 0 < e i)
    (F : Fin r → Type) [∀ i, Field (F i)] [∀ i, Algebra K (F i)] :
    Subalgebra.center K ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (F i)) ≃ₐ[K]
      ((i : Fin r) → F i) := by
  classical
  let A := (i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (F i)
  let a₀ (i : Fin r) : Fin (e i) := ⟨0, he i⟩
  have hmem_iff : ∀ M : A, M ∈ Subalgebra.center K A ↔
      ∀ i, M i = Matrix.scalar (Fin (e i)) ((M i) (a₀ i) (a₀ i)) := by
    intro M
    constructor
    · intro hM i
      rw [Subalgebra.mem_center_iff] at hM
      ext a b
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        have hcomm : (Pi.single i (Matrix.single (a₀ i) a (1 : F i)) :
            (j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (F j)) i * M i =
            M i * (Pi.single i (Matrix.single (a₀ i) a (1 : F i)) :
            (j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (F j)) i :=
          congrFun (hM (Pi.single i (Matrix.single (a₀ i) a 1))) i
        rw [Pi.single_eq_same] at hcomm
        have hent := congrFun (congrFun hcomm (a₀ i)) a
        simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply] at hent
        rw [Finset.sum_eq_single a, Finset.sum_eq_single (a₀ i)] at hent
        · simpa using hent
        · intro c _ hc; simp [hc.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; simp [hc.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hcomm : (Pi.single i (Matrix.single b b (1 : F i)) :
            (j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (F j)) i * M i =
            M i * (Pi.single i (Matrix.single b b (1 : F i)) :
            (j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (F j)) i :=
          congrFun (hM (Pi.single i (Matrix.single b b 1))) i
        rw [Pi.single_eq_same] at hcomm
        have hent := congrFun (congrFun hcomm a) b
        simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply] at hent
        rw [Finset.sum_eq_single b, Finset.sum_eq_single b] at hent
        · simp [hab, Ne.symm hab] at hent
          simp [hab, hent.symm]
        · intro c _ hc; simp [hc.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; simp [hc.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro hM
      rw [Subalgebra.mem_center_iff]
      intro N
      funext i
      rw [Pi.mul_apply, Pi.mul_apply, hM i]
      ext a b
      simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  refine AlgEquiv.ofBijective
    { toFun := fun M i => (M.1 i) (a₀ i) (a₀ i)
      map_one' := by funext i; simp
      map_mul' := fun M N => by
        funext i
        have hM := (hmem_iff M.1).mp M.2 i
        have hN := (hmem_iff N.1).mp N.2 i
        change (M.1 i * N.1 i) (a₀ i) (a₀ i) = _
        rw [hM, hN, ← map_mul, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        rfl
      map_zero' := by funext i; simp
      map_add' := fun M N => by funext i; rfl
      commutes' := fun c => by
        funext i
        change (algebraMap K (Matrix (Fin (e i)) (Fin (e i)) (F i)) c) (a₀ i) (a₀ i) = _
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply] }
    ⟨?_, ?_⟩
  · intro M N h
    apply Subtype.ext
    funext i
    have hi : M.1 i (a₀ i) (a₀ i) = N.1 i (a₀ i) (a₀ i) := congrFun h i
    rw [(hmem_iff M.1).mp M.2 i, (hmem_iff N.1).mp N.2 i, hi]
  · intro f
    let M : A := fun i => Matrix.scalar (Fin (e i)) (f i)
    have hM : M ∈ Subalgebra.center K A := (hmem_iff M).mpr fun i => by
      simp [M, Matrix.scalar_apply]
    refine ⟨⟨M, hM⟩, by funext i; simp [M, Matrix.scalar_apply]⟩

/-- `finrank` of `Matrix (Fin m) (Fin m) F` over a field `F` is `m * m`. -/
lemma finrank_matrix_sq {F : Type} [Field F] (m : ℕ) :
    Module.finrank F (Matrix (Fin m) (Fin m) F) = m * m := by
  let e : Matrix (Fin m) (Fin m) F ≃ₗ[F] (Fin m × Fin m → F) :=
    { toFun := fun M ab => M ab.1 ab.2
      invFun := fun f => Matrix.of fun a b => f (a, b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin]

/-- If a rational number has `p`-adic norm `≤ 1`, then `p` does not divide its denominator. -/
lemma rat_not_dvd_den_of_padic_norm_le_one {p : ℕ} [Fact p.Prime] (q : ℚ)
    (h : ‖(q : ℚ_[p])‖ ≤ 1) : ¬ p ∣ q.den := by
  intro hdvd
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnum_not : ¬ p ∣ q.num.natAbs := fun hnum =>
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hnum hdvd)
  have hnum_not_int : ¬ ((p : ℤ) ∣ q.num) := fun h1 =>
    hnum_not (Int.natCast_dvd.mp h1)
  have hnum_norm : ‖(q.num : ℚ_[p])‖ = 1 := by
    have hle : ‖(q.num : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have hge : (1 : ℝ) ≤ ‖(q.num : ℤ_[p])‖ := by
      by_contra hlt
      push_neg at hlt
      have hd : (p : ℤ_[p]) ∣ (q.num : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      have hz : PadicInt.toZMod (q.num : ℤ_[p]) = 0 := (toZMod_eq_zero_iff_dvd _).mpr hd
      rw [map_intCast] at hz
      exact hnum_not_int ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hz)
    have heq : ‖(q.num : ℤ_[p])‖ = 1 := le_antisymm hle hge
    simpa [PadicInt.norm_intCast_eq_padic_norm] using heq
  have hden_lt : ‖(q.den : ℚ_[p])‖ < 1 := by
    rcases hdvd with ⟨k, hk⟩
    have h1 : (q.den : ℚ_[p]) = (p : ℚ_[p]) * (k : ℚ_[p]) := by exact_mod_cast hk
    rw [h1, norm_mul, Padic.norm_p]
    have hk_le : ‖(k : ℚ_[p])‖ ≤ 1 := by
      rw [show (k : ℚ_[p]) = ((k : ℤ_[p]) : ℚ_[p]) by simp, ← PadicInt.norm_def]
      exact PadicInt.norm_le_one (k : ℤ_[p])
    calc (p : ℝ)⁻¹ * ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hk_le mat_p_inv_nonneg
      _ = (p : ℝ)⁻¹ := mul_one _
      _ < 1 := mat_p_inv_lt_one
  have hden_pos : 0 < ‖(q.den : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz)
  have hq_eq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    have h1 : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have h2 := congrArg (Rat.castHom ℚ_[p]) h1
    simpa using h2
  rw [hq_eq, norm_div, hnum_norm, one_div] at h
  have hgt : 1 < ‖(q.den : ℚ_[p])‖⁻¹ := one_lt_inv₀ hden_pos |>.mpr hden_lt
  linarith

/-- If a rational number has denominator dividing a power of `p` and `p`-adic norm `≤ 1`,
    then it is an integer. -/
lemma rat_exists_int_of_div_p_pow_and_padic_norm_le_one {p : ℕ} [Fact p.Prime] (q : ℚ)
    (h : ‖(q : ℚ_[p])‖ ≤ 1) (hpow : ∃ (z : ℤ) (m : ℕ), q = (z : ℚ) / (p : ℚ) ^ m) :
    ∃ w : ℤ, q = (w : ℚ) := by
  have hp : p.Prime := Fact.out
  have hnot_dvd : ¬ p ∣ q.den := rat_not_dvd_den_of_padic_norm_le_one q h
  rcases hpow with ⟨z, m, hq⟩
  have hpm_ne : ((p : ℚ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul_Q : (q.num : ℚ) * (p : ℚ) ^ m = (z : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (p : ℚ) ^ m := by
      rw [Rat.num_div_den, hq]
    field_simp [hden_ne, hpm_ne] at h1
    linarith
  have hmul_Z : q.num * (p : ℤ) ^ m = z * (q.den : ℤ) := by exact_mod_cast hmul_Q
  have hdvd_Z : (q.den : ℤ) ∣ q.num * (p : ℤ) ^ m := ⟨z, by linarith⟩
  have hdvd_N : q.den ∣ q.num.natAbs * p ^ m := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_Z
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hdvd_pm : q.den ∣ p ^ m := (q.reduced.symm).dvd_of_dvd_mul_left hdvd_N
  rcases (Nat.dvd_prime_pow hp).mp hdvd_pm with ⟨k, _, hden_eq⟩
  have hk0 : k = 0 := by
    by_contra hk
    exact hnot_dvd (hden_eq ▸ dvd_pow_self p hk)
  have hden1 : q.den = 1 := by rw [hden_eq, hk0, pow_zero]
  refine ⟨q.num, ?_⟩
  conv_lhs => rw [← Rat.num_div_den q]
  rw [hden1, Nat.cast_one, div_one]

/-- Characteristic polynomial commutes with applying a ring homomorphism to a matrix. -/
lemma charpoly_map_ringHom {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R) :
    (f.mapMatrix M).charpoly = M.charpoly.map f := by
  unfold Matrix.charpoly
  have hdet := (Polynomial.mapRingHom f).map_det (Matrix.charmatrix M)
  change Matrix.det (Matrix.charmatrix (f.mapMatrix M)) = (Polynomial.mapRingHom f) (Matrix.det (Matrix.charmatrix M))
  rw [hdet]
  congr 1
  ext i j
  simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, map_sub]
  congr 1
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- If `x ∈ 𝓞 K` and multiplication by `x / p` on `ℚ_[p] ⊗[ℚ] K ≃ₐ Π i, F i` has `ℤ_[p]`-matrix
    entries in each block basis `bF i`, then `x / p` is integral over `ℤ`. -/
lemma isIntegral_div_p_of_padic_blocks {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [CharZero K] [NumberField K]
    {r f : ℕ} {F : Fin r → Type} [∀ i, Field (F i)] [∀ i, Algebra ℚ_[p] (F i)]
    (eTensorPi : (ℚ_[p] ⊗[ℚ] K) ≃ₐ[ℚ_[p]] ((i : Fin r) → F i))
    (bF : ∀ i, Module.Basis (Fin f) ℚ_[p] (F i))
    (x : NumberField.RingOfIntegers K)
    (hmem : ∀ i (j j' : Fin f),
      ‖(bF i).repr ((eTensorPi ((1 : ℚ_[p]) ⊗ₜ[ℚ] ((x : K) / (p : K))) i) * bF i j) j'‖ ≤ 1) :
    IsIntegral ℤ ((x : K) / (p : K)) := by
  classical
  have hp : p.Prime := Fact.out
  let y : K := (x : K) / (p : K)
  let fK : Module.End ℚ K := Algebra.lmul ℚ K y
  let fT : Module.End ℚ_[p] (ℚ_[p] ⊗[ℚ] K) := fK.baseChange ℚ_[p]
  let yPi : (i : Fin r) → F i := eTensorPi ((1 : ℚ_[p]) ⊗ₜ[ℚ] y)
  let fPi : Module.End ℚ_[p] ((i : Fin r) → F i) := Algebra.lmul ℚ_[p] ((i : Fin r) → F i) yPi
  -- Step 1: Build ℚ_[p]-basis bPi of Π i, F i
  let vPi : Fin r × Fin f → ((i : Fin r) → F i) := fun ij => Pi.single ij.1 (bF ij.1 ij.2)
  have hvPi_li : LinearIndependent ℚ_[p] vPi := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ij
    have hi := congrFun hc ij.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hi
    have hsum_i : ∑ ab : Fin r × Fin f, c ab • vPi ab ij.1 =
        ∑ j : Fin f, c (ij.1, j) • bF ij.1 j := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ij.1]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [vPi]
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun j _ => by simp [vPi, Pi.single_eq_of_ne (Ne.symm hi')]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_i] at hi
    exact Fintype.linearIndependent_iff.mp (bF ij.1).linearIndependent (fun j => c (ij.1, j)) hi ij.2
  have hvPi_sp : ⊤ ≤ Submodule.span ℚ_[p] (Set.range vPi) := by
    intro g _
    have hg : g = ∑ i : Fin r, ∑ j : Fin f, (bF i).repr (g i) j • vPi (i, j) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Finset.sum_apply]
        simpa [vPi] using ((bF i).sum_repr (g i)).symm
      · intro i' _ hi'
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ => by simp [vPi, Pi.single_eq_of_ne (Ne.symm hi')]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hg]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  let bPi : Module.Basis (Fin r × Fin f) ℚ_[p] ((i : Fin r) → F i) := Module.Basis.mk hvPi_li hvPi_sp
  -- Step 2: Show eTensorPi intertwines fT and fPi, hence charpoly fPi = (charpoly fK).map (algebraMap ℚ ℚ_[p])
  have hintertwine : ∀ t : ℚ_[p] ⊗[ℚ] K, eTensorPi (fT t) = fPi (eTensorPi t) := by
    intro t
    refine TensorProduct.induction_on t (by simp) (fun q z => ?_) (fun u v hu hv => by
      rw [map_add, map_add, map_add, map_add, hu, hv])
    have hfT : fT (q ⊗ₜ[ℚ] z) = ((1 : ℚ_[p]) ⊗ₜ[ℚ] y) * (q ⊗ₜ[ℚ] z) := by
      rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    rw [hfT, map_mul]
    rfl
  let bT : Module.Basis (Fin r × Fin f) ℚ_[p] (ℚ_[p] ⊗[ℚ] K) :=
    bPi.map eTensorPi.symm.toLinearEquiv
  have hmat_eq : LinearMap.toMatrix bT bT fT = LinearMap.toMatrix bPi bPi fPi := by
    ext ij kl
    simp only [LinearMap.toMatrix_apply, bT, Module.Basis.map_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, AlgEquiv.coe_toLinearEquiv]
    have h1 := hintertwine (eTensorPi.symm (bPi kl))
    rw [AlgEquiv.apply_symm_apply] at h1
    change (bPi.repr (eTensorPi (fT (eTensorPi.symm (bPi kl))))) ij = _
    rw [h1]
  have hchar_eq : (LinearMap.toMatrix bPi bPi fPi).charpoly =
      fK.charpoly.map (algebraMap ℚ ℚ_[p]) := by
    rw [← hmat_eq, LinearMap.charpoly_toMatrix fT bT]
    exact LinearMap.charpoly_baseChange fK ℚ_[p]
  -- Step 3: Show every entry of LinearMap.toMatrix bPi bPi fPi has norm ≤ 1
  have hmat_norm : ∀ ij kl : Fin r × Fin f, ‖(LinearMap.toMatrix bPi bPi fPi) ij kl‖ ≤ 1 := by
    intro ij kl
    rw [LinearMap.toMatrix_apply]
    have hrepr_apply : ∀ (g : (i : Fin r) → F i) (ab : Fin r × Fin f),
        bPi.repr g ab = (bF ab.1).repr (g ab.1) ab.2 := by
      intro g ab
      have hg : g = ∑ i : Fin r, ∑ j : Fin f, (bF i).repr (g i) j • bPi (i, j) := by
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · rw [Finset.sum_apply]
          simpa [bPi, vPi] using ((bF i).sum_repr (g i)).symm
        · intro i' _ hi'
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun j _ => by simp [bPi, vPi, Pi.single_eq_of_ne (Ne.symm hi')]
        · intro h; exact (h (Finset.mem_univ _)).elim
      conv_lhs => rw [hg]
      rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ab.1]
      · rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ab.2]
        · simp [bPi.repr_self]
        · intro j _ hj
          have hne : (ab.1, j) ≠ ab := fun h => hj (congrArg Prod.snd h)
          simp [bPi.repr_self, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'
        rw [map_sum, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun j _ => by
          have hne : (i', j) ≠ ab := fun h => hi' (congrArg Prod.fst h)
          simp [bPi.repr_self, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrepr_apply]
    have hbPikl : bPi kl = vPi kl := congrFun (Module.Basis.coe_mk hvPi_li hvPi_sp) kl
    rw [hbPikl]
    change ‖(bF ij.1).repr ((yPi * vPi kl) ij.1) ij.2‖ ≤ 1
    by_cases h1 : ij.1 = kl.1
    · rcases ij with ⟨i1, j1⟩
      rcases kl with ⟨i2, j2⟩
      dsimp only at h1 ⊢
      subst h1
      simpa [vPi, Pi.mul_apply, Pi.single_eq_same] using hmem i1 j2 j1
    · have h0 : (yPi * vPi kl) ij.1 = 0 := by
        simp [vPi, Pi.mul_apply, Pi.single_eq_of_ne h1]
      rw [h0, map_zero, Finsupp.zero_apply, norm_zero]
      exact zero_le_one
  let M_Zp : Matrix (Fin r × Fin f) (Fin r × Fin f) ℤ_[p] :=
    Matrix.of fun ij kl => ⟨(LinearMap.toMatrix bPi bPi fPi) ij kl, hmat_norm ij kl⟩
  have hM_coe : PadicInt.Coe.ringHom.mapMatrix M_Zp = LinearMap.toMatrix bPi bPi fPi := by
    ext ij kl; rfl
  have hcoeff_norm : ∀ k : ℕ, ‖((fK.charpoly.coeff k : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro k
    have h1 : fK.charpoly.map (algebraMap ℚ ℚ_[p]) = M_Zp.charpoly.map PadicInt.Coe.ringHom := by
      rw [← hchar_eq, ← hM_coe, charpoly_map_ringHom]
    have h2 := congrArg (fun P => Polynomial.coeff P k) h1
    simp only [Polynomial.coeff_map] at h2
    change ‖(algebraMap ℚ ℚ_[p]) (fK.charpoly.coeff k)‖ ≤ 1
    rw [h2]
    exact (M_Zp.charpoly.coeff k).2
  -- Step 4: Show every coefficient of fK.charpoly lies in the subring Z[1/p] of ℚ
  let Sp : Subring ℚ :=
    { carrier := {q : ℚ | ∃ (z : ℤ) (m : ℕ), q = (z : ℚ) / (p : ℚ) ^ m}
      mul_mem' := by
        rintro a b ⟨za, ma, rfl⟩ ⟨zb, mb, rfl⟩
        exact ⟨za * zb, ma + mb, by push_cast; rw [pow_add]; ring⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro a b ⟨za, ma, rfl⟩ ⟨zb, mb, rfl⟩
        refine ⟨za * (p : ℤ) ^ mb + zb * (p : ℤ) ^ ma, ma + mb, ?_⟩
        have hpa : ((p : ℚ) ^ ma) ≠ 0 := pow_ne_zero ma (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hpb : ((p : ℚ) ^ mb) ≠ 0 := pow_ne_zero mb (Nat.cast_ne_zero.mpr hp.ne_zero)
        push_cast
        rw [pow_add]
        field_simp [hpa, hpb]
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro a ⟨z, m, rfl⟩
        exact ⟨-z, m, by push_cast; ring⟩ }
  let bInt := NumberField.integralBasis K
  let ι := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)
  haveI : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ (NumberField.RingOfIntegers K)
  have hMQ_mem : ∀ i j : ι, (LinearMap.toMatrix bInt bInt fK) i j ∈ Sp := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    have hact : fK (bInt j) = (p : ℚ)⁻¹ •
        algebraMap (NumberField.RingOfIntegers K) K (x * NumberField.RingOfIntegers.basis K j) := by
      change ((x : K) / (p : K)) * bInt j = _
      rw [NumberField.integralBasis_apply, map_mul, div_eq_inv_mul, Algebra.smul_def]
      change ((p : K)⁻¹ * (x : K)) * (NumberField.RingOfIntegers.basis K j : K) =
        (algebraMap ℚ K (p : ℚ)⁻¹) * ((x : K) * (NumberField.RingOfIntegers.basis K j : K))
      rw [map_inv₀, map_natCast, mul_assoc]
    rw [hact, map_smul, Finsupp.smul_apply, smul_eq_mul, NumberField.integralBasis_repr_apply]
    refine ⟨(NumberField.RingOfIntegers.basis K).repr (x * NumberField.RingOfIntegers.basis K j) i, 1, ?_⟩
    simp only [pow_one, div_eq_inv_mul]
    rfl
  let M_Sp : Matrix ι ι Sp := Matrix.of fun i j => ⟨(LinearMap.toMatrix bInt bInt fK) i j, hMQ_mem i j⟩
  have hMSp_coe : Sp.subtype.mapMatrix M_Sp = LinearMap.toMatrix bInt bInt fK := by
    ext i j; rfl
  have hcoeff_Sp : ∀ k : ℕ, fK.charpoly.coeff k ∈ Sp := by
    intro k
    have h1 : fK.charpoly = M_Sp.charpoly.map Sp.subtype := by
      rw [← LinearMap.charpoly_toMatrix fK bInt, ← hMSp_coe, charpoly_map_ringHom]
    rw [h1, Polynomial.coeff_map]
    exact (M_Sp.charpoly.coeff k).2
  -- Step 5: Lift fK.charpoly to a monic polynomial over ℤ and apply Cayley-Hamilton
  have hcoeff_int : ∀ k : ℕ, ∃ w : ℤ, fK.charpoly.coeff k = (w : ℚ) := fun k =>
    rat_exists_int_of_div_p_pow_and_padic_norm_le_one (fK.charpoly.coeff k) (hcoeff_norm k) (hcoeff_Sp k)
  choose w hw using hcoeff_int
  let N := fK.charpoly.natDegree
  let PZ : Polynomial ℤ := ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (w k)
  have hPZ_map : PZ.map (Int.castRingHom ℚ) = fK.charpoly := by
    ext k
    simp only [PZ, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finset_sum_coeff,
      Polynomial.coeff_monomial, Int.coe_castRingHom]
    by_cases hk : k ≤ N
    · rw [Finset.sum_eq_single k]
      · simp [hw k]
      · intro j _ hjk; simp [hjk]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)).symm
      · intro j hj
        have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjk : j ≠ k := by omega
        simp [hjk]
  have hPZ_monic : PZ.Monic := by
    have hmonQ : fK.charpoly.Monic := LinearMap.charpoly_monic fK
    rw [← hPZ_map] at hmonQ
    exact (Function.Injective.monic_map_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr hmonQ
  have hPZ_eval : Polynomial.aeval y PZ = 0 := by
    have h1 : Polynomial.aeval y PZ = Polynomial.aeval y fK.charpoly := by
      rw [← hPZ_map]
      exact Polynomial.aeval_eq_aeval_map (RingHom.ext_int _ _) PZ y
    rw [h1]
    exact Algebra.aeval_self_charpoly_lmul y
  exact ⟨PZ, hPZ_monic, hPZ_eval⟩

/-- From a family of ring homomorphisms `θ_res i : OK →+* k i` on a free `ℤ`-algebra `OK` of rank
    `r * f` whose joint kernel lies in `p OK`, deduce the unramified splitting of `p OK` into `r`
    distinct maximal ideals `Primes i = ker (θ_res i)` and the quotient isomorphisms. -/
lemma ok_prime_splitting_from_hom {p r f : ℕ} [Fact p.Prime]
    {OK : Type} [CommRing OK]
    (bOK : Module.Basis (Fin (r * f)) ℤ OK)
    (k : Fin r → Type) [∀ i, Field (k i)] [∀ i, Fintype (k i)] [∀ i, Algebra (ZMod p) (k i)]
    (hk_deg : ∀ i, Module.finrank (ZMod p) (k i) = f)
    (θ_res : ∀ i : Fin r, OK →+* k i)
    (hker_div : ∀ x : OK, (∀ i, θ_res i x = 0) → ∃ y : OK, x = (p : OK) * y) :
    let Primes : Fin r → Ideal OK := fun i => RingHom.ker (θ_res i)
    (∀ i, (Primes i).IsPrime ∧ (Primes i).IsMaximal ∧ (p : OK) ∈ Primes i) ∧
    Function.Injective Primes ∧
    (∀ Q : Ideal OK, Q.IsPrime → (p : OK) ∈ Q → ∃ i, Primes i = Q) ∧
    Ideal.span {(p : OK)} = ∏ i : Fin r, Primes i ∧
    (∀ i, Function.Surjective (θ_res i)) ∧
    (∀ i, RingHom.ker (θ_res i) = Primes i) ∧
    (∀ i, Nonempty ((OK ⧸ Primes i) ≃+* k i)) ∧
    Nonempty ((OK ⧸ Ideal.span {(p : OK)}) ≃+* ((i : Fin r) → k i)) := by
  classical
  intro Primes
  let I : Ideal OK := Ideal.span {(p : OK)}
  let ψ : OK →+* ((i : Fin r) → k i) := Pi.ringHom θ_res
  have hker_ψ : RingHom.ker ψ = I := by
    apply le_antisymm
    · intro x hx
      have h0 : ∀ i, θ_res i x = 0 := fun i => congrFun hx i
      rcases hker_div x h0 with ⟨y, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨y, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      change ψ (p : OK) = 0
      funext i
      change θ_res i (p : OK) = 0
      rw [map_natCast]
      have h1 : (p : k i) = algebraMap (ZMod p) (k i) (p : ZMod p) := by rw [map_natCast]
      rw [h1, CharP.cast_eq_zero, map_zero]
  -- Count cardinality of OK ⧸ I via basis bOK
  let qMap : OK →+ (Fin (r * f) → ZMod p) :=
    { toFun := fun x j => (bOK.repr x j : ZMod p)
      map_zero' := by funext j; simp
      map_add' := fun x y => by funext j; simp [map_add] }
  have hqMap_ker : ∀ x : OK, qMap x = 0 ↔ x ∈ I := by
    intro x
    constructor
    · intro hx
      have hdvd : ∀ j : Fin (r * f), (p : ℤ) ∣ bOK.repr x j := fun j =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (bOK.repr x j) p).mp (congrFun hx j)
      choose c hc using hdvd
      let y : OK := ∑ j : Fin (r * f), c j • bOK j
      have hxy : x = (p : OK) * y := by
        calc x = ∑ j : Fin (r * f), bOK.repr x j • bOK j := (bOK.sum_repr x).symm
          _ = ∑ j : Fin (r * f), ((p : ℤ) * c j) • bOK j :=
              Finset.sum_congr rfl fun j _ => by rw [hc j]
          _ = (p : ℤ) • y := by
              simp only [y, Finset.smul_sum, mul_smul]
          _ = (p : OK) * y := by rw [zsmul_eq_mul, Int.cast_natCast]
      exact Ideal.mem_span_singleton.mpr ⟨y, hxy⟩
    · intro hx
      rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
      funext j
      have h1 : (p : OK) * y = (p : ℤ) • y := by rw [zsmul_eq_mul, Int.cast_natCast]
      change (bOK.repr ((p : OK) * y) j : ZMod p) = 0
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
        CharP.cast_eq_zero, zero_mul]
  have hqMap_surj : Function.Surjective qMap := by
    intro v
    refine ⟨∑ j : Fin (r * f), ((v j).val : ℤ) • bOK j, ?_⟩
    funext j
    change (bOK.repr (∑ l : Fin (r * f), ((v l).val : ℤ) • bOK l) j : ZMod p) = v j
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · rw [map_smul, Finsupp.smul_apply, bOK.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    · intro l _ hlj
      rw [map_smul, Finsupp.smul_apply, bOK.repr_self, Finsupp.single_eq_of_ne hlj.symm, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let qBar : (OK ⧸ I) → (Fin (r * f) → ZMod p) :=
    Quotient.lift qMap (fun a b h => by
      have hab : a - b ∈ I := by
        have h1 := (Submodule.quotientRel_def I).mp h
        simpa [sub_eq_add_neg] using h1
      have h0 : qMap (a - b) = 0 := (hqMap_ker (a - b)).mpr hab
      rw [map_sub, sub_eq_zero] at h0
      exact h0)
  have hqBar_bij : Function.Bijective qBar := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      have h0 : qMap (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
      have hxy : x - y ∈ I := (hqMap_ker (x - y)).mp h0
      exact Ideal.Quotient.eq.mpr hxy
    · intro v
      obtain ⟨x, rfl⟩ := hqMap_surj v
      exact ⟨Ideal.Quotient.mk I x, rfl⟩
  let eCard : (OK ⧸ I) ≃ (Fin (r * f) → ZMod p) := Equiv.ofBijective qBar hqBar_bij
  letI : Fintype (OK ⧸ I) := Fintype.ofEquiv (Fin (r * f) → ZMod p) eCard.symm
  have hcard_Q : Fintype.card (OK ⧸ I) = p ^ (r * f) := by
    rw [Fintype.card_congr eCard, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard_Pi : Fintype.card ((i : Fin r) → k i) = p ^ (r * f) := by
    rw [Fintype.card_pi]
    have hki : ∀ i : Fin r, Fintype.card (k i) = p ^ f := fun i => by
      rw [← Nat.card_eq_fintype_card, ← FiniteField.pow_finrank_eq_natCard p (k i), hk_deg i]
    simp [hki, ← pow_mul, mul_comm]
  let ψBar : (OK ⧸ I) →+* ((i : Fin r) → k i) :=
    Ideal.Quotient.lift I ψ (fun x hx => by rw [← hker_ψ] at hx; exact hx)
  have hψBar_inj : Function.Injective ψBar := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h0 : ψ (x - y) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hab
    have hxy : x - y ∈ I := by rw [← hker_ψ]; exact h0
    exact Ideal.Quotient.eq.mpr hxy
  have hψBar_bij : Function.Bijective ψBar :=
    (Fintype.bijective_iff_injective_and_card ψBar).mpr ⟨hψBar_inj, hcard_Q.trans hcard_Pi.symm⟩
  let eOK_mod_p : (OK ⧸ I) ≃+* ((i : Fin r) → k i) := RingEquiv.ofBijective ψBar hψBar_bij
  have hψ_surj : Function.Surjective ψ := fun v => by
    obtain ⟨q, hq⟩ := hψBar_bij.2 v
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨x, hq⟩
  have hθ_surj : ∀ i : Fin r, Function.Surjective (θ_res i) := fun i c => by
    obtain ⟨x, hx⟩ := hψ_surj (Pi.single i c)
    exact ⟨x, (congrFun hx i).trans (Pi.single_eq_same i c)⟩
  have hquot_iso : ∀ i : Fin r, Nonempty ((OK ⧸ Primes i) ≃+* k i) := fun i =>
    ⟨RingHom.quotientKerEquivOfSurjective (hθ_surj i)⟩
  have hPrimes_max : ∀ i : Fin r, (Primes i).IsMaximal := fun i => by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (RingHom.quotientKerEquivOfSurjective (hθ_surj i)).toMulEquiv.isField
      (Field.toIsField (k i))
  have hPrimes_p : ∀ i : Fin r, (p : OK) ∈ Primes i := fun i => by
    change θ_res i (p : OK) = 0
    have h1 : (p : OK) ∈ I := Ideal.subset_span (Set.mem_singleton _)
    rw [← hker_ψ] at h1
    exact congrFun h1 i
  have hPrimes_inj : Function.Injective Primes := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := hψ_surj (Pi.single j 1)
    have hxi : x ∈ Primes i := by
      change θ_res i x = 0
      exact (congrFun hx i).trans (Pi.single_eq_of_ne hne 1)
    have hxj : x ∉ Primes j := by
      change θ_res j x ≠ 0
      have h1 : θ_res j x = 1 := (congrFun hx j).trans (Pi.single_eq_same j 1)
      rw [h1]; exact one_ne_zero
    exact hxj (hij ▸ hxi)
  have hPrimes_all : ∀ Q : Ideal OK, Q.IsPrime → (p : OK) ∈ Q → ∃ i, Primes i = Q := by
    intro Q hQ_prime hpQ
    have hI_le_Q : I ≤ Q := by rw [Ideal.span_singleton_le_iff_mem]; exact hpQ
    have hex_e : ∀ i : Fin r, ∃ e : OK, ψ e = Pi.single i 1 := fun i => hψ_surj (Pi.single i 1)
    choose es hes using hex_e
    have hsum_diff : 1 - ∑ i : Fin r, es i ∈ I := by
      rw [← hker_ψ]
      change ψ (1 - ∑ i : Fin r, es i) = 0
      rw [map_sub, map_one, map_sum]
      funext j
      rw [Pi.sub_apply, Pi.one_apply, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [hes j]
      · intro l _ hlj; simp [hes l, Pi.single_eq_of_ne (Ne.symm hlj)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hex_not_mem : ∃ i : Fin r, es i ∉ Q := by
      by_contra hall
      push_neg at hall
      have hsum_mem : ∑ i : Fin r, es i ∈ Q := Q.sum_mem fun i _ => hall i
      have h1_mem : (1 : OK) ∈ Q := by
        have h := Q.add_mem (hI_le_Q hsum_diff) hsum_mem
        simpa using h
      exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1_mem isUnit_one)
    rcases hex_not_mem with ⟨i, hi⟩
    refine ⟨i, (Ideal.IsMaximal.eq_iff_le (hPrimes_max i) hQ_prime.ne_top).mpr ?_⟩
    intro x hx
    have hxe_ker : x * es i ∈ I := by
      rw [← hker_ψ]
      change ψ (x * es i) = 0
      rw [map_mul, hes i]
      funext j
      by_cases hji : j = i
      · subst hji
        change θ_res j x * (Pi.single j 1 : (l : Fin r) → k l) j = 0
        have hx0 : θ_res j x = 0 := hx
        rw [hx0, zero_mul]
      · change θ_res j x * (Pi.single i 1 : (l : Fin r) → k l) j = 0
        rw [Pi.single_eq_of_ne hji, mul_zero]
    exact (hQ_prime.mem_or_mem (hI_le_Q hxe_ker)).resolve_right hi
  have hprod_eq : I = ∏ i : Fin r, Primes i := by
    have hcop : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).Pairwise
        (Function.onFun IsCoprime Primes) := by
      intro i _ j _ hij
      change IsCoprime (Primes i) (Primes j)
      rw [Ideal.isCoprime_iff_sup_eq]
      have hne : Primes i ≠ Primes j := fun h => hij (hPrimes_inj h)
      by_contra hne_top
      have h1 : Primes i = Primes i ⊔ Primes j := (hPrimes_max i).eq_of_le hne_top le_sup_left
      have hle : Primes j ≤ Primes i := le_sup_right.trans h1.symm.le
      exact hne ((Ideal.IsMaximal.eq_iff_le (hPrimes_max j) (hPrimes_max i).ne_top).mpr hle).symm
    have hprod_inf : ∏ i : Fin r, Primes i = ⨅ i : Fin r, Primes i := by
      simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop
    rw [hprod_inf, ← hker_ψ]
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_iInf, Primes]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  exact ⟨fun i => ⟨(hPrimes_max i).isPrime, hPrimes_max i, hPrimes_p i⟩, hPrimes_inj, hPrimes_all,
    hprod_eq, hθ_surj, fun _ => rfl, hquot_iso, ⟨eOK_mod_p⟩⟩

set_option maxHeartbeats 1600000 in
/-- Clause 3 of `main`: complete mod-p decomposition and all numerical/algebraic invariants. -/
lemma modp_decomposition {G : Type} [Group G] [Fintype G] {n p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ Fintype.card G)
    (ρQ : G →* Mat n ℚ)
    (hsimpleQ : IsSimpleModule (MonoidAlgebra ℚ G) (matRep ℚ ρQ).asModule)
    (ρZ : G →* Mat n ℤ)
    (P : (Mat n ℚ)ˣ)
    (hP : ∀ g : G, (P : Mat n ℚ) * ρQ g * (P⁻¹ : Mat n ℚ) = castMat ℚ (ρZ g)) :
    let VQ := (matRep ℚ ρQ).asModule
    let Vp := (intRep (ZMod p) ρZ).asModule
    let D := Module.End (MonoidAlgebra ℚ G) VQ
    let K := Subalgebra.center ℚ D
    let OK := integralClosure ℤ (Subring.center D)
    ∃ (r m d f : ℕ) (S : Fin r → Submodule (MonoidAlgebra (ZMod p) G) Vp)
      (Primes : Fin r → Ideal OK)
      (θ : OK →+* Module.End (MonoidAlgebra (ZMod p) G) Vp)
      (θ_res : ∀ i : Fin r, OK →+* Module.End (MonoidAlgebra (ZMod p) G) (S i)),
      0 < r ∧ 0 < m ∧ 0 < d ∧ 0 < f ∧
      (∀ i, IsSimpleModule (MonoidAlgebra (ZMod p) G) (S i)) ∧
      (∀ i j, i ≠ j → IsEmpty (S i ≃ₗ[MonoidAlgebra (ZMod p) G] S j)) ∧
      Nonempty (Vp ≃ₗ[MonoidAlgebra (ZMod p) G] ((i : Fin r) → Fin m → S i)) ∧
      (∀ i, Module.finrank (ZMod p) (S i) = d) ∧
      (∀ i, Module.finrank (ZMod p) (Module.End (MonoidAlgebra (ZMod p) G) (S i)) = f) ∧
      (∀ i, IsField (Module.End (MonoidAlgebra (ZMod p) G) (S i))) ∧
      (∀ i j, Nonempty (Module.End (MonoidAlgebra (ZMod p) G) (S i) ≃ₐ[ZMod p]
        Module.End (MonoidAlgebra (ZMod p) G) (S j))) ∧
      m ^ 2 * Module.finrank ℚ K = Module.finrank ℚ D ∧
      r * f = Module.finrank ℚ K ∧
      n = r * m * d ∧
      (m * f) ∣ d ∧
      d * Module.finrank ℚ D = f * m * n ∧
      Nonempty (Module.End (MonoidAlgebra (ZMod p) G) Vp ≃ₐ[ZMod p]
        ((i : Fin r) → Matrix (Fin m) (Fin m) (Module.End (MonoidAlgebra (ZMod p) G) (S i)))) ∧
      (∀ i, (Primes i).IsPrime ∧ (Primes i).IsMaximal ∧ (p : OK) ∈ Primes i) ∧
      Function.Injective Primes ∧
      (∀ Q : Ideal OK, Q.IsPrime → (p : OK) ∈ Q → ∃ i, Primes i = Q) ∧
      Ideal.span {(p : OK)} = ∏ i : Fin r, Primes i ∧
      (∀ x : OK, ∃ (a : ℤ) (B : Mat n ℤ), ¬ ((p : ℤ) ∣ a) ∧
        (a : ℚ) • ((P : Mat n ℚ) * endMatrix ℚ ρQ ((x : Subring.center D) : D) * (P⁻¹ : Mat n ℚ)) =
          castMat ℚ B ∧
        (a : ZMod p) • endMatrix (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) (θ x) =
          castMat (ZMod p) B) ∧
      (∀ (i : Fin r) (x : OK) (v : S i), θ x v.1 = (θ_res i x v).1) ∧
      (∀ i, Function.Surjective (θ_res i)) ∧
      (∀ i, RingHom.ker (θ_res i) = Primes i) ∧
      (∀ i, Nonempty ((OK ⧸ Primes i) ≃+* Module.End (MonoidAlgebra (ZMod p) G) (S i))) ∧
      Nonempty ((OK ⧸ Ideal.span {(p : OK)}) ≃+*
        ((i : Fin r) → Module.End (MonoidAlgebra (ZMod p) G) (S i))) := by
  classical
  intro VQ Vp D K OK
  -- Step 1: Transfer simplicity and endomorphism ring from ρQ to intRep ℚ ρZ
  let ρQ' : G →* Mat n ℚ := (castMat ℚ).toMonoidHom.comp ρZ
  let VQ' := (matRep ℚ ρQ').asModule
  have hPinv : ((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ) = (P : Mat n ℚ)⁻¹ :=
    (Matrix.inv_eq_right_inv P.mul_inv).symm
  let isoQ : VQ ≃ₗ[MonoidAlgebra ℚ G] VQ' :=
    { toFun := fun v => (matRep ℚ ρQ').asModuleEquiv.symm
        ((P : Mat n ℚ).mulVec ((matRep ℚ ρQ).asModuleEquiv v))
      invFun := fun v => (matRep ℚ ρQ).asModuleEquiv.symm
        (((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ).mulVec ((matRep ℚ ρQ').asModuleEquiv v))
      map_add' := fun u v => by simp [map_add, mulVec_add]
      map_smul' := fun r v => by
        simp only [RingHom.id_apply]
        have hr : r = ∑ g : G, MonoidAlgebra.single g (r.coeff g) := by
          ext g; rw [MonoidAlgebra.coeff_sum]; simp [MonoidAlgebra.coeff_single]
        rw [hr, Finset.sum_smul, Finset.sum_smul, map_sum, mulVec_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        apply (matRep ℚ ρQ').asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
        change (P : Mat n ℚ).mulVec ((matRep ℚ ρQ).asAlgebraHom (MonoidAlgebra.single g (r.coeff g))
          ((matRep ℚ ρQ).asModuleEquiv v)) =
          (matRep ℚ ρQ').asAlgebraHom (MonoidAlgebra.single g (r.coeff g))
            ((P : Mat n ℚ).mulVec ((matRep ℚ ρQ).asModuleEquiv v))
        rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
        change (P : Mat n ℚ).mulVec (r.coeff g • (ρQ g).mulVec ((matRep ℚ ρQ).asModuleEquiv v)) =
          r.coeff g • (castMat ℚ (ρZ g)).mulVec ((P : Mat n ℚ).mulVec ((matRep ℚ ρQ).asModuleEquiv v))
        rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec]
        congr 1
        have h1 : castMat ℚ (ρZ g) * (P : Mat n ℚ) = (P : Mat n ℚ) * ρQ g := by
          rw [← hP g, ← hPinv, mul_assoc, P.inv_mul, mul_one]
        rw [h1]
      left_inv := fun v => by
        apply (matRep ℚ ρQ).asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mulVec_mulVec,
          P.inv_mul, one_mulVec]
      right_inv := fun v => by
        apply (matRep ℚ ρQ').asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mulVec_mulVec,
          P.mul_inv, one_mulVec] }
  haveI hsimpleQ' : IsSimpleModule (MonoidAlgebra ℚ G) VQ' :=
    IsSimpleModule.congr isoQ.symm
  let D' := Module.End (MonoidAlgebra ℚ G) VQ'
  let E_Q := CommMat ℚ ρQ'
  let eDD' : D ≃ₐ[ℚ] D' :=
    AlgEquiv.ofLinearEquiv
      { toFun := fun f => isoQ.toLinearMap.comp (f.comp isoQ.symm.toLinearMap)
        invFun := fun f => isoQ.symm.toLinearMap.comp (f.comp isoQ.toLinearMap)
        map_add' := fun f g => LinearMap.ext fun x => by
          change isoQ (f (isoQ.symm x) + g (isoQ.symm x)) = isoQ (f (isoQ.symm x)) + isoQ (g (isoQ.symm x))
          exact map_add isoQ _ _
        map_smul' := fun c f => LinearMap.ext fun x => by
          change isoQ (c • f (isoQ.symm x)) = c • isoQ (f (isoQ.symm x))
          exact (isoQ.restrictScalars ℚ).map_smul c _
        left_inv := fun _ => LinearMap.ext fun _ => by simp
        right_inv := fun _ => LinearMap.ext fun _ => by simp }
      (LinearMap.ext fun _ => by simp)
      (fun f g => LinearMap.ext fun x => by
        change isoQ (f (g (isoQ.symm x))) = isoQ (f (isoQ.symm (isoQ (g (isoQ.symm x)))))
        rw [isoQ.symm_apply_apply])
  let eEQ_D' : E_Q ≃ₐ[ℚ] D' := commMatAlgEquivEnd ℚ ρQ'
  let eD_EQ : D ≃ₐ[ℚ] E_Q := eDD'.trans eEQ_D'.symm
  let eK_ZEQ : K ≃ₐ[ℚ] Subalgebra.center ℚ E_Q :=
    AlgEquiv.ofBijective
      { toFun := fun x => ⟨eD_EQ x.1, Subalgebra.mem_center_iff.mpr fun y => by
          have h := (Subalgebra.mem_center_iff.mp x.2) (eD_EQ.symm y)
          have h1 := congrArg eD_EQ h
          simpa using h1⟩
        map_one' := Subtype.ext (map_one eD_EQ)
        map_mul' := fun _ _ => Subtype.ext (map_mul eD_EQ _ _)
        map_zero' := Subtype.ext (map_zero eD_EQ)
        map_add' := fun _ _ => Subtype.ext (map_add eD_EQ _ _)
        commutes' := fun q => Subtype.ext (eD_EQ.commutes q) }
      ⟨fun x y h => Subtype.ext (eD_EQ.injective (congrArg Subtype.val h)),
       fun y => ⟨⟨eD_EQ.symm y.1, Subalgebra.mem_center_iff.mpr fun x => by
          have h := (Subalgebra.mem_center_iff.mp y.2) (eD_EQ x)
          have h1 := congrArg eD_EQ.symm h
          simpa using h1⟩, Subtype.ext (by simp)⟩⟩
  have hfin_D : Module.finrank ℚ D = Module.finrank ℚ E_Q :=
    LinearEquiv.finrank_eq eD_EQ.toLinearEquiv
  have hfin_K : Module.finrank ℚ K = Module.finrank ℚ (Subalgebra.center ℚ E_Q) :=
    LinearEquiv.finrank_eq eK_ZEQ.toLinearEquiv
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    haveI : Subsingleton VQ := (matRep ℚ ρQ).asModuleEquiv.toEquiv.subsingleton
    have hbot : (⊥ : Submodule (MonoidAlgebra ℚ G) VQ) ≠ ⊤ := hsimpleQ.bot_ne_top
    apply hbot
    ext x
    simp [Subsingleton.elim x 0]
  -- Step 2: Semisimple isotypic decomposition of Vp
  let A_Fp := MonoidAlgebra (ZMod p) G
  have hcard_ne : (Nat.card G : ZMod p) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    intro h; exact hp ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
  haveI : NeZero (Nat.card G : ZMod p) := ⟨hcard_ne⟩
  haveI : IsSemisimpleModule A_Fp Vp := MonoidAlgebra.Submodule.instIsSemisimpleModule
  haveI : Module.Finite (ZMod p) Vp :=
    Module.Finite.equiv (intRep (ZMod p) ρZ).asModuleEquiv.symm
  obtain ⟨r, S, e, he_pos, hS_simple, hS_noniso, ⟨isoVp⟩⟩ :=
    semisimple_isotypic_decomp (k := ZMod p) (R := A_Fp) (M := Vp)
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    subst hr0
    haveI : Subsingleton ((i : Fin 0) → Fin (e i) → S i) := inferInstance
    haveI : Subsingleton Vp := isoVp.toEquiv.subsingleton
    haveI : Subsingleton (Fin n → ZMod p) := (intRep (ZMod p) ρZ).asModuleEquiv.symm.toEquiv.subsingleton
    have hneq : (Pi.single ⟨0, hn_pos⟩ (1 : ZMod p) : Fin n → ZMod p) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hn_pos⟩
      simp at this
    exact hneq (Subsingleton.elim _ _)
  let k (i : Fin r) := Module.End A_Fp (S i)
  letI : ∀ i, DecidableEq (k i) := fun _ => Classical.decEq _
  letI : ∀ i, DivisionRing (k i) := fun i =>
    @Module.End.instDivisionRing A_Fp _ (S i) _ _ (Classical.decEq _) (hS_simple i)
  haveI : ∀ i, Module.Finite (ZMod p) (S i) := fun i =>
    Module.Finite.of_injective ((S i).subtype.restrictScalars (ZMod p)) (Submodule.subtype_injective _)
  haveI : ∀ i, Finite (k i) := fun i => by
    let emb : k i →ₗ[ZMod p] Module.End (ZMod p) (S i) :=
      { toFun := fun f => f.restrictScalars (ZMod p)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun f g h =>
      LinearMap.ext fun x => congrArg (fun φ : Module.End (ZMod p) (S i) => φ x) h
    haveI : Module.Finite (ZMod p) (k i) := Module.Finite.of_injective emb hinj
    exact Module.finite_of_finite (ZMod p)
  letI : ∀ i, Fintype (k i) := fun i => Fintype.ofFinite (k i)
  letI instField_k : ∀ i, Field (k i) := fun i => littleWedderburn (k i)
  have hS_fin_pos : ∀ i, 0 < Module.finrank (ZMod p) (S i) := fun i => by
    haveI : Nontrivial (S i) := by
      have hne : (⊥ : Submodule A_Fp (S i)) ≠ ⊤ := (hS_simple i).bot_ne_top
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      apply hne; ext x; simp [Subsingleton.elim x 0]
    exact Module.finrank_pos
  have hk_fin_pos : ∀ i, 0 < Module.finrank (ZMod p) (k i) := fun i => by
    haveI : Module.Finite (ZMod p) (k i) :=
      Module.Finite.of_surjective (Fintype.linearCombination (ZMod p) (id : k i → k i))
        (fun x => ⟨Pi.single x 1, by simp [Fintype.linearCombination_apply]⟩)
    exact Module.finrank_pos
  let eEnd_iso : Module.End A_Fp Vp ≃ₐ[ZMod p] Module.End A_Fp ((i : Fin r) → Fin (e i) → S i) :=
    AlgEquiv.ofLinearEquiv
      { toFun := fun f => isoVp.toLinearMap.comp (f.comp isoVp.symm.toLinearMap)
        invFun := fun f => isoVp.symm.toLinearMap.comp (f.comp isoVp.toLinearMap)
        map_add' := fun f g => LinearMap.ext fun x => by
          change isoVp (f (isoVp.symm x) + g (isoVp.symm x)) = isoVp (f (isoVp.symm x)) + isoVp (g (isoVp.symm x))
          exact map_add isoVp _ _
        map_smul' := fun c f => LinearMap.ext fun x => by
          change isoVp (c • f (isoVp.symm x)) = c • isoVp (f (isoVp.symm x))
          exact (isoVp.restrictScalars (ZMod p)).map_smul c _
        left_inv := fun _ => LinearMap.ext fun _ => by simp
        right_inv := fun _ => LinearMap.ext fun _ => by simp }
      (LinearMap.ext fun _ => by simp)
      (fun f g => LinearMap.ext fun x => by
        change isoVp (f (g (isoVp.symm x))) = isoVp (f (isoVp.symm (isoVp (g (isoVp.symm x)))))
        rw [isoVp.symm_apply_apply])
  let eEndVp : Module.End A_Fp Vp ≃ₐ[ZMod p] ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (k i)) :=
    eEnd_iso.trans (endAlgEquivPiMatrix hS_simple hS_noniso e)
  let eMatFp : CommMat (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) ≃ₐ[ZMod p]
      ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (k i)) :=
    (commMatAlgEquivEnd (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ)).trans eEndVp
  -- Step 3: Lift to ℚ_[p]
  let E_Qp := CommMat ℚ_[p] ((castMat ℚ_[p]).toMonoidHom.comp ρZ)
  obtain ⟨cZ, hcZ_id, hcZ_comm, hcZ_mod, T, instF, instA, eQp, hcZ_map, hF_finrank,
      hF_mul, hF_smul, hint_T, hbasis_T, hred_scalar⟩ :=
    padic_lift_block_structure hp ρZ e he_pos k eMatFp
  letI : ∀ i, Field (PadicBlockField (T i)) := instF
  letI : ∀ i, Algebra ℚ_[p] (PadicBlockField (T i)) := instA
  let F (i : Fin r) := PadicBlockField (T i)
  haveI : ∀ i, Module.Finite ℚ_[p] (F i) := fun i =>
    Module.finite_of_finrank_pos (by rw [hF_finrank i]; exact hk_fin_pos i)
  -- Step 4: Identify center ℚ_[p] E_Qp ≃ₐ Π i, F i and ℚ_[p] ⊗[ℚ] CenterWrap D' ≃ₐ Π i, F i
  let eZ_mat : Subalgebra.center ℚ_[p] E_Qp ≃ₐ[ℚ_[p]]
      Subalgebra.center ℚ_[p] ((i : Fin r) → Matrix (Fin (e i)) (Fin (e i)) (F i)) :=
    AlgEquiv.ofBijective
        { toFun := fun x => ⟨eQp x.1, Subalgebra.mem_center_iff.mpr fun y => by
            have h := (Subalgebra.mem_center_iff.mp x.2) (eQp.symm y)
            have h1 := congrArg eQp h
            rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at h1
            exact h1⟩
          map_one' := Subtype.ext (map_one eQp)
          map_mul' := fun _ _ => Subtype.ext (map_mul eQp _ _)
          map_zero' := Subtype.ext (map_zero eQp)
          map_add' := fun _ _ => Subtype.ext (map_add eQp _ _)
          commutes' := fun q => Subtype.ext (eQp.commutes q) }
        ⟨fun x y h => Subtype.ext (eQp.injective (congrArg Subtype.val h)),
         fun y => ⟨⟨eQp.symm y.1, Subalgebra.mem_center_iff.mpr fun x => by
            have h := (Subalgebra.mem_center_iff.mp y.2) (eQp x)
            have h1 := congrArg eQp.symm h
            rw [map_mul, map_mul, AlgEquiv.symm_apply_apply] at h1
            exact h1⟩, Subtype.ext (AlgEquiv.apply_symm_apply eQp y.1)⟩⟩
  let eZQp : Subalgebra.center ℚ_[p] E_Qp ≃ₐ[ℚ_[p]] ((i : Fin r) → F i) :=
    eZ_mat.trans (centerPiMatrixAlgEquiv e he_pos F)
  obtain ⟨hfin_EQp, hspan_EQp, hcent_base⟩ := commMat_and_center_baseChange (p := p) ρZ
  let emb : E_Q →ₐ[ℚ] E_Qp :=
    { toFun := fun A => ⟨(Rat.castHom ℚ_[p]).mapMatrix A.1, fun g => by
        have hA : castMat ℚ (ρZ g) * A.1 = A.1 * castMat ℚ (ρZ g) := A.2 g
        have h := congrArg (Rat.castHom ℚ_[p]).mapMatrix hA
        have hc : (Rat.castHom ℚ_[p]).mapMatrix (castMat ℚ (ρZ g)) = castMat ℚ_[p] (ρZ g) := by
          ext a b; simp [castMat]
        change castMat ℚ_[p] (ρZ g) * _ = _ * castMat ℚ_[p] (ρZ g)
        simpa only [map_mul, hc] using h⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun q => Subtype.ext (by
        ext a b
        change (Rat.castHom ℚ_[p]) ((algebraMap ℚ (Mat n ℚ) q) a b) =
          (algebraMap ℚ_[p] (Mat n ℚ_[p]) (algebraMap ℚ ℚ_[p] q)) a b
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs <;> simp) }
  letI : DecidableEq D' := Classical.decEq D'
  letI : DivisionRing D' :=
    @Module.End.instDivisionRing (MonoidAlgebra ℚ G) _ VQ' _ _ (Classical.decEq _) hsimpleQ'
  let KD' := CenterWrap D'
  haveI hGal : IsGalois ℚ KD' := center_isGalois_of_simple_rep ρQ' hsimpleQ'
  haveI : Module.Finite ℚ VQ' := Module.Finite.equiv (matRep ℚ ρQ').asModuleEquiv.symm
  haveI : Module.Finite ℚ E_Q :=
    Module.Finite.of_injective
      ({ toFun := fun x : E_Q => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        E_Q →ₗ[ℚ] Mat n ℚ)
      Subtype.val_injective
  haveI : Module.Finite ℚ (Subalgebra.center ℚ E_Q) :=
    Module.Finite.of_injective (Subalgebra.center ℚ E_Q).toSubmodule.subtype Subtype.val_injective
  let eKD'_ZEQ : KD' ≃ₐ[ℚ] Subalgebra.center ℚ E_Q :=
    (CenterWrap.toCenterAlgEquiv (D := D')).trans
      (AlgEquiv.ofBijective
        { toFun := fun x => ⟨eEQ_D'.symm x.1, Subalgebra.mem_center_iff.mpr fun y => by
            have h := (Subalgebra.mem_center_iff.mp x.2) (eEQ_D' y)
            have h1 := congrArg eEQ_D'.symm h
            simpa using h1⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          commutes' := fun q => Subtype.ext (eEQ_D'.symm.commutes q) }
        ⟨fun x y h => Subtype.ext (eEQ_D'.symm.injective (congrArg Subtype.val h)),
         fun y => ⟨⟨eEQ_D' y.1, Subalgebra.mem_center_iff.mpr fun x => by
            have h := (Subalgebra.mem_center_iff.mp y.2) (eEQ_D'.symm x)
            have h1 := congrArg eEQ_D' h
            simpa using h1⟩, Subtype.ext (by simp)⟩⟩)
  haveI : FiniteDimensional ℚ KD' := Module.Finite.equiv eKD'_ZEQ.symm.toLinearEquiv
  haveI : Module.Free ℚ (Subalgebra.center ℚ E_Q) := Module.Free.of_equiv eKD'_ZEQ.toLinearEquiv
  let bZEQ : Module.Basis (Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q))) ℚ
      (Subalgebra.center ℚ E_Q) := Module.finBasis ℚ (Subalgebra.center ℚ E_Q)
  obtain ⟨hmem_bZ, hvZ_li, hvZ_sp⟩ := hcent_base bZEQ
  have hmem_cent_all : ∀ x : Subalgebra.center ℚ E_Q, emb x.1 ∈ Subalgebra.center ℚ_[p] E_Qp := by
    intro x
    have hx : x = ∑ j, bZEQ.repr x j • bZEQ j := (bZEQ.sum_repr x).symm
    have hx1 : emb x.1 = ∑ j, (algebraMap ℚ ℚ_[p] (bZEQ.repr x j)) • emb (bZEQ j).1 := by
      have h1 : x.1 = ∑ j, bZEQ.repr x j • (bZEQ j).1 := by
        have h := congrArg Subtype.val hx
        rw [AddSubmonoidClass.coe_finsetSum] at h
        exact h
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, emb.commutes, Algebra.smul_def]
      congr 1
    rw [hx1]
    exact Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.smul_mem _ (hmem_bZ j) _
  let embZ : Subalgebra.center ℚ E_Q →ₐ[ℚ] Subalgebra.center ℚ_[p] E_Qp :=
    { toFun := fun x => ⟨emb x.1, hmem_cent_all x⟩
      map_one' := Subtype.ext (map_one emb)
      map_mul' := fun _ _ => Subtype.ext (map_mul emb _ _)
      map_zero' := Subtype.ext (map_zero emb)
      map_add' := fun _ _ => Subtype.ext (map_add emb _ _)
      commutes' := fun q => Subtype.ext (emb.commutes q) }
  let φZ : KD' →ₐ[ℚ] Subalgebra.center ℚ_[p] E_Qp := embZ.comp eKD'_ZEQ.toAlgHom
  let ψQ : (ℚ_[p] ⊗[ℚ] KD') →ₐ[ℚ] Subalgebra.center ℚ_[p] E_Qp :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ_[p] (Subalgebra.center ℚ_[p] E_Qp) |>.restrictScalars ℚ)
      φZ (fun _ _ => Commute.all _ _)
  let ψ : (ℚ_[p] ⊗[ℚ] KD') →ₐ[ℚ_[p]] Subalgebra.center ℚ_[p] E_Qp :=
    { toRingHom := ψQ.toRingHom
      commutes' := fun q => by
        change ψQ (q ⊗ₜ[ℚ] (1 : KD')) = algebraMap ℚ_[p] (Subalgebra.center ℚ_[p] E_Qp) q
        dsimp only [ψQ]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  let bKD' : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)) → KD' :=
    fun j => eKD'_ZEQ.symm (bZEQ j)
  have hspan_tensor : ∀ t : ℚ_[p] ⊗[ℚ] KD',
      ∃ c : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)) → ℚ_[p],
        t = ∑ j, c j • ((1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j) := by
    intro t
    refine TensorProduct.induction_on t ⟨0, by simp⟩ (fun q x => ?_) ?_
    · have hx : x = ∑ j, bZEQ.repr (eKD'_ZEQ x) j • bKD' j := by
        apply eKD'_ZEQ.injective
        rw [map_sum]
        simpa [bKD', map_smul] using (bZEQ.sum_repr (eKD'_ZEQ x)).symm
      refine ⟨fun j => q * algebraMap ℚ ℚ_[p] (bZEQ.repr (eKD'_ZEQ x) j), ?_⟩
      conv_lhs => rw [hx, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm _ q]
      dsimp only
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    · rintro u v ⟨cu, rfl⟩ ⟨cv, rfl⟩
      exact ⟨fun j => cu j + cv j, by simp only [add_smul, Finset.sum_add_distrib]⟩
  have hψ_basis : ∀ j, ψ ((1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j) = ⟨emb (bZEQ j).1, hmem_bZ j⟩ := fun j => by
    apply Subtype.ext
    change (ψQ ((1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j)).1 = emb (bZEQ j).1
    dsimp only [ψQ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    simp [φZ, embZ, bKD']
  have hψ_lin_inj : ∀ c1 c2 : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)) → ℚ_[p],
      ψ (∑ j, c1 j • ((1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j)) = ψ (∑ j, c2 j • ((1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j)) →
      c1 = c2 := by
    intro c1 c2 h
    have hl : ∀ c : Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)) → ℚ_[p],
        Finsupp.linearCombination ℚ_[p]
          (fun j => (⟨emb (bZEQ j).1, hmem_bZ j⟩ : Subalgebra.center ℚ_[p] E_Qp))
          (Finsupp.equivFunOnFinite.symm c) = ψ (∑ j, c j • ((1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j)) := fun c => by
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ_[p] (⟨emb (bZEQ j).1, hmem_bZ j⟩ : Subalgebra.center ℚ_[p] E_Qp))]
      simp only [← hψ_basis, ← map_smul, ← map_sum]
      congr 1
    have heq : Finsupp.equivFunOnFinite.symm c1 = Finsupp.equivFunOnFinite.symm c2 :=
      hvZ_li ((hl c1).trans (h.trans (hl c2).symm))
    funext j
    have hj := congrArg (fun f : Fin _ →₀ ℚ_[p] => f j) heq
    simpa using hj
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro t1 t2 h
      obtain ⟨c1, rfl⟩ := hspan_tensor t1
      obtain ⟨c2, rfl⟩ := hspan_tensor t2
      rw [hψ_lin_inj c1 c2 h]
    · intro y
      have hy : y ∈ Submodule.span ℚ_[p] (Set.range fun j =>
          (⟨emb (bZEQ j).1, hmem_bZ j⟩ : Subalgebra.center ℚ_[p] E_Qp)) := by
        rw [hvZ_sp]; trivial
      refine Submodule.span_induction ?_ ⟨0, map_zero ψ⟩
        (fun u v _ _ ⟨tu, htu⟩ ⟨tv, htv⟩ => ⟨tu + tv, by rw [map_add, htu, htv]⟩)
        (fun q u _ ⟨tu, htu⟩ => ⟨q • tu, by rw [map_smul, htu]⟩) hy
      rintro _ ⟨j, rfl⟩
      exact ⟨(1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j, hψ_basis j⟩
  let eTensorPi : (ℚ_[p] ⊗[ℚ] KD') ≃ₐ[ℚ_[p]] ((i : Fin r) → F i) :=
    (AlgEquiv.ofBijective ψ hψ_bij).trans eZQp
  -- Step 5: Equal residue field degrees f_i = f and r * f = dim_ℚ K
  have hF_deg_eq : ∀ i j : Fin r, Module.finrank ℚ_[p] (F i) = Module.finrank ℚ_[p] (F j) :=
    finrank_eq_of_isGalois_tensor_pi eTensorPi
  let i₀ : Fin r := ⟨0, hr_pos⟩
  let f : ℕ := Module.finrank (ZMod p) (k i₀)
  have hf_pos : 0 < f := hk_fin_pos i₀
  have hk_deg_eq : ∀ i : Fin r, Module.finrank (ZMod p) (k i) = f := fun i => by
    rw [← hF_finrank i, hF_deg_eq i i₀, hF_finrank i₀]
  have hF_deg_f : ∀ i : Fin r, Module.finrank ℚ_[p] (F i) = f := fun i => by
    rw [hF_finrank i, hk_deg_eq i]
  have hrf : r * f = Module.finrank ℚ K := by
    let lCoord : (Fin (Module.finrank ℚ (Subalgebra.center ℚ E_Q)) → ℚ_[p]) →ₗ[ℚ_[p]] ((i : Fin r) → F i) :=
      { toFun := fun c => eTensorPi (∑ j, c j • ((1 : ℚ_[p]) ⊗ₜ[ℚ] bKD' j))
        map_add' := fun c1 c2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        map_smul' := fun q c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← map_smul, Finset.smul_sum, mul_smul] }
    have hlCoord_bij : Function.Bijective lCoord := by
      constructor
      · intro c1 c2 h
        exact hψ_lin_inj c1 c2 (eZQp.injective h)
      · intro y
        obtain ⟨t, ht⟩ := eTensorPi.surjective y
        obtain ⟨c, rfl⟩ := hspan_tensor t
        exact ⟨c, ht⟩
    have hfin_pi : Module.finrank ℚ_[p] ((i : Fin r) → F i) = r * f := by
      rw [Module.finrank_pi_fintype]
      simp [hF_deg_f]
    have hfin_eq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective lCoord hlCoord_bij)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfin_pi] at hfin_eq
    rw [hfin_K, ← hfin_eq]
  -- Step 6: Equal multiplicities e i = m and m^2 * dim_ℚ K = dim_ℚ D
  -- Give E_Q a KD'-module structure via eKD'_ZEQ
  let modKD'_EQ : Module KD' E_Q :=
    { smul := fun z x => (eKD'_ZEQ z).1 * x
      one_smul := fun x => by change (eKD'_ZEQ 1).1 * x = x; rw [map_one]; exact one_mul x
      mul_smul := fun a b x => by
        change (eKD'_ZEQ (a * b)).1 * x = (eKD'_ZEQ a).1 * ((eKD'_ZEQ b).1 * x)
        rw [map_mul]; exact mul_assoc _ _ _
      smul_zero := fun a => mul_zero _
      smul_add := fun a x y => mul_add _ _ _
      add_smul := fun a b x => by
        change (eKD'_ZEQ (a + b)).1 * x = _
        rw [map_add]; exact add_mul _ _ _
      zero_smul := fun x => by
        change (eKD'_ZEQ 0).1 * x = 0
        rw [map_zero]; exact zero_mul _ }
  let : Module KD' E_Q := modKD'_EQ
  have : IsScalarTower ℚ KD' E_Q :=
    ⟨fun q z x => by
      change (eKD'_ZEQ (q • z)).1 * x = q • ((eKD'_ZEQ z).1 * x)
      rw [map_smul]; exact smul_mul_assoc q _ _⟩
  have : Module.Finite KD' E_Q := Module.Finite.of_restrictScalars_finite ℚ KD' E_Q
  let s := Module.finrank KD' E_Q
  let bD : Module.Basis (Fin s) KD' E_Q := Module.finBasis KD' E_Q
  have hdim_EQ_s : Module.finrank ℚ K * s = Module.finrank ℚ E_Q := by
    have h1 := Module.finrank_mul_finrank ℚ KD' E_Q
    have h2 : Module.finrank ℚ KD' = Module.finrank ℚ K := by
      rw [hfin_K]; exact LinearEquiv.finrank_eq eKD'_ZEQ.toLinearEquiv
    rw [← h2]; exact h1
  let φ_i (i : Fin r) : KD' →+* F i :=
    (Pi.evalRingHom F i).comp (eZQp.toRingHom.comp φZ.toRingHom)
  have heQp_center : ∀ (i : Fin r) (z : KD'),
      eQp (emb (eKD'_ZEQ z).1) i = Matrix.scalar (Fin (e i)) (φ_i i z) := by
    intro i z
    let yZ : Subalgebra.center ℚ_[p] E_Qp := φZ z
    let M_sc : (j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (F j) :=
      fun j => Matrix.scalar (Fin (e j)) (eZQp yZ j)
    have hM_cent : M_sc ∈ Subalgebra.center ℚ_[p] ((j : Fin r) → Matrix (Fin (e j)) (Fin (e j)) (F j)) := by
      rw [Subalgebra.mem_center_iff]
      intro N; funext j; ext a b
      simp [M_sc, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have heq_cent : eZ_mat yZ = ⟨M_sc, hM_cent⟩ := by
      apply (centerPiMatrixAlgEquiv e he_pos F).injective
      funext j
      change eZQp yZ j = (M_sc j) ⟨0, he_pos j⟩ ⟨0, he_pos j⟩
      simp [M_sc, Matrix.scalar_apply]
    exact congrArg (fun u => u.1 i) heq_cent
  have he_sq_le : ∀ i : Fin r, e i * e i ≤ s := by
    intro i
    let B := Matrix (Fin (e i)) (Fin (e i)) (F i)
    let v : Fin s → B := fun t => eQp (emb (bD t)) i
    have hv_span : Submodule.span (F i) (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro M _
      let X : E_Qp := eQp.symm (Pi.single i M)
      let bEQ0 : Module.Basis (Fin (Module.finrank ℚ E_Q)) ℚ E_Q := Module.finBasis ℚ E_Q
      have hX_sp : X ∈ Submodule.span ℚ_[p] (Set.range fun j => emb (bEQ0 j)) := by
        rw [hspan_EQp bEQ0]; trivial
      have hX_img : ∀ Y ∈ Submodule.span ℚ_[p] (Set.range fun j => emb (bEQ0 j)),
          eQp Y i ∈ Submodule.span (F i) (Set.range v) := by
        intro Y hY
        refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun u w _ _ hu hw => by rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ hu hw)
          (fun q u _ hu => by
            rw [map_smul, Pi.smul_apply]
            have hsm : q • eQp u i = algebraMap ℚ_[p] (F i) q • eQp u i := by
              ext a b; simp [F, Algebra.smul_def]
            rw [hsm]; exact Submodule.smul_mem _ _ hu) hY
        rintro _ ⟨j, rfl⟩
        have hb : bEQ0 j = ∑ t : Fin s, bD.repr (bEQ0 j) t • bD t := (bD.sum_repr _).symm
        have heq : eQp (emb (bEQ0 j)) i = ∑ t : Fin s, φ_i i (bD.repr (bEQ0 j) t) • v t := by
          conv_lhs => rw [hb]
          rw [map_sum, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          change eQp (emb ((eKD'_ZEQ (bD.repr (bEQ0 j) t)).1 * bD t)) i = _
          rw [map_mul, map_mul, Pi.mul_apply, heQp_center i, Matrix.scalar_apply]
          ext a b
          rw [Matrix.diagonal_mul]
          rfl
        rw [heq]
        exact Submodule.sum_mem _ fun t _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      have hM := hX_img X hX_sp
      dsimp only [X] at hM
      rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same] at hM
      exact hM
    have hsurj : Function.Surjective (Fintype.linearCombination (F i) v) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv_span]
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_matrix_sq] at hle
    exact hle
  have hsum_e_sq : ∑ i : Fin r, e i * e i * f = ∑ _i : Fin r, s * f := by
    have h1 : Module.finrank ℚ_[p] E_Qp = ∑ i : Fin r, e i * e i * f := by
      rw [LinearEquiv.finrank_eq eQp.toLinearEquiv, Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul := Module.finrank_mul_finrank ℚ_[p] (F i) (Matrix (Fin (e i)) (Fin (e i)) (F i))
      rw [hF_deg_f i, finrank_matrix_sq] at hmul
      rw [← hmul, mul_comm]
    have h2 : ∑ _i : Fin r, s * f = Module.finrank ℚ_[p] E_Qp := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfin_EQp, ← hdim_EQ_s,
        ← hrf]
      ring
    rw [← h1, h2]
  have he_sq_eq : ∀ i : Fin r, e i * e i = s := by
    intro i
    have hle_all : ∀ j ∈ Finset.univ, e j * e j * f ≤ s * f :=
      fun j _ => Nat.mul_le_mul_right f (he_sq_le j)
    have heq_f : e i * e i * f = s * f :=
      (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_e_sq i (Finset.mem_univ i)
    exact Nat.eq_of_mul_eq_mul_right hf_pos heq_f
  let m : ℕ := e i₀
  have hm_pos : 0 < m := he_pos i₀
  have he_eq_m : ∀ i : Fin r, e i = m := fun i => by
    have hsq : e i * e i = m * m := (he_sq_eq i).trans (he_sq_eq i₀).symm
    nlinarith
  have hm_sq_K : m ^ 2 * Module.finrank ℚ K = Module.finrank ℚ D := by
    rw [hfin_D, ← hdim_EQ_s, ← he_sq_eq i₀]
    ring
  -- Step 7: Equal dimensions finrank (ZMod p) (S i) = d, n = r * m * d, (m * f) ∣ d, d * dim D = f * m * n
  let modKD'_vec : Module KD' (Fin n → ℚ) :=
    { smul := fun z v => (eKD'_ZEQ z).1.1.mulVec v
      one_smul := fun v => by change (eKD'_ZEQ 1).1.1.mulVec v = v; rw [map_one]; exact one_mulVec v
      mul_smul := fun a b v => by
        change (eKD'_ZEQ (a * b)).1.1.mulVec v = _
        rw [map_mul]; exact (mulVec_mulVec _ _ _).symm
      smul_zero := fun _ => mulVec_zero _
      smul_add := fun _ _ _ => mulVec_add _ _ _
      add_smul := fun a b v => by
        change (eKD'_ZEQ (a + b)).1.1.mulVec v = _
        rw [map_add]; exact add_mulVec _ _ _
      zero_smul := fun v => by
        change (eKD'_ZEQ 0).1.1.mulVec v = 0
        rw [map_zero]; exact zero_mulVec _ }
  let : Module KD' (Fin n → ℚ) := modKD'_vec
  have : IsScalarTower ℚ KD' (Fin n → ℚ) :=
    ⟨fun q z v => by
      change (eKD'_ZEQ (q • z)).1.1.mulVec v = q • (eKD'_ZEQ z).1.1.mulVec v
      rw [map_smul]; exact smul_mulVec q _ _⟩
  have : Module.Finite KD' (Fin n → ℚ) := Module.Finite.of_restrictScalars_finite ℚ KD' (Fin n → ℚ)
  let q := Module.finrank KD' (Fin n → ℚ)
  let bV : Module.Basis (Fin q) KD' (Fin n → ℚ) := Module.finBasis KD' (Fin n → ℚ)
  have hdim_n_q : Module.finrank ℚ K * q = n := by
    have h1 := Module.finrank_mul_finrank ℚ KD' (Fin n → ℚ)
    have h2 : Module.finrank ℚ KD' = Module.finrank ℚ K := by
      rw [hfin_K]; exact LinearEquiv.finrank_eq eKD'_ZEQ.toLinearEquiv
    rw [h2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact h1
  have hmd_le : ∀ i : Fin r, m * Module.finrank (ZMod p) (S i) ≤ f * q := by
    intro i
    let cQp : Mat n ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix (cZ i)
    let cQpE : E_Qp := ⟨cQp, fun g => by
      have h := congrArg PadicInt.Coe.ringHom.mapMatrix (hcZ_comm i g)
      have hc : PadicInt.Coe.ringHom.mapMatrix (castMat ℤ_[p] (ρZ g)) = castMat ℚ_[p] (ρZ g) := by
        ext a b; simp [castMat]
      rw [map_mul, map_mul, hc] at h
      exact h⟩
    have hcQp_id : cQp * cQp = cQp := by rw [← map_mul, hcZ_id i]
    -- Rank of cQp equals rank of toZModMat (cZ i) equals m * dim (S i)
    have hrank_eq := idempotent_finrank_padic_eq_zmod (cZ i) (hcZ_id i)
    have hrank_mod : Module.finrank (ZMod p) (LinearMap.range (toZModMat (cZ i)).mulVecLin) =
        m * Module.finrank (ZMod p) (S i) := by
      let eqvVp : Vp ≃ₗ[ZMod p] (Fin n → ZMod p) := (intRep (ZMod p) ρZ).asModuleEquiv
      let isoZ : Vp ≃ₗ[ZMod p] ((j : Fin r) → Fin (e j) → S j) := isoVp.restrictScalars (ZMod p)
      let proj_i : Module.End (ZMod p) ((j : Fin r) → Fin (e j) → S j) :=
        { toFun := fun g => Pi.single i (g i)
          map_add' := fun g1 g2 => by
            funext j; by_cases h : j = i
            · subst h; simp
            · simp [Pi.single_eq_of_ne h]
          map_smul' := fun c g => by
            funext j; by_cases h : j = i
            · subst h; simp
            · simp [Pi.single_eq_of_ne h] }
      have hmat_proj : ∀ v : Fin n → ZMod p,
          isoZ (eqvVp.symm ((toZModMat (cZ i)).mulVec v)) = proj_i (isoZ (eqvVp.symm v)) := by
        intro v
        let fMat : CommMat (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) :=
          eMatFp.symm (Pi.single i 1)
        have hf1 : toZModMat (cZ i) = fMat.1 := hcZ_mod i
        let ePi := endAlgEquivPiMatrix (k := ZMod p) hS_simple hS_noniso e
        let fEnd : Module.End A_Fp ((j : Fin r) → Fin (e j) → S j) :=
          ePi.symm (Pi.single i 1)
        have hf2 : ∀ w : Vp, isoVp (((commMatAlgEquivEnd (ZMod p) _ fMat)) w) = fEnd (isoVp w) := fun w => by
          have h := AlgEquiv.apply_symm_apply eMatFp (Pi.single i 1)
          have h1 : eEnd_iso (commMatAlgEquivEnd (ZMod p) _ fMat) = fEnd := by
            apply ePi.injective
            rw [AlgEquiv.apply_symm_apply]; exact h
          have h2 := congrArg (fun φ : Module.End A_Fp _ => φ (isoVp w)) h1
          change isoVp (((commMatAlgEquivEnd (ZMod p) _ fMat)) (isoVp.symm (isoVp w))) = fEnd (isoVp w) at h2
          rwa [isoVp.symm_apply_apply] at h2
        have hf3 : ∀ g : (j : Fin r) → Fin (e j) → S j, fEnd g = proj_i g := fun g => by
          have h := congrArg (fun M => M) (ePi.apply_symm_apply (Pi.single i 1))
          -- Verify on each coordinate j, a
          have hdecomp : g = ∑ j : Fin r, ∑ a : Fin (e j), Pi.single j (Pi.single a (g j a)) := by
            funext j a
            rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
            · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
              · simp
              · intro b _ hba
                rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hba)]
              · intro h'; exact (h' (Finset.mem_univ _)).elim
            · intro j' _ hj'
              rw [Finset.sum_apply, Finset.sum_apply]
              exact Finset.sum_eq_zero fun b _ => by rw [Pi.single_eq_of_ne (Ne.symm hj')]; rfl
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          have hcoord : ∀ (j : Fin r) (a : Fin (e j)) (x : S j),
              fEnd (Pi.single j (Pi.single a x)) = proj_i (Pi.single j (Pi.single a x)) := by
            intro j a x
            funext j' a'
            have hmat_entry : ∀ (u : Fin r) (b c : Fin (e u)) (y : S u),
                (fEnd (Pi.single u (Pi.single c y))) u b =
                  ((ePi fEnd) u b c) y := fun _ _ _ _ => rfl
            by_cases hj'j : j' = j
            · subst hj'j
              rw [hmat_entry j' a' a x, h]
              by_cases hji : j' = i
              · subst hji
                rw [Pi.single_eq_same, Matrix.one_apply]
                change (if a' = a then (1 : Module.End A_Fp (S j')) else 0) x =
                  (Pi.single j' ((Pi.single j' (Pi.single a x) : (u : Fin r) → Fin (e u) → S u) j') :
                    (u : Fin r) → Fin (e u) → S u) j' a'
                rw [Pi.single_eq_same, Pi.single_eq_same]
                by_cases ha'a : a' = a
                · subst ha'a; simp
                · simp [ha'a]
              · rw [Pi.single_eq_of_ne hji, Matrix.zero_apply]
                change (0 : Module.End A_Fp (S j')) x =
                  (Pi.single i ((Pi.single j' (Pi.single a x) : (u : Fin r) → Fin (e u) → S u) i) :
                    (u : Fin r) → Fin (e u) → S u) j' a'
                rw [Pi.single_eq_of_ne hji]; rfl
            · -- Different blocks: Hom(S j, S j') = 0
              have hhom : ∀ y : S j, (fEnd (Pi.single j (Pi.single a y))) j' a' = 0 := by
                let φ : S j →ₗ[A_Fp] S j' :=
                  { toFun := fun y => (fEnd (Pi.single j (Pi.single a y))) j' a'
                    map_add' := fun y1 y2 => by
                      have hadd : (Pi.single j (Pi.single a (y1 + y2)) : (u : Fin r) → Fin (e u) → S u) =
                          Pi.single j (Pi.single a y1) + Pi.single j (Pi.single a y2) := by
                        funext u b; by_cases hu : u = j
                        · subst hu; rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same,
                            Pi.single_eq_same, Pi.single_add]
                        · simp [Pi.single_eq_of_ne hu]
                      rw [hadd, map_add]; rfl
                    map_smul' := fun c y => by
                      have hsm : (Pi.single j (Pi.single a (c • y)) : (u : Fin r) → Fin (e u) → S u) =
                          c • Pi.single j (Pi.single a y) := by
                        funext u b; by_cases hu : u = j
                        · subst hu; rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same,
                            Pi.single_smul]
                        · simp [Pi.single_eq_of_ne hu]
                      rw [hsm, map_smul]; rfl }
                have h0 : φ = 0 := by
                  by_contra hne
                  have hinj : Function.Injective φ := by
                    have hker : LinearMap.ker φ = ⊥ := by
                      rcases (hS_simple j).eq_bot_or_eq_top (LinearMap.ker φ) with h | h
                      · exact h
                      · exfalso; apply hne; apply LinearMap.ext; intro x
                        have hx : x ∈ LinearMap.ker φ := by rw [h]; trivial
                        exact hx
                    intro x y hxy
                    have hsub : x - y + y = x := Subtype.ext (sub_add_cancel x.1 y.1)
                    have hmem : x - y ∈ LinearMap.ker φ := by
                      change φ (x - y) = 0
                      have h1 : (φ (x - y)).1 + (φ y).1 = (φ x).1 := by
                        have h0 := congrArg φ hsub
                        rw [map_add] at h0
                        exact congrArg Subtype.val h0
                      rw [hxy] at h1
                      exact Subtype.ext (add_right_cancel (h1.trans (zero_add (φ y).1).symm))
                    rw [hker, Submodule.mem_bot] at hmem
                    exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hmem))
                  have hsurj : Function.Surjective φ := by
                    have hrng : LinearMap.range φ = ⊤ := by
                      rcases (hS_simple j').eq_bot_or_eq_top (LinearMap.range φ) with h | h
                      · exfalso; apply hne; apply LinearMap.ext; intro x
                        have hx : φ x ∈ LinearMap.range φ := ⟨x, rfl⟩
                        rw [h, Submodule.mem_bot] at hx
                        exact hx
                      · exact h
                    exact LinearMap.range_eq_top.mp hrng
                  exact (hS_noniso j j' (Ne.symm hj'j)).false (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
                intro y; exact congrArg (fun ψ : S j →ₗ[A_Fp] S j' => ψ y) h0
              rw [hhom x]
              change 0 = (Pi.single i ((Pi.single j (Pi.single a x) : (u : Fin r) → Fin (e u) → S u) i) :
                (u : Fin r) → Fin (e u) → S u) j' a'
              by_cases hj'i : j' = i
              · subst hj'i; rw [Pi.single_eq_same, Pi.single_eq_of_ne hj'j]; rfl
              · rw [Pi.single_eq_of_ne hj'i]; rfl
          conv_lhs => rw [hdecomp]
          conv_rhs => rw [hdecomp]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun a _ => hcoord j a (g j a)
        rw [hf1]
        have hcomm_app : eqvVp.symm (fMat.1.mulVec v) = (commMatAlgEquivEnd (ZMod p) _ fMat) (eqvVp.symm v) := by
          apply eqvVp.injective
          rw [LinearEquiv.apply_symm_apply]
          change fMat.1.mulVec v = eqvVp (eqvVp.symm (fMat.1.mulVec (eqvVp (eqvVp.symm v))))
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        rw [hcomm_app]
        exact (hf2 (eqvVp.symm v)).trans (hf3 (isoVp (eqvVp.symm v)))
      -- Range of toZModMat (cZ i) is isomorphic to Fin (e i) -> S i
      let eRng : LinearMap.range (toZModMat (cZ i)).mulVecLin ≃ₗ[ZMod p] (Fin (e i) → S i) :=
        { toFun := fun x => isoZ (eqvVp.symm x.1) i
          invFun := fun g =>
            let v := eqvVp (isoZ.symm (Pi.single i g))
            ⟨v, ⟨v, by
              apply eqvVp.symm.injective
              apply isoZ.injective
              change isoZ (eqvVp.symm ((toZModMat (cZ i)).mulVec v)) = isoZ (eqvVp.symm v)
              rw [hmat_proj v]
              simp [v, proj_i]⟩⟩
          map_add' := fun _ _ => by simp [map_add]
          map_smul' := fun _ _ => by simp [map_smul]
          left_inv := fun ⟨u, ⟨v, hv⟩⟩ => by
            apply Subtype.ext
            apply eqvVp.symm.injective
            apply isoZ.injective
            rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
            change Pi.single i (isoZ (eqvVp.symm u) i) = isoZ (eqvVp.symm u)
            rw [← hv]
            change Pi.single i ((isoZ (eqvVp.symm ((toZModMat (cZ i)).mulVec v))) i) =
              isoZ (eqvVp.symm ((toZModMat (cZ i)).mulVec v))
            rw [hmat_proj v]
            simp [proj_i]
          right_inv := fun g => by
            simp [LinearEquiv.symm_apply_apply] }
      rw [LinearEquiv.finrank_eq eRng, Module.finrank_pi_fintype]
      simp [he_eq_m i]
    -- Give W := range cQp.mulVecLin an F i-module structure
    let W := LinearMap.range cQp.mulVecLin
    let sc (x : F i) : E_Qp := eQp.symm (Pi.single i (Matrix.scalar (Fin (e i)) x))
    have hsc_one : sc 1 = cQpE := by
      apply eQp.injective
      rw [AlgEquiv.apply_symm_apply, hcZ_map i]
      funext j; by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have hsc_mul : ∀ x y : F i, sc (x * y) = sc x * sc y := fun x y => by
      apply eQp.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      funext j; by_cases hji : j = i
      · subst hji; simp [map_mul]
      · simp [Pi.single_eq_of_ne hji]
    have hsc_add : ∀ x y : F i, sc (x + y) = sc x + sc y := fun x y => by
      apply eQp.injective
      rw [map_add, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      funext j; by_cases hji : j = i
      · subst hji; simp [map_add]
      · simp [Pi.single_eq_of_ne hji]
    have hsc_zero : sc 0 = 0 := by
      apply eQp.injective
      rw [map_zero, AlgEquiv.apply_symm_apply]
      funext j; by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have hsc_cQp : ∀ x : F i, cQp * (sc x).1 = (sc x).1 := fun x => by
      have h : cQpE * sc x = sc x := by rw [← hsc_one, ← hsc_mul, one_mul]
      exact congrArg Subtype.val h
    have hsc_alg : ∀ (c : ℚ_[p]), sc (algebraMap ℚ_[p] (F i) c) = c • cQpE := fun c => by
      apply eQp.injective
      rw [map_smul, AlgEquiv.apply_symm_apply, hcZ_map i]
      funext j; by_cases hji : j = i
      · subst hji
        ext a b; simp [F, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Algebra.smul_def]
      · simp [Pi.single_eq_of_ne hji]
    let modF_W : Module (F i) W :=
      { smul := fun x w => ⟨(sc x).1.mulVec w.1, ⟨(sc x).1.mulVec w.1, by
          change cQp.mulVec ((sc x).1.mulVec w.1) = _
          rw [mulVec_mulVec, hsc_cQp x]⟩⟩
        one_smul := fun ⟨u, ⟨v, hv⟩⟩ => Subtype.ext (by
          change (sc 1).1.mulVec u = u
          rw [hsc_one]
          change cQp.mulVec u = u
          rw [← hv]
          change cQp.mulVec (cQp.mulVec v) = cQp.mulVec v
          rw [mulVec_mulVec, hcQp_id])
        mul_smul := fun x y w => Subtype.ext (by
          change (sc (x * y)).1.mulVec w.1 = (sc x).1.mulVec ((sc y).1.mulVec w.1)
          rw [hsc_mul, mulVec_mulVec]; rfl)
        smul_zero := fun x => Subtype.ext (by
          change (sc x).1.mulVec 0 = 0
          exact mulVec_zero _)
        smul_add := fun x u v => Subtype.ext (by
          change (sc x).1.mulVec (u.1 + v.1) = _
          exact mulVec_add _ _ _)
        add_smul := fun x y w => Subtype.ext (by
          change (sc (x + y)).1.mulVec w.1 = _
          rw [hsc_add]; exact add_mulVec _ _ _)
        zero_smul := fun w => Subtype.ext (by
          change (sc 0).1.mulVec w.1 = 0
          rw [hsc_zero]; exact zero_mulVec _) }
    let : Module (F i) W := modF_W
    have : IsScalarTower ℚ_[p] (F i) W :=
      ⟨fun c x w => Subtype.ext (by
        change (sc (c • x)).1.mulVec w.1 = c • (sc x).1.mulVec w.1
        rw [Algebra.smul_def, hsc_mul, hsc_alg]
        change (c • cQp * (sc x).1).mulVec w.1 = _
        rw [Matrix.smul_mul, hsc_cQp x, smul_mulVec])⟩
    have : Module.Finite (F i) W := Module.Finite.of_restrictScalars_finite ℚ_[p] (F i) W
    -- Span W over F i using q vectors from bV
    let wv : Fin q → W := fun t =>
      ⟨cQp.mulVec (fun a => (bV t a : ℚ_[p])), ⟨fun a => (bV t a : ℚ_[p]), rfl⟩⟩
    have hwv_span : Submodule.span (F i) (Set.range wv) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨u, ⟨v, hv⟩⟩ _
      have hv_eq : v = ∑ a : Fin n, v a • Pi.single a (1 : ℚ_[p]) := by
        ext b
        rw [Finset.sum_apply, Finset.sum_eq_single b]
        · simp
        · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hu_eq : (⟨u, ⟨v, hv⟩⟩ : W) =
          ∑ a : Fin n, (algebraMap ℚ_[p] (F i) (v a)) •
            (⟨cQp.mulVec (Pi.single a (1 : ℚ_[p])), ⟨Pi.single a 1, rfl⟩⟩ : W) := by
        apply Subtype.ext
        change u = (∑ a : Fin n, (algebraMap ℚ_[p] (F i) (v a)) •
          (⟨cQp.mulVec (Pi.single a 1), ⟨Pi.single a 1, rfl⟩⟩ : W)).1
        rw [← hv]
        change cQp.mulVec v = (∑ a : Fin n, (algebraMap ℚ_[p] (F i) (v a)) •
          (⟨cQp.mulVec (Pi.single a 1), ⟨Pi.single a 1, rfl⟩⟩ : W)).1
        rw [Submodule.coe_sum]
        conv_lhs => rw [hv_eq, mulVec_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mulVec_smul]
        change v a • cQp.mulVec (Pi.single a 1) =
          (sc (algebraMap ℚ_[p] (F i) (v a))).1.mulVec (cQp.mulVec (Pi.single a 1))
        rw [hsc_alg]
        change v a • cQp.mulVec (Pi.single a 1) = (v a • cQp).mulVec (cQp.mulVec (Pi.single a 1))
        rw [smul_mulVec, mulVec_mulVec, hcQp_id]
      rw [hu_eq]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
      -- Expand Pi.single a (1 : ℚ) in basis bV over KD'
      let ea : Fin n → ℚ := Pi.single a 1
      have hea : ea = ∑ t : Fin q, bV.repr ea t • bV t := (bV.sum_repr ea).symm
      have hea_Qp : (⟨cQp.mulVec (Pi.single a (1 : ℚ_[p])), ⟨Pi.single a 1, rfl⟩⟩ : W) =
          ∑ t : Fin q, φ_i i (bV.repr ea t) • wv t := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        have hvec_eq : (Pi.single a (1 : ℚ_[p]) : Fin n → ℚ_[p]) =
            ∑ t : Fin q, (emb (eKD'_ZEQ (bV.repr ea t)).1).1.mulVec (fun j => (bV t j : ℚ_[p])) := by
          ext j
          have hj := congrArg (Rat.castHom ℚ_[p]) (congrFun hea j)
          have h1 : (Rat.castHom ℚ_[p]) (ea j) = (Pi.single a (1 : ℚ_[p]) : Fin n → ℚ_[p]) j := by
            by_cases hja : j = a
            · subst hja; simp [ea]
            · simp [ea, Pi.single_eq_of_ne hja]
          rw [h1] at hj
          rw [hj, Finset.sum_apply, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          change (Rat.castHom ℚ_[p]) (((eKD'_ZEQ (bV.repr ea t)).1.1.mulVec (bV t)) j) = _
          simp only [Matrix.mulVec, dotProduct, emb, RingHom.mapMatrix_apply,
            map_sum, map_mul]
          rfl
        change cQp.mulVec (Pi.single a (1 : ℚ_[p])) = _
        rw [hvec_eq, mulVec_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hcomm_sc : cQpE * emb (eKD'_ZEQ (bV.repr ea t)).1 =
            sc (φ_i i (bV.repr ea t)) * cQpE := by
          apply eQp.injective
          rw [map_mul, map_mul, hcZ_map i, AlgEquiv.apply_symm_apply]
          funext j
          by_cases hji : j = i
          · subst hji
            simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, mul_one]
            exact heQp_center j (bV.repr ea t)
          · simp [Pi.single_eq_of_ne hji]
        have hcomm_mat : cQp * (emb (eKD'_ZEQ (bV.repr ea t)).1).1 =
            (sc (φ_i i (bV.repr ea t))).1 * cQp := congrArg Subtype.val hcomm_sc
        change cQp.mulVec ((emb (eKD'_ZEQ (bV.repr ea t)).1).1.mulVec (fun j => (bV t j : ℚ_[p]))) =
          (sc (φ_i i (bV.repr ea t))).1.mulVec (cQp.mulVec (fun j => (bV t j : ℚ_[p])))
        rw [mulVec_mulVec, mulVec_mulVec, hcomm_mat]
      rw [hea_Qp]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have hsurj_w : Function.Surjective (Fintype.linearCombination (F i) wv) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hwv_span]
    have hfin_W_le : Module.finrank (F i) W ≤ q := by
      have h := LinearMap.finrank_le_finrank_of_surjective hsurj_w
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have hmul_W := Module.finrank_mul_finrank ℚ_[p] (F i) W
    rw [hF_deg_f i] at hmul_W
    have hW_dim : Module.finrank ℚ_[p] W = m * Module.finrank (ZMod p) (S i) :=
      hrank_eq.trans hrank_mod
    rw [← hW_dim, ← hmul_W]
    exact Nat.mul_le_mul_left f hfin_W_le
  have hsum_md : ∑ i : Fin r, m * Module.finrank (ZMod p) (S i) = ∑ _i : Fin r, f * q := by
    have h1 : ∑ i : Fin r, m * Module.finrank (ZMod p) (S i) = n := by
      have hVp_n : Module.finrank (ZMod p) Vp = n := by
        rw [LinearEquiv.finrank_eq (intRep (ZMod p) ρZ).asModuleEquiv,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      refine Eq.trans ?_ hVp_n
      rw [LinearEquiv.finrank_eq (isoVp.restrictScalars (ZMod p)), Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.finrank_pi_fintype]
      simp [he_eq_m i]
    have h2 : ∑ _i : Fin r, f * q = n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc, hrf,
        hdim_n_q]
    rw [h1, h2]
  have hmd_eq : ∀ i : Fin r, m * Module.finrank (ZMod p) (S i) = f * q := fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hmd_le j)).mp hsum_md i (Finset.mem_univ i)
  let d : ℕ := Module.finrank (ZMod p) (S i₀)
  have hd_pos : 0 < d := hS_fin_pos i₀
  have hS_dim_eq : ∀ i : Fin r, Module.finrank (ZMod p) (S i) = d := fun i =>
    Nat.eq_of_mul_eq_mul_left hm_pos ((hmd_eq i).trans (hmd_eq i₀).symm)
  have hn_rmd : n = r * m * d := by
    have h1 : ∑ i : Fin r, m * Module.finrank (ZMod p) (S i) = n := by
      have h2 : ∑ _i : Fin r, f * q = n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc, hrf,
          hdim_n_q]
      rw [hsum_md, h2]
    rw [← h1]
    simp [hS_dim_eq, mul_assoc]
  -- Divisibility (m * f) ∣ d via Fin n -> ℚ as a vector space over the division ring D'
  let modD'_vec : Module D' (Fin n → ℚ) :=
    { smul := fun φ v => (eEQ_D'.symm φ).1.mulVec v
      one_smul := fun v => by change (eEQ_D'.symm 1).1.mulVec v = v; rw [map_one]; exact one_mulVec v
      mul_smul := fun a b v => by
        change (eEQ_D'.symm (a * b)).1.mulVec v = _
        rw [map_mul]; exact (mulVec_mulVec _ _ _).symm
      smul_zero := fun _ => mulVec_zero _
      smul_add := fun _ _ _ => mulVec_add _ _ _
      add_smul := fun a b v => by
        change (eEQ_D'.symm (a + b)).1.mulVec v = _
        rw [map_add]; exact add_mulVec _ _ _
      zero_smul := fun v => by
        change (eEQ_D'.symm 0).1.mulVec v = 0
        rw [map_zero]; exact zero_mulVec _ }
  let : Module D' (Fin n → ℚ) := modD'_vec
  have : IsScalarTower ℚ D' (Fin n → ℚ) :=
    ⟨fun q φ v => by
      change (eEQ_D'.symm (q • φ)).1.mulVec v = q • (eEQ_D'.symm φ).1.mulVec v
      rw [map_smul]; exact smul_mulVec q _ _⟩
  have : Module.Finite ℚ D' := Module.Finite.equiv eEQ_D'.toLinearEquiv
  have : Module.Finite D' (Fin n → ℚ) := Module.Finite.of_restrictScalars_finite ℚ D' (Fin n → ℚ)
  have hD_dvd_n : Module.finrank ℚ D ∣ n := by
    have h1 := Module.finrank_mul_finrank ℚ D' (Fin n → ℚ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    have h2 : Module.finrank ℚ D = Module.finrank ℚ D' := LinearEquiv.finrank_eq eDD'.toLinearEquiv
    exact ⟨Module.finrank D' (Fin n → ℚ), by rw [h2, h1]⟩
  have hmf_dvd_d : (m * f) ∣ d := by
    rcases hD_dvd_n with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hrm_pos : 0 < r * m := Nat.mul_pos hr_pos hm_pos
    apply Nat.eq_of_mul_eq_mul_left hrm_pos
    calc r * m * d = n := hn_rmd.symm
      _ = Module.finrank ℚ D * a := ha
      _ = (m ^ 2 * Module.finrank ℚ K) * a := by rw [hm_sq_K]
      _ = (m ^ 2 * (r * f)) * a := by rw [← hrf]
      _ = r * m * (m * f * a) := by ring
  have hdD_eq : d * Module.finrank ℚ D = f * m * n := by
    calc d * Module.finrank ℚ D = d * (m ^ 2 * Module.finrank ℚ K) := by rw [hm_sq_K]
      _ = d * (m ^ 2 * (r * f)) := by rw [← hrf]
      _ = f * m * (r * m * d) := by ring
      _ = f * m * n := by rw [← hn_rmd]
  -- Step 8: Replace e i by m in the decomposition and endomorphism algebra isomorphism
  let finEq (i : Fin r) : Fin (e i) ≃ Fin m := finCongr (he_eq_m i)
  let isoVp_m : Vp ≃ₗ[A_Fp] ((i : Fin r) → Fin m → S i) :=
    isoVp.trans
      { toFun := fun g i a => g i ((finEq i).symm a)
        invFun := fun g i a => g i (finEq i a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun g => by funext i a; simp
        right_inv := fun g => by funext i a; simp }
  let eEnd_m : Module.End A_Fp Vp ≃ₐ[ZMod p] ((i : Fin r) → Matrix (Fin m) (Fin m) (k i)) :=
    eEndVp.trans
      (AlgEquiv.piCongrRight fun i => Matrix.reindexAlgEquiv (ZMod p) (k i) (finEq i))
  have hk_iso : ∀ i j : Fin r, Nonempty (k i ≃ₐ[ZMod p] k j) := fun i j => by
    have hcard_i : Fintype.card (k i) = p ^ f := by
      rw [← Nat.card_eq_fintype_card, ← FiniteField.pow_finrank_eq_natCard p (k i), hk_deg_eq i]
    have hcard_j : Fintype.card (k j) = p ^ f := by
      rw [← Nat.card_eq_fintype_card, ← FiniteField.pow_finrank_eq_natCard p (k j), hk_deg_eq j]
    let eR : k i ≃+* k j := FiniteField.ringEquivOfCardEq (hcard_i.trans hcard_j.symm)
    refine ⟨{
      toFun := eR
      invFun := eR.symm
      left_inv := eR.left_inv
      right_inv := eR.right_inv
      map_mul' := eR.map_mul
      map_add' := eR.map_add
      commutes' := fun c => ?_ }⟩
    have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
    rw [hc, map_natCast, map_natCast, map_natCast]
  -- Step 9: Prime splitting of p in O_K and canonical mod-p action of O_K on Vp and S i
  have : NumberField KD' := ⟨⟩
  let eC_KD' : Subring.center D ≃+* KD' :=
    { toFun := fun x => eKD'_ZEQ.symm (eK_ZEQ ⟨x.1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp x.2)⟩)
      invFun := fun y => ⟨(eK_ZEQ.symm (eKD'_ZEQ y)).1,
        Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (eK_ZEQ.symm (eKD'_ZEQ y)).2)⟩
      left_inv := fun x => Subtype.ext (by
        have h := eK_ZEQ.symm_apply_apply ⟨x.1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp x.2)⟩
        simpa using congrArg Subtype.val h)
      right_inv := fun y => by simp
      map_mul' := fun x y => by
        have h : (⟨(x * y).1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp (x * y).2)⟩ : K) =
            ⟨x.1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp x.2)⟩ *
            ⟨y.1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp y.2)⟩ := rfl
        rw [h, map_mul, map_mul]
      map_add' := fun x y => by
        have h : (⟨(x + y).1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp (x + y).2)⟩ : K) =
            ⟨x.1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp x.2)⟩ +
            ⟨y.1, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp y.2)⟩ := rfl
        rw [h, map_add, map_add] }
  let eOK_OK' : OK ≃+* NumberField.RingOfIntegers KD' :=
    { toFun := fun x => ⟨eC_KD' x.1, map_isIntegral_int eC_KD' x.2⟩
      invFun := fun y => ⟨eC_KD'.symm y.1, map_isIntegral_int eC_KD'.symm y.2⟩
      left_inv := fun x => Subtype.ext (eC_KD'.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eC_KD'.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eC_KD' x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add eC_KD' x.1 y.1) }
  have heD_EQ_mat : ∀ d : D,
      (eD_EQ d).1 = (P : Mat n ℚ) * endMatrix ℚ ρQ d * (P⁻¹ : Mat n ℚ) := by
    intro d
    apply Matrix.mulVec_injective
    funext v
    have h1 : (eD_EQ d).1.mulVec v =
        (matRep ℚ ρQ').asModuleEquiv ((eDD' d) ((matRep ℚ ρQ').asModuleEquiv.symm v)) := by
      have h := AlgEquiv.apply_symm_apply eEQ_D' (eDD' d)
      have h2 := congrArg (fun f : D' =>
        (matRep ℚ ρQ').asModuleEquiv (f ((matRep ℚ ρQ').asModuleEquiv.symm v))) h
      let eqv' := (matRep ℚ ρQ').asModuleEquiv
      have h3 : eqv' ((eEQ_D' (eEQ_D'.symm (eDD' d))) (eqv'.symm v)) = (eD_EQ d).1.mulVec v := by
        change eqv' (eqv'.symm ((eD_EQ d).1.mulVec (eqv' (eqv'.symm v)))) = (eD_EQ d).1.mulVec v
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact h3.symm.trans h2
    rw [h1]
    have h2 : (matRep ℚ ρQ').asModuleEquiv ((eDD' d) ((matRep ℚ ρQ').asModuleEquiv.symm v)) =
        (P : Mat n ℚ).mulVec ((matRep ℚ ρQ).asModuleEquiv
          (d ((matRep ℚ ρQ).asModuleEquiv.symm (((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ).mulVec v)))) := by
      let eqv' := (matRep ℚ ρQ').asModuleEquiv
      change eqv' (eqv'.symm ((P : Mat n ℚ).mulVec ((matRep ℚ ρQ).asModuleEquiv
        (d ((matRep ℚ ρQ).asModuleEquiv.symm (((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ).mulVec
          (eqv' (eqv'.symm v)))))))) = _
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [h2, ← hPinv, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    have h3 : (endMatrix ℚ ρQ d).mulVec (((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ).mulVec v) =
        (Matrix.toLin' (endMatrix ℚ ρQ d)) (((P⁻¹ : (Mat n ℚ)ˣ) : Mat n ℚ).mulVec v) := rfl
    rw [h3]
    unfold endMatrix
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hOK_red_ex : ∀ x : OK,
      ∃ (M_Zp : Mat n ℤ_[p]) (α : ∀ i, k i),
        (Rat.castHom ℚ_[p]).mapMatrix ((eD_EQ ((x : Subring.center D) : D)).1) =
          PadicInt.Coe.ringHom.mapMatrix M_Zp ∧
        (∀ g : G, castMat ℤ_[p] (ρZ g) * M_Zp = M_Zp * castMat ℤ_[p] (ρZ g)) ∧
        (∀ (hM : ∀ g : G, castMat (ZMod p) (ρZ g) * toZModMat M_Zp =
            toZModMat M_Zp * castMat (ZMod p) (ρZ g)),
          eMatFp ⟨toZModMat M_Zp, hM⟩ = fun i => Matrix.scalar (Fin (e i)) (α i)) ∧
        (∀ i, α i = 0 ↔ ∃ t ∈ (T i).carrier,
          (φ_i i (eC_KD' x.1)).mat = (p : ℚ_[p]) • PadicInt.Coe.ringHom.mapMatrix t) := by
    intro x
    have hxs_int : ∀ i : Fin r, ∃ t ∈ (T i).carrier,
        (φ_i i (eC_KD' x.1)).mat = PadicInt.Coe.ringHom.mapMatrix t := fun i =>
      hint_T i (φ_i i (eC_KD' x.1)) (map_isIntegral_int (φ_i i) (eOK_OK' x).2)
    obtain ⟨M_Zp, α, hM_eq, hM_comm, hM_fp, hα_zero⟩ :=
      hred_scalar (fun i => φ_i i (eC_KD' x.1)) hxs_int
    have heQp_eq : eQp.symm (fun i => Matrix.scalar (Fin (e i)) (φ_i i (eC_KD' x.1))) =
        emb (eD_EQ ((x : Subring.center D) : D)) := by
      apply eQp.injective
      rw [AlgEquiv.apply_symm_apply]
      have h1 : (eKD'_ZEQ (eC_KD' x.1)).1 = eD_EQ ((x : Subring.center D) : D) := by
        change (eKD'_ZEQ (eKD'_ZEQ.symm (eK_ZEQ ⟨((x : Subring.center D) : D),
          Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp x.1.2)⟩))).1 = _
        rw [AlgEquiv.apply_symm_apply]
        rfl
      rw [← h1]
      funext i
      exact (heQp_center i (eC_KD' x.1)).symm
    rw [heQp_eq] at hM_eq
    exact ⟨M_Zp, α, hM_eq, hM_comm, hM_fp, hα_zero⟩
  choose MZp_of α_of hMZp_eq hMZp_comm hMZp_fp hα_zero using hOK_red_ex
  have hMZp_mod_comm : ∀ (x : OK) (g : G),
      castMat (ZMod p) (ρZ g) * toZModMat (MZp_of x) =
      toZModMat (MZp_of x) * castMat (ZMod p) (ρZ g) := fun x g => by
    have h := congrArg toZModMat (hMZp_comm x g)
    have hc : toZModMat (castMat ℤ_[p] (ρZ g)) = castMat (ZMod p) (ρZ g) := by
      ext a b; simp [toZModMat, castMat]
    simpa only [toZModMat_mul, hc] using h
  have hMZp_one : MZp_of 1 = 1 := by
    apply PadicBlockField.coe_injective_mat
    rw [← hMZp_eq 1, map_one]
    change (Rat.castHom ℚ_[p]).mapMatrix (eD_EQ 1).1 = 1
    rw [map_one]; exact map_one _
  have hMZp_mul : ∀ x y : OK, MZp_of (x * y) = MZp_of x * MZp_of y := fun x y => by
    apply PadicBlockField.coe_injective_mat
    rw [map_mul, ← hMZp_eq x, ← hMZp_eq y, ← hMZp_eq (x * y), ← map_mul]
    congr 1
    change (eD_EQ (((x : Subring.center D) : D) * ((y : Subring.center D) : D))).1 = _
    rw [map_mul]; rfl
  have hMZp_add : ∀ x y : OK, MZp_of (x + y) = MZp_of x + MZp_of y := fun x y => by
    apply PadicBlockField.coe_injective_mat
    rw [map_add, ← hMZp_eq x, ← hMZp_eq y, ← hMZp_eq (x + y), ← map_add]
    congr 1
    change (eD_EQ (((x : Subring.center D) : D) + ((y : Subring.center D) : D))).1 = _
    rw [map_add]; rfl
  have hMZp_zero : MZp_of 0 = 0 := by
    apply PadicBlockField.coe_injective_mat
    rw [← hMZp_eq 0, map_zero]
    change (Rat.castHom ℚ_[p]).mapMatrix (eD_EQ 0).1 = 0
    rw [map_zero]; exact map_zero _
  let θMatHom : OK →+* CommMat (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) :=
    { toFun := fun x => ⟨toZModMat (MZp_of x), hMZp_mod_comm x⟩
      map_one' := Subtype.ext ((congrArg toZModMat hMZp_one).trans toZModMat_one)
      map_mul' := fun x y => Subtype.ext ((congrArg toZModMat (hMZp_mul x y)).trans (toZModMat_mul _ _))
      map_zero' := Subtype.ext ((congrArg toZModMat hMZp_zero).trans toZModMat_zero)
      map_add' := fun x y => Subtype.ext ((congrArg toZModMat (hMZp_add x y)).trans (toZModMat_add _ _)) }
  let θ : OK →+* Module.End A_Fp Vp :=
    (commMatAlgEquivEnd (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ)).toRingHom.comp θMatHom
  have heEndVp_θ : ∀ x : OK, eEndVp (θ x) = fun i => Matrix.scalar (Fin (e i)) (α_of x i) := fun x =>
    hMZp_fp x (hMZp_mod_comm x)
  let θ_res (i : Fin r) : OK →+* k i :=
    { toFun := fun x => α_of x i
      map_one' := by
        have h := congrFun (congrFun (congrFun (heEndVp_θ 1) i) ⟨0, he_pos i⟩) ⟨0, he_pos i⟩
        rw [map_one] at h
        simpa [Matrix.scalar_apply] using h.symm
      map_mul' := fun x y => by
        have h := congrFun (congrFun (congrFun (heEndVp_θ (x * y)) i) ⟨0, he_pos i⟩) ⟨0, he_pos i⟩
        rw [map_mul, map_mul, Pi.mul_apply, heEndVp_θ x, heEndVp_θ y, ← map_mul] at h
        simpa [Matrix.scalar_apply] using h.symm
      map_zero' := by
        have h := congrFun (congrFun (congrFun (heEndVp_θ 0) i) ⟨0, he_pos i⟩) ⟨0, he_pos i⟩
        rw [map_zero, map_zero] at h
        simpa [Matrix.scalar_apply] using h.symm
      map_add' := fun x y => by
        have h := congrFun (congrFun (congrFun (heEndVp_θ (x + y)) i) ⟨0, he_pos i⟩) ⟨0, he_pos i⟩
        rw [map_add, map_add, Pi.add_apply, heEndVp_θ x, heEndVp_θ y] at h
        simpa [Matrix.scalar_apply] using h.symm }
  -- Verify θ x preserves S i and restricts to θ_res i x on S i
  have hθ_res_eq : ∀ (i : Fin r) (x : OK) (v : S i), θ x v.1 = (θ_res i x v).1 := by
    intro i x v
    apply isoVp.injective
    funext j a
    have hact_θ : ∀ (w : Vp), (isoVp (θ x w)) j a = α_of x j ((isoVp w) j a) := by
      intro w
      let fIso := eEnd_iso (θ x)
      have hf1 : (isoVp (θ x w)) j a = (fIso (isoVp w)) j a := by
        simp [fIso, eEnd_iso]
      rw [hf1]
      have hf2 : endAlgEquivPiMatrix (k := ZMod p) hS_simple hS_noniso e fIso =
          fun l => Matrix.scalar (Fin (e l)) (α_of x l) := heEndVp_θ x
      have hf3 : fIso = (endAlgEquivPiMatrix (k := ZMod p) hS_simple hS_noniso e).symm
          (fun l => Matrix.scalar (Fin (e l)) (α_of x l)) := by
        rw [← hf2, AlgEquiv.symm_apply_apply]
      rw [hf3]
      change ∑ b : Fin (e j), (Matrix.scalar (Fin (e j)) (α_of x j) a b) ((isoVp w) j b) = _
      rw [Finset.sum_eq_single a]
      · simp [Matrix.scalar_apply]
      · intro b _ hba
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (Ne.symm hba)]
        rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hact_θ v.1]
    let φja : S i →ₗ[A_Fp] S j :=
      { toFun := fun y => (isoVp y.1) j a
        map_add' := fun y1 y2 => by simp [map_add]
        map_smul' := fun c y => by simp [map_smul] }
    by_cases hji : j = i
    · subst hji
      have hcomm_k : α_of x j * φja = φja * α_of x j := mul_comm (α_of x j) φja
      exact congrArg (fun l : k j => l v) hcomm_k
    · have h0 : φja = 0 := by
        by_contra hne
        have hinj : Function.Injective φja := by
          have hker : LinearMap.ker φja = ⊥ := by
            rcases (hS_simple i).eq_bot_or_eq_top (LinearMap.ker φja) with h | h
            · exact h
            · exfalso; apply hne; apply LinearMap.ext; intro y
              have hy : y ∈ LinearMap.ker φja := by rw [h]; trivial
              exact hy
          intro y1 y2 hy
          have hsub : y1 - y2 + y2 = y1 := Subtype.ext (sub_add_cancel y1.1 y2.1)
          have hmem : y1 - y2 ∈ LinearMap.ker φja := by
            change φja (y1 - y2) = 0
            have h1 : (φja (y1 - y2)).1 + (φja y2).1 = (φja y1).1 := by
              have h0 := congrArg φja hsub
              rw [map_add] at h0
              exact congrArg Subtype.val h0
            rw [hy] at h1
            exact Subtype.ext (add_right_cancel (h1.trans (zero_add (φja y2).1).symm))
          rw [hker, Submodule.mem_bot] at hmem
          exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hmem))
        have hsurj : Function.Surjective φja := by
          have hrng : LinearMap.range φja = ⊤ := by
            rcases (hS_simple j).eq_bot_or_eq_top (LinearMap.range φja) with h | h
            · exfalso; apply hne; apply LinearMap.ext; intro y
              have hy : φja y ∈ LinearMap.range φja := ⟨y, rfl⟩
              rw [h, Submodule.mem_bot] at hy
              exact hy
            · exact h
          exact LinearMap.range_eq_top.mp hrng
        exact (hS_noniso i j (Ne.symm hji)).false (LinearEquiv.ofBijective φja ⟨hinj, hsurj⟩)
      have hv0 : (isoVp v.1) j a = 0 := congrArg (fun l : S i →ₗ[A_Fp] S j => l v) h0
      have hv1 : (isoVp (θ_res i x v).1) j a = 0 :=
        congrArg (fun l : S i →ₗ[A_Fp] S j => l (θ_res i x v)) h0
      rw [hv0, map_zero, hv1]
  -- Verify p-integrality and mod-p reduction of θ x
  have hθ_red : ∀ x : OK, ∃ (a : ℤ) (B : Mat n ℤ), ¬ ((p : ℤ) ∣ a) ∧
      (a : ℚ) • ((P : Mat n ℚ) * endMatrix ℚ ρQ ((x : Subring.center D) : D) * (P⁻¹ : Mat n ℚ)) =
        castMat ℚ B ∧
      (a : ZMod p) • endMatrix (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) (θ x) =
        castMat (ZMod p) B := by
    intro x
    let Ax : Mat n ℚ := (eD_EQ ((x : Subring.center D) : D)).1
    have hAx_eq : (P : Mat n ℚ) * endMatrix ℚ ρQ ((x : Subring.center D) : D) * (P⁻¹ : Mat n ℚ) = Ax :=
      (heD_EQ_mat ((x : Subring.center D) : D)).symm
    have hAx_norm : ∀ u v : Fin n, ‖(Ax u v : ℚ_[p])‖ ≤ 1 := fun u v => by
      have h1 := congrFun (congrFun (hMZp_eq x) u) v
      change (Ax u v : ℚ_[p]) = (MZp_of x u v : ℚ_[p]) at h1
      rw [h1]
      exact (MZp_of x u v).2
    have hAx_den : ∀ u v : Fin n, ¬ p ∣ (Ax u v).den := fun u v =>
      rat_not_dvd_den_of_padic_norm_le_one (Ax u v) (hAx_norm u v)
    let aNat : ℕ := ∏ u : Fin n, ∏ v : Fin n, (Ax u v).den
    let a : ℤ := (aNat : ℤ)
    have ha_not_dvd : ¬ ((p : ℤ) ∣ a) := by
      rw [Int.natCast_dvd_natCast]
      have hp_prime : p.Prime := Fact.out
      intro hdvd
      have h1 : ∃ u ∈ (Finset.univ : Finset (Fin n)), p ∣ ∏ v : Fin n, (Ax u v).den :=
        (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hdvd
      rcases h1 with ⟨u, _, hu⟩
      have h2 : ∃ v ∈ (Finset.univ : Finset (Fin n)), p ∣ (Ax u v).den :=
        (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hu
      rcases h2 with ⟨v, _, hv⟩
      exact hAx_den u v hv
    let B : Mat n ℤ := Matrix.of fun u v => (Ax u v).num * ((aNat / (Ax u v).den : ℕ) : ℤ)
    have hB_Q : (a : ℚ) • Ax = castMat ℚ B := by
      ext u v
      have hdvd1 : (Ax u v).den ∣ ∏ v' : Fin n, (Ax u v').den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
      have hdvd : (Ax u v).den ∣ aNat :=
        dvd_trans hdvd1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ u))
      have hden_ne : ((Ax u v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Ax u v).den_nz
      have hq' : Ax u v * ((Ax u v).den : ℚ) = ((Ax u v).num : ℚ) := by
        exact_mod_cast Rat.mul_den_eq_num (Ax u v)
      simp only [Matrix.smul_apply, smul_eq_mul, castMat, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom, B, Matrix.of_apply, Int.cast_mul, Int.cast_natCast, a]
      rw [Nat.cast_div hdvd hden_ne]
      field_simp [hden_ne]
      nlinarith
    have hB_Zp : (a : ℤ_[p]) • MZp_of x = castMat ℤ_[p] B := by
      apply PadicBlockField.coe_injective_mat
      have h1 := congrArg (Rat.castHom ℚ_[p]).mapMatrix hB_Q
      ext u v
      have h2 := congrFun (congrFun h1 u) v
      have h3 := congrFun (congrFun (hMZp_eq x) u) v
      change (Rat.castHom ℚ_[p]) ((a : ℚ) * Ax u v) = (Rat.castHom ℚ_[p]) ((B u v : ℤ) : ℚ) at h2
      change (Rat.castHom ℚ_[p]) (Ax u v) = (MZp_of x u v : ℚ_[p]) at h3
      simp only [map_mul, map_intCast, h3] at h2
      change (PadicInt.Coe.ringHom) ((a : ℤ_[p]) * MZp_of x u v) =
        (PadicInt.Coe.ringHom) (B u v : ℤ_[p])
      rw [map_mul, map_intCast, map_intCast]
      exact h2
    have hB_Fp : (a : ZMod p) • toZModMat (MZp_of x) = castMat (ZMod p) B := by
      have h1 := congrArg toZModMat hB_Zp
      ext u v
      have h2 := congrFun (congrFun h1 u) v
      simpa [toZModMat, castMat] using h2
    have hend_θ : endMatrix (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) (θ x) =
        toZModMat (MZp_of x) := by
      apply Matrix.mulVec_injective
      funext v
      have h1 : (endMatrix (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) (θ x)).mulVec v =
          (Matrix.toLin' (endMatrix (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) (θ x))) v := rfl
      rw [h1]
      unfold endMatrix
      rw [Matrix.toLin'_toMatrix']
      let eqv := (matRep (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ)).asModuleEquiv
      change eqv (eqv.symm ((toZModMat (MZp_of x)).mulVec (eqv (eqv.symm v)))) =
        (toZModMat (MZp_of x)).mulVec v
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine ⟨a, B, ha_not_dvd, ?_, ?_⟩
    · rw [hAx_eq]; exact hB_Q
    · rw [hend_θ]; exact hB_Fp
  -- Verify joint kernel of θ_res lies in p * OK and apply ok_prime_splitting_from_hom
  have hker_div : ∀ x : OK, (∀ i, θ_res i x = 0) → ∃ y : OK, x = (p : OK) * y := by
    intro x hx0
    have hdiv_T : ∀ i : Fin r, ∃ t ∈ (T i).carrier,
        (φ_i i (eC_KD' x.1)).mat = (p : ℚ_[p]) • PadicInt.Coe.ringHom.mapMatrix t := fun i =>
      (hα_zero x i).mp (hx0 i)
    choose bF_raw hbF_T hbF_iff using hbasis_T
    let bF (i : Fin r) : Module.Basis (Fin f) ℚ_[p] (F i) :=
      (bF_raw i).reindex (finCongr (hk_deg_eq i))
    have hmem_div : ∀ i (j j' : Fin f),
        ‖(bF i).repr ((eTensorPi ((1 : ℚ_[p]) ⊗ₜ[ℚ] ((eOK_OK' x : KD') / (p : KD'))) i) * bF i j) j'‖ ≤ 1 := by
      intro i j j'
      have hφ_eq : eTensorPi ((1 : ℚ_[p]) ⊗ₜ[ℚ] ((eOK_OK' x : KD') / (p : KD'))) i =
          φ_i i ((eOK_OK' x : KD') / (p : KD')) := by
        change (eZQp (ψ ((1 : ℚ_[p]) ⊗ₜ[ℚ] ((eOK_OK' x : KD') / (p : KD'))))) i = _
        have h1 : ψ ((1 : ℚ_[p]) ⊗ₜ[ℚ] ((eOK_OK' x : KD') / (p : KD'))) =
            φZ ((eOK_OK' x : KD') / (p : KD')) := by
          apply Subtype.ext
          change (ψQ ((1 : ℚ_[p]) ⊗ₜ[ℚ] ((eOK_OK' x : KD') / (p : KD')))).1 = _
          simp [ψQ]
        rw [h1]
        rfl
      rw [hφ_eq]
      have hdiv_mem : ∃ t ∈ (T i).carrier,
          (φ_i i ((eOK_OK' x : KD') / (p : KD'))).mat = PadicInt.Coe.ringHom.mapMatrix t := by
        rcases hdiv_T i with ⟨t, ht_mem, ht_eq⟩
        refine ⟨t, ht_mem, ?_⟩
        have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        have hmul : (p : ℚ_[p]) • (φ_i i ((eOK_OK' x : KD') / (p : KD'))).mat =
            (p : ℚ_[p]) • PadicInt.Coe.ringHom.mapMatrix t := by
          have h1 : ((p : ℚ_[p]) • φ_i i ((eOK_OK' x : KD') / (p : KD'))) =
              φ_i i (eC_KD' x.1) := by
            have hpK : (p : KD') ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
            have h2 : (p : KD') * ((eOK_OK' x : KD') / (p : KD')) = eC_KD' x.1 :=
              mul_div_cancel₀ _ hpK
            have h3 := congrArg (φ_i i) h2
            rw [map_mul, map_natCast] at h3
            simpa [Algebra.smul_def, map_natCast] using h3
          have h4 := congrArg PadicBlockField.mat h1
          have hsm : ((p : ℚ_[p]) • φ_i i ((eOK_OK' x : KD') / (p : KD'))).mat =
              (p : ℚ_[p]) • (φ_i i ((eOK_OK' x : KD') / (p : KD'))).mat :=
            hF_smul i (p : ℚ_[p]) _
          rw [← hsm, h4, ht_eq]
        exact smul_right_injective (Mat n ℚ_[p]) hp_ne hmul
      have hprod_mem : ∃ t ∈ (T i).carrier,
          (φ_i i ((eOK_OK' x : KD') / (p : KD')) * bF i j).mat = PadicInt.Coe.ringHom.mapMatrix t := by
        rcases hdiv_mem with ⟨t1, ht1, h1⟩
        rcases hbF_T i ((finCongr (hk_deg_eq i)).symm j) with ⟨t2, ht2, h2⟩
        refine ⟨t1 * t2, (T i).mul_mem ht1 ht2, ?_⟩
        have hbF_j : bF i j = bF_raw i ((finCongr (hk_deg_eq i)).symm j) := by
          simp [bF]
        rw [hF_mul i, h1, hbF_j, h2, map_mul]
      have hle_raw := (hbF_iff i (φ_i i ((eOK_OK' x : KD') / (p : KD')) * bF i j)).mp hprod_mem
      simpa [bF] using hle_raw ((finCongr (hk_deg_eq i)).symm j')
    have hint_div : IsIntegral ℤ ((eOK_OK' x : KD') / (p : KD')) :=
      isIntegral_div_p_of_padic_blocks eTensorPi bF (eOK_OK' x) hmem_div
    let y' : NumberField.RingOfIntegers KD' := ⟨(eOK_OK' x : KD') / (p : KD'), hint_div⟩
    refine ⟨eOK_OK'.symm y', ?_⟩
    apply eOK_OK'.injective
    apply Subtype.ext
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply]
    have hpK : (p : KD') ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (mul_div_cancel₀ (eOK_OK' x : KD') hpK).symm
  -- Build ℤ-basis of OK of size r * f
  let bOK'_raw := NumberField.RingOfIntegers.basis KD'
  let ιOK := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers KD')
  have : Fintype ιOK := Module.Free.ChooseBasisIndex.fintype ℤ (NumberField.RingOfIntegers KD')
  have hcard_ιOK : Fintype.card ιOK = r * f := by
    have h1 := Module.finrank_eq_card_basis bOK'_raw
    rw [NumberField.RingOfIntegers.rank] at h1
    have h2 : Module.finrank ℚ KD' = Module.finrank ℚ K := by
      rw [hfin_K]; exact LinearEquiv.finrank_eq eKD'_ZEQ.toLinearEquiv
    rw [← h1, h2, ← hrf]
  let eOK_lin : NumberField.RingOfIntegers KD' ≃ₗ[ℤ] OK :=
    { toFun := eOK_OK'.symm
      invFun := eOK_OK'
      map_add' := eOK_OK'.symm.map_add
      map_smul' := fun z u => by
        simp only [zsmul_eq_mul, RingHom.id_apply, map_mul, map_intCast]
      left_inv := eOK_OK'.apply_symm_apply
      right_inv := eOK_OK'.symm_apply_apply }
  let bOK : Module.Basis (Fin (r * f)) ℤ OK :=
    (bOK'_raw.map eOK_lin).reindex (Fintype.equivFinOfCardEq hcard_ιOK)
  obtain ⟨hP_pmp, hP_inj, hP_all, hP_prod, hθ_surj, hθ_ker, hP_quot, hOK_modp⟩ :=
    ok_prime_splitting_from_hom bOK k hk_deg_eq θ_res hker_div
  refine ⟨r, m, d, f, S, fun i => RingHom.ker (θ_res i), θ, θ_res,
    hr_pos, hm_pos, hd_pos, hf_pos, hS_simple, hS_noniso,
    ⟨isoVp_m⟩, hS_dim_eq, hk_deg_eq, fun i => (instField_k i).toIsField, hk_iso,
    hm_sq_K, hrf, hn_rmd, hmf_dvd_d, hdD_eq, ⟨eEnd_m⟩,
    hP_pmp, hP_inj, hP_all, hP_prod, hθ_red, hθ_res_eq, hθ_surj, hθ_ker, hP_quot, hOK_modp⟩

end OMA.P_mo_333916_c3

theorem OMA.solution : type_of% @OMA.S_mo_333916_c3.main := by
  intro G _ _ n p _ hp ρQ hsimpleQ
  refine ⟨OMA.P_mo_333916_c3.exists_integral_conjugate ρQ, ?_, ?_⟩
  · intro ρ₁ ρ₂ ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
    refine OMA.P_mo_333916_c3.lattice_independence hp ρ₁ ρ₂ ⟨P₂ * P₁⁻¹, fun g => ?_⟩
    have hinv1 : ((P₁⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ) =
        (P₁ : OMA.S_mo_333916_c3.Mat n ℚ)⁻¹ :=
      (Matrix.inv_eq_right_inv P₁.mul_inv).symm
    have hinv2 : ((P₂⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ) =
        (P₂ : OMA.S_mo_333916_c3.Mat n ℚ)⁻¹ :=
      (Matrix.inv_eq_right_inv P₂.mul_inv).symm
    have hinv12 : (((P₂ * P₁⁻¹)⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ) =
        ((P₂ * P₁⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ)⁻¹ :=
      (Matrix.inv_eq_right_inv (P₂ * P₁⁻¹).mul_inv).symm
    rw [← hinv12, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← hP₁ g, ← hP₂ g,
      ← hinv1, ← hinv2]
    calc (P₂ : OMA.S_mo_333916_c3.Mat n ℚ) * ((P₁⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ) *
          ((P₁ : OMA.S_mo_333916_c3.Mat n ℚ) * ρQ g * ((P₁⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ)) *
          ((P₁ : OMA.S_mo_333916_c3.Mat n ℚ) * ((P₂⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ))
        = (P₂ : OMA.S_mo_333916_c3.Mat n ℚ) * ((((P₁⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ) *
            (P₁ : OMA.S_mo_333916_c3.Mat n ℚ)) * ρQ g *
            ((((P₁⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ) *
            (P₁ : OMA.S_mo_333916_c3.Mat n ℚ)) * ((P₂⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ))) := by
          simp only [mul_assoc]
      _ = (P₂ : OMA.S_mo_333916_c3.Mat n ℚ) * ρQ g *
            ((P₂⁻¹ : (OMA.S_mo_333916_c3.Mat n ℚ)ˣ) : OMA.S_mo_333916_c3.Mat n ℚ) := by
          rw [P₁.inv_mul, one_mul, one_mul, mul_assoc]
  · intro ρZ P hP
    exact OMA.P_mo_333916_c3.modp_decomposition hp ρQ hsimpleQ ρZ P hP
