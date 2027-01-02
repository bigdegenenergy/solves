import OMAStatements.S_mo_320744_c2

open OMA.S_mo_320744_c2 Matrix

noncomputable section

private def fromMatrix {K : Type} [Field K] (m : Matrix (Fin 2) (Fin 2) K)
    (h : m.det ≠ 0) : G K := Matrix.GeneralLinearGroup.mkOfDetNeZero m h

private def diagA : G ℝ := fromMatrix !![1, 0; 0, -1] (by norm_num [Matrix.det_fin_two])
private def rotA : G ℝ := fromMatrix !![0, -1; 1, 0] (by norm_num [Matrix.det_fin_two])
private def basisP : G ℂ := fromMatrix !![1, 1; -Complex.I, Complex.I]
    (by simp [Matrix.det_fin_two, two_mul, Complex.I_ne_zero])

private theorem rep (K : Type) [CommRing K] : RepresentsGL K := by
  intro B _
  constructor
  · intro f g h
    exact IsLocalization.ringHom_ext (Submonoid.powers (delta K)) h
  · intro f m
    let e := MvPolynomial.eval₂Hom f (fun ij : Fin 2 × Fin 2 => m ij.1 ij.2)
    have hd : e (delta K) = m.det := by simp [e, delta, Matrix.det_fin_two]
    rw [Matrix.isUnit_iff_isUnit_det, ← hd]
    constructor
    · intro h
      exact ⟨IsLocalization.Away.lift (delta K) h, IsLocalization.Away.lift_comp _ _⟩
    · rintro ⟨φ, hφ⟩
      have h := IsLocalization.map_units (Coord K) ⟨delta K, Submonoid.mem_powers _⟩
      have hv := h.map φ
      exact (congrFun (congrArg DFunLike.coe hφ) (delta K)) ▸ hv

private theorem comm_mem {B : Type} [CommRing B] (A : G ℝ) (f : ℝ →+* B) (x : G B) :
    x ∈ torusCandidate A f ↔ GeneralLinearGroup.map f A * x = x * GeneralLinearGroup.map f A := by
  simp [torusCandidate, Subgroup.mem_centralizer_iff]

private theorem diag_comm {B : Type} [CommRing B] (i : B) (hi : IsUnit (i + i)) (d x : G B)
    (hd : d.val = !![i, 0; 0, -i]) :
    d * x = x * d ↔ x.val 0 1 = 0 ∧ x.val 1 0 = 0 := by
  have h (a : B) (ha : i * a = -(i * a)) : a = 0 := by
    apply hi.mul_left_cancel
    rw [mul_zero, add_mul]
    exact eq_neg_iff_add_eq_zero.mp ha
  constructor
  · intro hx
    have h01 := congrArg (fun g : G B => g.val 0 1) hx
    have h10 := congrArg (fun g : G B => g.val 1 0) hx.symm
    simp [hd, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] at h01 h10
    exact ⟨h _ h01, h _ h10⟩
  · rintro ⟨hx, hy⟩
    apply Units.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hd, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, mul_comm]

private theorem diagSplit : SplitOver diagA (RingHom.id ℝ) := by
  refine ⟨1, fun B _ f x => ?_⟩
  let d := GeneralLinearGroup.map (f.comp (RingHom.id ℝ)) diagA
  simpa only [map_one, one_mul, inv_one, mul_one, comm_mem] using
    (diag_comm (f 1) (by simpa only [← map_add] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (1 : ℝ) + 1 ≠ 0)).map f) d x
      (by ext a b; fin_cases a <;> fin_cases b <;> simp [d, diagA, fromMatrix]))

private theorem rotSplit : SplitOver rotA (algebraMap ℝ ℂ) := by
  refine ⟨basisP, fun B _ f x => ?_⟩
  let q := GeneralLinearGroup.map f basisP
  let r := GeneralLinearGroup.map (f.comp (algebraMap ℝ ℂ)) rotA
  have hh : (q⁻¹ * r * q).val = !![f Complex.I, 0; 0, -(f Complex.I)] := by
    have he : r.val * q.val = q.val * !![f Complex.I, 0; 0, -(f Complex.I)] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [r, q, rotA, basisP, fromMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          ← map_mul, Complex.I_mul_I]
    change (q⁻¹).val * r.val * q.val = _
    rw [mul_assoc, he, ← mul_assoc]
    change (q⁻¹ * q).val * _ = _
    simp
  have hc : r * (q * x * q⁻¹) = (q * x * q⁻¹) * r ↔
      (q⁻¹ * r * q) * x = x * (q⁻¹ * r * q) := by
    constructor
    · intro h
      calc
        _ = q⁻¹ * (r * (q * x * q⁻¹)) * q := by group
        _ = _ := by rw [h]; group
    · intro h
      calc
        _ = q * ((q⁻¹ * r * q) * x) * q⁻¹ := by group
        _ = _ := by rw [h]; group
  have hi : IsUnit (Complex.I + Complex.I) := by
    rw [← two_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  exact (comm_mem rotA (f.comp (algebraMap ℝ ℂ)) (q * x * q⁻¹)).trans
    (hc.trans (diag_comm _ (by simpa only [map_add] using hi.map f) _ _ hh))

private theorem diagonal_mul_comm {B : Type} [CommRing B] (x y : G B)
    (hx : x.val 0 1 = 0 ∧ x.val 1 0 = 0) (hy : y.val 0 1 = 0 ∧ y.val 1 0 = 0) :
    x * y = y * x := by
  apply Units.ext
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2, hy.1, hy.2, mul_comm]

private theorem maximal (A : G ℝ) (h : SplitOver A (algebraMap ℝ ℂ)) : MaximalTorus A := by
  refine ⟨h, ?_⟩
  obtain ⟨p, hp⟩ := h
  intro B _ f
  let q := GeneralLinearGroup.map f p
  let e := f.comp (algebraMap ℝ ℂ)
  constructor
  · intro x hx y hy
    have hx' := (hp B f (q⁻¹ * x * q)).mp (by simpa [q, e, mul_assoc] using hx)
    have hy' := (hp B f (q⁻¹ * y * q)).mp (by simpa [q, e, mul_assoc] using hy)
    have hc := diagonal_mul_comm _ _ hx' hy'
    calc
      _ = q * ((q⁻¹ * x * q) * (q⁻¹ * y * q)) * q⁻¹ := by group
      _ = _ := by rw [hc]; group
  · intro H hTH hH
    apply le_antisymm ?_ hTH
    intro x hx
    exact (comm_mem A e x).mpr (hH _ (hTH ((comm_mem A e _).mpr rfl)) x hx)

private theorem normal_trivial (N : Subgroup (G ℂ)) (hn : N.Normal)
    (hu : ∀ x ∈ N, IsNilpotent (x.val - 1)) : N = ⊥ := by
  have ht (x : G ℂ) (hx : x ∈ N) : x.val 0 0 + x.val 1 1 = 2 := by
    have hh := (Matrix.isNilpotent_trace_of_isNilpotent (hu x hx)).eq_zero
    simp [Matrix.trace, Fin.sum_univ_two] at hh
    linear_combination hh
  have hc (x : G ℂ) (hx : x ∈ N) : x.val 1 0 = 0 := by
    let t : G ℂ := fromMatrix !![1, 1; 0, 1] (by norm_num [Matrix.det_fin_two])
    let ti : G ℂ := fromMatrix !![1, -1; 0, 1] (by norm_num [Matrix.det_fin_two])
    have hti : t⁻¹ = ti := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [t, ti, fromMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 := ht (x * x) (N.mul_mem hx hx)
    have h2 := ht (x * (t * x * t⁻¹)) (N.mul_mem hx (hn.conj_mem x hx t))
    rw [hti] at h2
    simp [t, ti, fromMatrix, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two] at h1 h2
    have he : x.val 1 0 ^ 2 = 0 := by linear_combination h1 - h2
    exact sq_eq_zero_iff.mp he
  apply le_antisymm ?_ bot_le
  intro x hx
  let t : G ℂ := fromMatrix !![0, 1; 1, 0] (by norm_num [Matrix.det_fin_two])
  have hti : t⁻¹ = t := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [t, fromMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hb := hc (t * x * t⁻¹) (hn.conj_mem x hx t)
  rw [hti] at hb
  simp [t, fromMatrix, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two] at hb
  have hh := ht x hx
  have hd := ht (x * x) (N.mul_mem hx hx)
  simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hc x hx] at hd
  have ha : (x.val 0 0 - 1)^2 = 0 := by linear_combination (1/2 : ℂ) * hd + ((x.val 0 0 - x.val 1 1)/2 - 1) * hh
  have ha' := sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
  rw [Subgroup.mem_bot]
  apply Units.ext
  ext a b
  have hd' : x.val 1 1 = 1 := by rw [ha'] at hh; linear_combination hh
  fin_cases a <;> fin_cases b <;> simp [ha', hd', hc x hx, hb]

private theorem noConj : ¬ LocallyConjugate diagA rotA := by
  intro h
  obtain ⟨s, hs, g, hg⟩ := h ⟨⊥, Ideal.bot_prime⟩
  have hsu : IsUnit s := isUnit_iff_ne_zero.mpr (by simpa using hs)
  let f : Localization.Away s →+* ℝ := IsLocalization.Away.lift (g := RingHom.id ℝ) s hsu
  have hf : f.comp (algebraMap ℝ (Localization.Away s)) = RingHom.id ℝ :=
    IsLocalization.Away.lift_comp _ _
  let q := GeneralLinearGroup.map f g
  let y := q * diagA * q⁻¹
  have hy : y ∈ torusCandidate rotA (RingHom.id ℝ) := by
    rw [← hf]
    exact (hg ℝ f diagA).mp ((comm_mem _ _ _).mpr (by rw [hf]; simp))
  have hc := (comm_mem _ _ _).mp hy
  simp only [GeneralLinearGroup.map_id, MonoidHom.id_apply] at hc
  have he (a b : Fin 2) := congrArg (fun z : G ℝ => z.val a b) hc
  have h1 := he 0 0
  have h2 := he 0 1
  simp [rotA, fromMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  have hsq : y * y = 1 := by
    have hh : diagA * diagA = 1 := by
      apply Units.ext
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [diagA, fromMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      _ = q * (diagA * diagA) * q⁻¹ := by dsimp [y]; group
      _ = _ := by simp [hh]
  have h3 := congrArg (fun z : G ℝ => z.val 0 0) hsq
  have h4 := congrArg (fun z : G ℝ => z.val 0 1) hsq
  simp [Matrix.mul_apply, Fin.sum_univ_two, ← h1, ← h2] at h3 h4
  have h10 : y.val 1 0 = -(y.val 0 1) := by linarith only [h1]
  rw [h2, h10] at h3 h4
  have hz : y.val 0 1 = 0 := by
    rcases mul_eq_zero.mp (show y.val 0 0 * y.val 0 1 = 0 by nlinarith only [h4]) with ha | hb
    · exfalso
      nlinarith only [h3, ha, sq_nonneg (y.val 0 1)]
    · exact hb
  have hz' : y.val 1 0 = 0 := by linarith
  have hmat : y.val = y.val 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp_all
  have hh : diagA.val = y.val 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hyy : diagA = q⁻¹ * y * q := by dsimp [y]; group
    rw [hyy]
    change (q⁻¹).val * y.val * q.val = _
    rw [hmat, Matrix.mul_smul, mul_one, Matrix.smul_mul]
    change _ • (q⁻¹ * q).val = _
    simp
  have ha := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) hh
  have hb := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 1 1) hh
  norm_num [diagA, fromMatrix] at ha hb
  linarith

private theorem smoothCoord : Algebra.Smooth ℝ (Coord ℝ) := by
  letI : Algebra.Smooth ℝ (EntryPoly ℝ) := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth (EntryPoly ℝ) (Coord ℝ) := Algebra.Smooth.of_isLocalization_Away (delta ℝ)
  exact Algebra.Smooth.comp ℝ (EntryPoly ℝ) (Coord ℝ)

private theorem connectedCoord : ConnectedSpace (PrimeSpectrum (Coord ℂ)) := by
  have hd : delta ℂ ≠ 0 := by
    let e := MvPolynomial.eval₂Hom (RingHom.id ℂ)
      (fun ij : Fin 2 × Fin 2 => if ij.1 = ij.2 then 1 else 0)
    intro h
    have he := congrArg e h
    simpa [e, delta] using he
  letI : IsDomain (Coord ℂ) := Localization.Away.isDomain hd
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_320744_c2.main := by
  refine ⟨inferInstance, ⟨inferInstance, inferInstance, rep ℝ, rep ℂ,
    smoothCoord, connectedCoord, normal_trivial⟩, diagA, rotA, diagSplit, ?_, maximal _ rotSplit, noConj⟩
  apply maximal
  obtain ⟨p, hp⟩ := diagSplit
  exact ⟨GeneralLinearGroup.map (algebraMap ℝ ℂ) p, fun B _ f x => by
    exact hp B (f.comp (algebraMap ℝ ℂ)) x⟩
