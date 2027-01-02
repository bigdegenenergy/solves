import OMAStatements.S_mo_361517_c2

open Matrix
open OMA.S_mo_361517_c2

private theorem signed_perm {d : ℕ} (e : Equiv.Perm (Fin d))
    (s : Fin d → ℝ) (hs : ∀ i, s i * s i = 1) :
    ∃ V : Matrix (Fin d) (Fin d) ℝ, V ∈ orthogonalGroup (Fin d) ℝ ∧
      ∀ (A : Matrix (Fin d) (Fin d) ℝ) i j,
        (V * A * Vᵀ) i j = s i * A (e i) (e j) * s j := by
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
    if j = e i then s i else 0
  have hl (A : Matrix (Fin d) (Fin d) ℝ) (i j) :
      (V * A) i j = s i * A (e i) j := by
    simp [Matrix.mul_apply, V, ite_mul]
  have hr (A : Matrix (Fin d) (Fin d) ℝ) (i j) :
      (A * Vᵀ) i j = A i (e j) * s j := by
    simp [Matrix.mul_apply, V, mul_ite]
  have hv : V * Vᵀ = 1 := by
    ext i j
    rw [hr]
    by_cases h : i = j
    · subst j
      simp [V, hs]
    · have he : e j ≠ e i := fun hji => h (e.injective hji).symm
      simp [V, he, Matrix.one_apply, h]
  refine ⟨V, ?_, fun A i j => ?_⟩
  · first
    | exact mem_orthogonalGroup_iff.mpr hv
    | exact mem_unitaryGroup_iff.mpr hv
    | exact hv
    | simpa [orthogonalGroup, unitaryGroup] using hv
  · rw [hr, hl]

theorem OMA.solution : type_of% @OMA.S_mo_361517_c2.main := by
  constructor
  · intro n d hd Φ hΦ
    let z : Fin d := ⟨0, hd⟩
    have hone (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ orthogonalGroup (Fin k) ℝ :=
      by rw [mem_orthogonalGroup_iff]; simp
    have hinv M V (hV : V ∈ orthogonalGroup (Fin d) ℝ) :
        Φ M = V * Φ M * Vᵀ := by
      simpa using hΦ M 1 V (hone n) hV
    have hoff M (i j : Fin d) (hij : i ≠ j) : Φ M i j = 0 := by
      let s : Fin d → ℝ := fun k => if k = i then -1 else 1
      have hs (k) : s k * s k = 1 := by
        by_cases h : k = i <;> simp [s, h]
      obtain ⟨V, hV, hentries⟩ := signed_perm (Equiv.refl _) s hs
      have he := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) (hinv M V hV)
      change Φ M i j = (V * Φ M * Vᵀ) i j at he
      rw [hentries] at he
      simp [s, Ne.symm hij] at he
      linarith
    have hdiag M (i : Fin d) : Φ M i i = Φ M z z := by
      obtain ⟨V, hV, hentries⟩ :=
        signed_perm (Equiv.swap i z) (fun _ => 1) (fun _ => one_mul _)
      have he := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i i) (hinv M V hV)
      change Φ M i i = (V * Φ M * Vᵀ) i i at he
      rw [hentries] at he
      simpa using he
    refine ⟨fun M => Φ M z z, ?_, ?_⟩
    · intro M
      ext i j
      by_cases h : i = j
      · subst j
        simpa using hdiag M i
      · simpa [Matrix.one_apply, h] using hoff M i j h
    · intro M U hU
      have he : Φ (U * M * Uᵀ) = Φ M := by
        simpa using hΦ M U 1 hU (hone d)
      exact congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A z z) he
  · intro d hd
    refine ⟨fun M V _ => rfl, ?_⟩
    let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = 1 at hv
      omega
    refine ⟨Matrix.of fun a b => if a = i ∧ b = j then 1 else 0, ?_⟩
    intro c h
    have he := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) h
    change (Matrix.of (fun a b : Fin d => if a = i ∧ b = j then (1 : ℝ) else 0)) i j =
      (c • (1 : Matrix (Fin d) (Fin d) ℝ)) i j at he
    simp [Matrix.one_apply, hij] at he
