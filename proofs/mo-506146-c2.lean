import OMAStatements.S_mo_506146_c2

open OMA.S_mo_506146_c2

private theorem proj_eq_of_flag_le_zero {m : ℕ} {A B : M m}
    (h : flag A B ≤ 0) (i r s : Fin m) : proj A i r s = proj B i r s := by
  let f : Fin m → Fin m → Fin m → ℝ :=
    fun j a b => ‖proj A j a b - proj B j a b‖ ^ 2
  have hsum : (∑ j, ∑ a, ∑ b, f j a b) ≤ 0 := by
    have hs : Real.sqrt (∑ j, ∑ a, ∑ b, f j a b) ≤ 0 := h
    exact Real.sqrt_eq_zero'.mp (le_antisymm hs (Real.sqrt_nonneg _))
  have h₁ : f i r s ≤ ∑ b, f i r b :=
    Finset.single_le_sum (fun b _ => show 0 ≤ f i r b from sq_nonneg _) (Finset.mem_univ s)
  have h₂ : (∑ b, f i r b) ≤ ∑ a, ∑ b, f i a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
      show 0 ≤ f i a b from sq_nonneg _)
      (Finset.mem_univ r)
  have h₃ : (∑ a, ∑ b, f i a b) ≤ ∑ j, ∑ a, ∑ b, f j a b :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => show 0 ≤ f j a b from sq_nonneg _) (Finset.mem_univ i)
  have hf : f i r s ≤ 0 := h₁.trans (h₂.trans (h₃.trans hsum))
  change ‖proj A i r s - proj B i r s‖ ^ 2 ≤ 0 at hf
  have hn : ‖proj A i r s - proj B i r s‖ = 0 := by
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private theorem swap_mem_orbit {m : ℕ} {A : M m}
    (ha : A ∈ Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m)) :
    (Matrix.of fun r i => A r (σ i)) ∈ orbit A := by
  refine ⟨?_, σ, fun _ => 1, fun _ => norm_one, fun r i => (mul_one _).symm⟩
  rw [Matrix.mem_unitaryGroup_iff] at ha ⊢
  ext r s
  rw [← congrFun (congrFun ha r) s]
  simpa [Matrix.mul_apply, Matrix.star_apply] using
    (Equiv.sum_comp σ (fun j => A r j * star (A s j)))

private theorem proj_cols_ne {m : ℕ} {A : M m}
    (ha : A ∈ Matrix.unitaryGroup (Fin m) ℂ) {i j : Fin m} (hij : i ≠ j)
    (hp : ∀ r s, proj A i r s = proj A j r s) : False := by
  rw [Matrix.mem_unitaryGroup_iff'] at ha
  have hdiag : (∑ s, star (A s i) * A s i) = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply] using congrFun (congrFun ha i) i
  have hoff : (∑ s, star (A s j) * A s i) = 0 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_ne hij.symm] using
      congrFun (congrFun ha j) i
  have hz (r : Fin m) : A r i = 0 := by
    calc
      A r i = A r i * ∑ s, star (A s i) * A s i := by rw [hdiag, mul_one]
      _ = A r j * ∑ s, star (A s j) * A s i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [← mul_assoc, ← mul_assoc]
        exact congrArg (fun x => x * A s i) (hp r s)
      _ = 0 := by rw [hoff, mul_zero]
  simp [hz] at hdiag

theorem OMA.solution : type_of% @OMA.S_mo_506146_c2.main := by
  classical
  constructor
  · let A : M 2 := 1
    refine ⟨2, 0, fun _ => 1, fun _ => orbit A, fun V _ => V 0, ?_⟩
    refine ⟨le_rfl, fun a b _ => Fin.ext (by omega), fun _ => norm_one,
      fun _ => ⟨A, Submonoid.one_mem _, rfl⟩, ?_⟩
    intro V hV
    refine ⟨fun k => congrArg V (Fin.ext (by omega)), fun _ _ => (hV 0).1, ?_⟩
    refine ⟨fun _ => V 0, fun _ => 1, fun w _ => ?_⟩
    simp [ev, Fin.sum_univ_one]
  · intro m d z Q F hData hOptimal
    rcases hData with ⟨hm, _, hz, hQ, hF⟩
    rcases hOptimal with ⟨V, hV, hopt⟩
    let k : Fin (2*d+1) := ⟨0, by omega⟩
    obtain ⟨A, ha, hA⟩ := hQ k
    have agrees (B : M m) (hb : B ∈ Q k) (i r s : Fin m) :
        proj B i r s = proj (V k) i r s := by
      let W : Samples m d := Function.update V k B
      have hW : ∀ l, W l ∈ Q l := by
        intro l
        by_cases hl : l = k
        · subst l
          simpa [W] using hb
        · simpa [W, hl] using hV l
      obtain ⟨hWs, hWu, _⟩ := hF W hW
      have hsample (l) : F W (z l) ∈ Q l := hWs l ▸ hW l
      have hzero (w : ℂ) (_ : ‖w‖ = 1) : flag (F W w) (F W w) ≤ 0 := by
        simp [flag]
      have hh := hopt (F W) hWu hsample W hW 0 hzero (z k) (hz k)
      rw [hWs k, (hF V hV).1 k, show W k = B by simp [W]] at hh
      exact proj_eq_of_flag_le_zero hh i r s
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro h
      have hh := congrArg Fin.val h
      change 0 = 1 at hh
      contradiction
    let σ := Equiv.swap i j
    let B : M m := fun r l => A r (σ l)
    have hAQ : A ∈ Q k := by
      rw [hA]
      exact ⟨ha, Equiv.refl _, fun _ => 1, fun _ => norm_one, fun r l => (mul_one _).symm⟩
    have hBQ : B ∈ Q k := by
      rw [hA]
      exact swap_mem_orbit ha σ
    apply proj_cols_ne ha hij
    intro r s
    calc
      proj A i r s = proj (V k) i r s := agrees A hAQ i r s
      _ = proj B i r s := (agrees B hBQ i r s).symm
      _ = proj A j r s := by simp [proj, B, σ]
