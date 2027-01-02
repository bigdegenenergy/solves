import OMAStatements.S_mo_321023_c2

open OMA.S_mo_321023_c2 Function

private theorem eval_map {G : Type} [Group G] {n : ℕ}
    (e : G →* G) (f : Fin n → G) (w : FreeGroup (Fin n)) :
    FreeGroup.lift (e ∘ f) w = e (FreeGroup.lift f w) := by
  have h : FreeGroup.lift (e ∘ f) = e.comp (FreeGroup.lift f) := by
    ext j
    simp
  exact DFunLike.congr_fun h w

private theorem normal_period {G : Type} [Group G] {n : ℕ}
    {w : FreeGroup (Fin n)} {a : G} (ha : periods w ⊤ a) (g : G) :
    periods w ⊤ (g * a * g⁻¹) := by
  intro i f hf x
  let e := MulAut.conj g
  let k : Fin n → G := e.symm ∘ f
  have h := ha i k (fun _ => by simp) (e.symm x)
  have hu (y : G) : e.toMonoidHom ∘ update k i y = update f i (e y) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj, k]
  have hh := congrArg e h
  change e.toMonoidHom (FreeGroup.lift (update k i (e.symm x * a)) w) =
    e.toMonoidHom (FreeGroup.lift (update k i (e.symm x)) w) at hh
  rw [← eval_map, ← eval_map, hu, hu] at hh
  have hl : e (e.symm x * a) = x * (g * a * g⁻¹) := by
    simp only [e, MulAut.conj_symm_apply, MulAut.conj_apply]
    group
  change FreeGroup.lift (update f i (e (e.symm x * a))) w =
    FreeGroup.lift (update f i (e (e.symm x))) w at hh
  simpa only [hl, MulEquiv.apply_symm_apply] using hh

private theorem eval_comm {G : Type} [Group G] (f : Fin 2 → G) :
    FreeGroup.lift f commWord = f 0 * f 1 * (f 0)⁻¹ * (f 1)⁻¹ := by
  simp [commWord]

theorem OMA.solution : type_of% @OMA.S_mo_321023_c2.main := by
  intro G _
  let R : (n : ℕ) → FreeGroup (Fin n) → Subgroup G → Subgroup G :=
    fun n w H => {
      carrier := {a | periods w H a}
      one_mem' := by
        intro i f hf x
        simp
      mul_mem' := by
        intro a b ha hb i f hf x
        change periods w H a at ha
        change periods w H b at hb
        rw [← mul_assoc, hb i f hf, ha i f hf]
      inv_mem' := by
        intro a ha i f hf x
        change periods w H a at ha
        simpa [mul_assoc] using (ha i f hf (x * a⁻¹)).symm
    }
  refine ⟨R, ?_, ?_, ?_⟩
  · intros
    rfl
  · intro n w a
    change periods w ⊤ a ↔ hall w a
    have hu (f : Fin n → G) (i : Fin n) : update f i (f i) = f := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    constructor
    · intro ha f i
      refine ⟨?_, ?_⟩
      · have h := normal_period ha (f i)⁻¹ i f (fun _ => by simp) (f i)
        rw [hu] at h
        simpa [mul_assoc, ← mul_assoc (f i) (f i)⁻¹ a] using h
      · simpa only [hu] using ha i f (fun _ => by simp) (f i)
    · intro ha i f hf x
      have h := (ha (update f i x) i).2
      simpa using h
  · intro H
    ext a
    change periods commWord H a ↔ a ∈ Subgroup.centralizer (H : Set G)
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro ha h hh
      have he := ha 0 (fun _ => h) (fun _ => hh) 1
      rw [eval_comm, eval_comm] at he
      have he' : a * h * a⁻¹ * h⁻¹ = 1 := by simpa using he
      have he'' := congrArg (fun z => z * h * a) he'
      simpa [mul_assoc] using he''.symm
    · intro ha i f hf x
      rw [eval_comm, eval_comm]
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi with rfl | rfl
      · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        have h : Commute a (f 1) := (ha (f 1) (hf 1)).symm
        calc
          (x * a) * f 1 * (x * a)⁻¹ * (f 1)⁻¹ =
              x * (a * f 1) * a⁻¹ * x⁻¹ * (f 1)⁻¹ := by group
          _ = _ := by rw [h.eq]; group
      · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        have hc : Commute a (f 0) := (ha (f 0) (hf 0)).symm
        have h := hc.inv_right
        calc
          f 0 * (x * a) * (f 0)⁻¹ * (x * a)⁻¹ =
              f 0 * x * (a * (f 0)⁻¹) * a⁻¹ * x⁻¹ := by group
          _ = _ := by rw [h.eq]; group
