import OMAStatements.S_mo_30702_c2

open OMA.S_mo_30702_c2
open InnerProductGeometry
open scoped InnerProductSpace

private theorem bis_eq {R : Type} [CommRing R] (a b c t : R) :
    bisector a b c t = ((a+c-b)*(a+b-c))*((b+c)*t-b) := by
  unfold bisector
  ring

private theorem chase_sound {E G : List Poly} {p : Poly} (h : Chase E G p)
    (v : Poly →+* ℚ) (hg : ∀ g ∈ G, v g ≠ 0) (he : ∀ e ∈ E, v e = 0) :
    v p = 0 := by
  induction h with
  | given hp => exact he _ hp
  | step L _ hf ih => exact hf ℚ v hg ih

private theorem direct_sound {E G : List Poly} {p : Poly} (h : Direct E G p)
    (v : Poly →+* ℝ) (hg : ∀ g ∈ G, 0 < v g) (he : ∀ e ∈ E, v e = 0) :
    v p = 0 := by
  have pos {q} (hq : Positive G q) : 0 < v q := by
    induction hq with
    | given h => exact hg _ h
    | one => simp
    | add _ _ h₁ h₂ => simpa using add_pos h₁ h₂
    | mul _ _ h₁ h₂ => simpa using mul_pos h₁ h₂
  induction h with
  | given hp => exact he _ hp
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | scale _ _ ih => simp [ih]
  | cancel hp _ ih =>
    rw [map_mul] at ih
    exact (mul_eq_zero.mp ih).resolve_left (ne_of_gt (pos hp))

private theorem direct_poly (a b c t s : Poly) :
    Direct (equations a b c t s) (positives a b c t s) (c-a) := by
  let E := equations a b c t s
  let G := positives a b c t s
  change Direct E G (c-a)
  have pa : Positive G a := .given (by simp [G, positives])
  have pb : Positive G b := .given (by simp [G, positives])
  have pc : Positive G c := .given (by simp [G, positives])
  have px : Positive G (a+c-b) := .given (by simp [G, positives])
  have py : Positive G (a+b-c) := .given (by simp [G, positives])
  have pz : Positive G (b+c-a) := .given (by simp [G, positives])
  have h₁ : Direct E G (bisector a b c t) := .given (by simp [E, equations])
  have h₂ : Direct E G (bisector c b a s) := .given (by simp [E, equations])
  have h₃ : Direct E G (cevian a b c t - cevian c b a s) :=
    .given (by simp [E, equations])
  have dt : Direct E G ((b+c)*t-b) := by
    rw [bis_eq] at h₁
    exact .cancel (.mul px py) h₁
  have ds : Direct E G ((b+a)*s-b) := by
    rw [bis_eq, add_comm c a, add_comm c b] at h₂
    exact .cancel (.mul px pz) h₂
  let Q := b*(b*b) + (a*b*c + (a*b*c + a*b*c)) +
    c*(a*a) + a*(c*c) + c*(b*b) + a*(b*b)
  have pq : Positive G Q :=
    .add (.add (.add (.add (.add (.mul pb (.mul pb pb))
      (.add (.mul (.mul pa pb) pc) (.add (.mul (.mul pa pb) pc) (.mul (.mul pa pb) pc))))
      (.mul pc (.mul pa pa))) (.mul pa (.mul pc pc))) (.mul pc (.mul pb pb)))
      (.mul pa (.mul pb pb))
  apply Direct.cancel (Positive.mul (Positive.mul pb (Positive.add (Positive.add pa pb) pc)) pq)
  have cert := Direct.add (Direct.scale ((b+a)^2*(b+c)^2) h₃)
    (Direct.add
      (Direct.scale (-((b+a)^2*((b+c)*a^2*t+(b+c)*(c^2-b^2)-c*a^2))) dt)
      (Direct.scale ((b+c)^2*((b+a)*c^2*s+(b+a)*(a^2-b^2)-a*c^2)) ds))
  convert cert using 1
  unfold Q cevian
  ring

private theorem geom (U V : Plane) (t : ℝ)
    (hb : 0 < ‖V‖) (hc : 0 < ‖U‖)
    (h : angle U (t • U + (1-t) • V) = angle (t • U + (1-t) • V) V) :
    bisector ‖U-V‖ ‖V‖ ‖U‖ t = 0 ∧
    cevian ‖U-V‖ ‖V‖ ‖U‖ t = ‖t • U + (1-t) • V‖^2 := by
  let W := t • U + (1-t) • V
  have hvu : ⟪V, U⟫_ℝ = ⟪U, V⟫_ℝ := real_inner_comm _ _
  have huv : ‖U‖^2 + ‖V‖^2 - ‖U-V‖^2 = 2 * ⟪U, V⟫_ℝ := by
    rw [norm_sub_sq_real]
    ring
  have hu : ⟪W, U⟫_ℝ = t * ‖U‖^2 + (1-t) * ⟪U,V⟫_ℝ := by
    simp [W, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hvu]
  have hv : ⟪W, V⟫_ℝ = t * ⟪U,V⟫_ℝ + (1-t) * ‖V‖^2 := by
    simp [W, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hww : ‖W‖^2 = t * ⟪W,U⟫_ℝ + (1-t) * ⟪W,V⟫_ℝ := by
    calc
      _ = ⟪W, t • U + (1-t) • V⟫_ℝ := (real_inner_self_eq_norm_sq W).symm
      _ = _ := by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hh' : ‖V‖ * ⟪W,U⟫_ℝ = ‖U‖ * ⟪W,V⟫_ℝ := by
    by_cases hw : W = 0
    · simp [hw]
    have hp := congrArg Real.cos h
    change Real.cos (angle U W) = Real.cos (angle W V) at hp
    rw [cos_angle, cos_angle, real_inner_comm W U] at hp
    have hh := (div_eq_div_iff (mul_ne_zero (ne_of_gt hc) (norm_ne_zero_iff.mpr hw))
      (mul_ne_zero (norm_ne_zero_iff.mpr hw) (ne_of_gt hb))).mp hp
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hw)
    calc
      _ = ⟪W,U⟫_ℝ * (‖W‖ * ‖V‖) := by ring
      _ = ⟪W,V⟫_ℝ * (‖U‖ * ‖W‖) := hh
      _ = _ := by ring
  constructor
  · unfold bisector
    linear_combination 2 * hh' - 2 * ‖V‖ * hu + 2 * ‖U‖ * hv +
      (‖V‖*(1-t)-‖U‖*t) * huv
  · change cevian ‖U-V‖ ‖V‖ ‖U‖ t = ‖W‖^2
    unfold cevian
    linear_combination -hww - t * hu - (1-t) * hv + t*(1-t)*huv

theorem OMA.solution : type_of% @OMA.S_mo_30702_c2.main := by
  refine ⟨?_, direct_poly _ _ _ _ _, ?_⟩
  · intro h
    let v : Poly →+* ℚ := MvPolynomial.eval₂Hom (Int.castRingHom ℚ)
      ![1, -3, 2, 3, 3/2]
    have hn := chase_sound h v (by
      simp [v, positives, Fin.isValue] <;> norm_num)
      (by simp [v, equations, bisector, cevian, Fin.isValue] <;> norm_num)
    norm_num [v, Matrix.cons_val_two] at hn
  · intro A B C t s
    dsimp only
    intro h₁ h₂ h₃ ht ht' hs hs' ha hb he
    let a := ‖B-C‖
    let b := ‖C-A‖
    let c := ‖B-A‖
    have pa : 0 < a := by linarith
    have pb : 0 < b := by linarith
    have pc : 0 < c := by linarith
    have eq₁ : B-A-(C-A) = B-C := by abel
    have eq₂ : B-C-(A-C) = B-A := by abel
    have eq₃ : ‖A-C‖ = b := norm_sub_rev _ _
    have g₁ := geom (B-A) (C-A) t pb pc ha
    have g₂ := geom (B-C) (A-C) s (eq₃.symm ▸ pb) pa hb
    rw [eq₁] at g₁
    rw [eq₂, eq₃] at g₂
    let v : Poly →+* ℝ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) ![a,b,c,t,s]
    have hd : sl Direct := direct_poly _ _ _ _ _
    have hn := direct_sound hd v (by
      simp only [v, positives, List.mem_cons, List.not_mem_nil, or_false]
      intro g hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [map_add, map_sub, map_one, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      all_goals first | assumption | linarith)
      (by
        have hc' : cevian a b c t = cevian c b a s := g₁.2.trans ((congrArg (· ^ 2) he).trans g₂.2.symm)
        simpa [v, equations, bisector, cevian, a, b, c, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four] using
          And.intro g₁.1 (And.intro g₂.1 (sub_eq_zero.mpr hc')))
    have hn' : c - a = 0 := by
      simpa [v, Matrix.cons_val_two] using hn
    exact sub_eq_zero.mp hn'
