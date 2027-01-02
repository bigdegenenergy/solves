import OMAStatements.S_mo_422879_c2

open OMA.S_mo_422879_c2

namespace OMA
open scoped BigOperators
open Topology

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]

private theorem pull_boundary (f : C(Y, X)) (n : ℕ) (c : Co X R n)
    (h : Boundary n c) : Boundary n (pull f c) := by
  cases n with
  | zero => exact fun s => h (f.comp s)
  | succ n =>
    obtain ⟨b, hb⟩ := h
    exact ⟨pull f b, fun s => hb (f.comp s)⟩

private abbrev diagram (n : ℕ) (U : Set (Sing Y (n+1))) : Diagram (n+1) :=
  ⟨U, fun a i b j => a.val.comp (face i) = b.val.comp (face j)⟩

private def diagramMap (n : ℕ) (U : Set (Sing Y (n+1))) :
    C(Space (diagram n U), Y) :=
  ⟨Quot.lift (fun x => x.1.val x.2) (by
      rintro x y ⟨i,j,t,h,hi,hj⟩
      change x.1.val x.2 = y.1.val y.2
      rw [hi,hj]
      exact DFunLike.congr_fun h t),
    continuous_quot_lift _ (continuous_sigma fun a => a.val.continuous)⟩

private theorem extend_faces (n : ℕ) (U : Set (Sing Y (n+1)))
    (b : (diagram n U).A → Fin (n+2) → R)
    (hb : ∀ a i a' j, (diagram n U).seam a i a' j → b a i = b a' j) :
    ∃ d : Co Y R n, ∀ a i, d (a.val.comp (face i)) = b a i := by
  classical
  let H (s : Sing Y n) := ∃ p : U × Fin (n+2), p.1.val.comp (face p.2) = s
  refine ⟨fun s => if h : H s then b h.choose.1 h.choose.2 else 0, ?_⟩
  intro a i
  have h : H (a.val.comp (face i)) := ⟨(a,i), rfl⟩
  change (if h : H (a.val.comp (face i)) then b h.choose.1 h.choose.2 else 0) = _
  rw [dif_pos h]
  exact hb _ _ _ _ h.choose_spec

private theorem finite_detect {R : Type} [Field R] (n : ℕ)
    (c : Co Y R (n+1)) (hc : ¬ Boundary (n+1) c) :
    ∃ U : Finset (Sing Y (n+1)), ∀ d : Co Y R n, ∃ a ∈ U, cob d a ≠ c a := by
  classical
  let D : (Sing Y (n+1) →₀ R) →ₗ[R] (Sing Y n →₀ R) :=
    Finsupp.linearCombination R (fun a => ∑ i : Fin (n+2),
      (-1 : R)^i.val • Finsupp.single (a.comp (face i)) (1 : R))
  let L : (Sing Y (n+1) →₀ R) →ₗ[R] R := Finsupp.linearCombination R c
  have row (d : Co Y R n) (a : Sing Y (n+1)) :
      Finsupp.linearCombination R d (D (Finsupp.single a 1)) = cob d a := by
    simp [D, cob, Finsupp.linearCombination_single]
  have h : ¬ LinearMap.ker D ≤ LinearMap.ker L := by
    intro h
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
      (K := R) (V := D.range) (V' := Sing Y n →₀ R) D.range.subtype (by simp)
    let E : (Sing Y n →₀ R) →ₗ[R] R :=
      ((Submodule.liftQ (LinearMap.ker D) L h).comp
        D.quotKerEquivRange.symm.toLinearMap).comp p
    have he (v : Sing Y (n+1) →₀ R) : E (D v) = L v := by
      let w : D.range := ⟨D v, ⟨v,rfl⟩⟩
      have hpw : p (D v) = w := DFunLike.congr_fun hp w
      change D.ker.liftQ L h (D.quotKerEquivRange.symm (p (D v))) = _
      rw [hpw]
      exact (congrArg (D.ker.liftQ L h)
        (D.quotKerEquivRange_symm_apply_image v w.property)).trans rfl
    refine hc ⟨fun s => E (Finsupp.single s 1), fun a => ?_⟩
    simpa only [D, L, cob, Finsupp.linearCombination_single, one_smul,
      map_sum, map_smul, smul_eq_mul, one_mul] using he (Finsupp.single a 1)
  have hex : ∃ v, v ∈ LinearMap.ker D ∧ v ∉ LinearMap.ker L := by
    by_contra! hn
    exact h hn
  obtain ⟨v, hv, hv'⟩ := hex
  refine ⟨v.support, fun d => ?_⟩
  by_contra! hd
  have hzero : Finsupp.linearCombination R d (D v) = 0 := by
    rw [LinearMap.mem_ker.mp hv, map_zero]
  apply hv'
  apply LinearMap.mem_ker.mpr
  rw [← hzero]
  have he := Finsupp.sum_single v
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, row,
    Finsupp.linearCombination_single, one_smul, hd a ha]

private theorem diagram_detect (f : C(Y,X)) (z : Total X R) (n : ℕ)
    (h : ¬ Boundary n (pull f (z n))) :
    ∃ P : Diagram n, ∃ k : C(Space P,Y), (IsField R → Finite P.A) ∧
      Detects P (pull (f.comp k) (z n)) := by
  classical
  cases n with
  | zero =>
    obtain ⟨s, hs⟩ := not_forall.mp h
    let P : Diagram 0 := ⟨Unit, fun _ _ _ _ => False⟩
    let k : C(Space P,Y) :=
      ⟨Quot.lift (fun x => s x.2) (by intro x y h; exact False.elim h),
        continuous_quot_lift _ (continuous_sigma fun _ => s.continuous)⟩
    exact ⟨P,k,fun _ => inferInstance,(),hs⟩
  | succ n =>
    let c := pull f (z (n+1))
    have build (U : Set (Sing Y (n+1)))
        (hu : IsField R → Finite U)
        (hd : ∀ d : Co Y R n, ∃ a : U, cob d a.val ≠ c a.val) :
        ∃ P : Diagram (n+1), ∃ k : C(Space P,Y), (IsField R → Finite P.A) ∧
          Detects P (pull (f.comp k) (z (n+1))) := by
      refine ⟨diagram n U, diagramMap n U, hu, ?_⟩
      rintro ⟨b,hb,he⟩
      obtain ⟨d,dd⟩ := extend_faces n U b hb
      obtain ⟨a,ha⟩ := hd d
      apply ha
      unfold cob
      simp_rw [dd a]
      exact he a
    by_cases hf : IsField R
    · letI : Field R := hf.toField
      obtain ⟨U,hU⟩ := finite_detect n c h
      exact build (U : Set (Sing Y (n+1))) (fun _ => inferInstance)
        (fun d => let ⟨a,ha,hne⟩ := hU d; ⟨⟨a,ha⟩,hne⟩)
    · refine build Set.univ (fun h => (hf h).elim) (fun d => ?_)
      obtain ⟨a,ha⟩ := not_forall.mp (fun hd => h ⟨d,hd⟩)
      exact ⟨⟨a, trivial⟩,ha⟩

private theorem detects_nonboundary {n : ℕ} (P : Diagram n) (c : Co (Space P) R n)
    (h : Detects P c) : ¬ Boundary n c := by
  cases n with
  | zero => exact fun b => let ⟨a,ha⟩ := h; ha (b (cell P a))
  | succ n =>
    rintro ⟨d,hd⟩
    apply h
    refine ⟨fun a i => d ((cell P a).comp (face i)), ?_, fun a => hd (cell P a)⟩
    intro a i b j h
    apply congrArg d
    apply ContinuousMap.ext
    intro t
    exact Quot.sound ⟨i,j,t,h,rfl,rfl⟩

variable {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]

private theorem singular_sigma (n : ℕ) (s : Sing (Σ j, T j) n) :
    ∃ (j : J) (t : Sing (T j) n), (⟨Sigma.mk j, continuous_sigmaMk⟩ : C(T j, Σ j, T j)).comp t = s := by
  letI : TopologicalSpace J := ⊥
  letI : DiscreteTopology J := ⟨rfl⟩
  have hs : Continuous (fun x => (s x).1) :=
    (continuous_sigma fun _ => continuous_const).comp s.continuous
  let x : Simplex n := Classical.choice inferInstance
  let j := (s x).1
  have hj (y : Simplex n) : (s y).1 = j :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Simplex n)) hs
  have cast_eq (w : Σ j, T j) (h : w.1 = j) : Sigma.mk j (h ▸ w.2) = w := by
    cases w with
    | mk i v =>
      change i = j at h
      subst i
      rfl
  let u (y : Simplex n) : T j := hj y ▸ (s y).2
  have hu (y : Simplex n) : Sigma.mk j (u y) = s y := cast_eq (s y) (hj y)
  refine ⟨j, ⟨u, ?_⟩, ContinuousMap.ext hu⟩
  apply (IsEmbedding.sigmaMk (i := j)).continuous_iff.mpr
  change Continuous (fun y => Sigma.mk j (u y))
  rw [funext hu]
  exact s.continuous

private theorem sigma_boundary (f : ∀ j, C(T j, X)) (n : ℕ) (c : Co X R n)
    (h : ∀ j, Boundary n (pull (f j) c)) :
    Boundary n (pull (⟨fun x => f x.1 x.2, continuous_sigma fun j => (f j).continuous⟩ :
      C((Σ j, T j), X)) c) := by
  classical
  let inc (j : J) : C(T j, Σ j, T j) := ⟨Sigma.mk j, continuous_sigmaMk⟩
  cases n with
  | zero =>
    intro s
    obtain ⟨j,t,rfl⟩ := singular_sigma 0 s
    exact h j t
  | succ n =>
    choose b hb using h
    choose j t ht using (fun s => singular_sigma n (T := T) s)
    refine ⟨fun s => b (j s) (t s), ?_⟩
    have agree (k i : J) (v : Sing (T k) n) (u : Sing (T i) n)
        (hv : (inc k).comp v = (inc i).comp u) : b k v = b i u := by
      have hki : k = i := congrArg Sigma.fst
        (DFunLike.congr_fun hv (Classical.choice inferInstance))
      subst k
      apply congrArg (b i)
      apply ContinuousMap.ext
      intro x
      exact (IsEmbedding.sigmaMk (i := i)).injective (DFunLike.congr_fun hv x)
    intro s
    obtain ⟨i,u,rfl⟩ := singular_sigma (n+1) s
    refine Eq.trans ?_ (hb i u)
    unfold cob
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg ((-1 : R)^a.val * ·)
    let v := u.comp (face a)
    exact agree (j ((inc i).comp v)) i (t ((inc i).comp v)) v (ht _)

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_422879_c2.main := by
  classical
  intro R _ X _ I
  constructor
  · rintro ⟨Y, _, f, hf⟩ z hz hzi
    have hn : ¬ Vanishes f z := fun h => hzi ((hf z hz).mpr h)
    obtain ⟨n, hn⟩ := not_forall.mp hn
    obtain ⟨P,k,hP,hd⟩ := diagram_detect f z n hn
    exact ⟨n,P,f.comp k,hP,fun w hw m =>
      pull_boundary k m _ ((hf w (I.cycles w hw)).mp hw m),hd⟩
  · intro h
    let J := {z : Total X R // Represents z ∧ z ∉ I.carrier}
    have hh (j : J) := h j.1 j.2.1 j.2.2
    choose n P g hf hw hd using hh
    let T (j : J) := Space (P j)
    let f : C((Σ j, T j), X) :=
      ⟨fun x => g x.1 x.2, continuous_sigma fun j => (g j).continuous⟩
    refine ⟨Σ j, T j, inferInstance, f, fun z hz => ⟨?_,?_⟩⟩
    · exact fun hzI m => sigma_boundary g m (z m) (fun j => hw j z hzI m)
    · intro hv
      by_contra hzI
      let j : J := ⟨z,hz,hzI⟩
      let inc : C(T j, Σ j, T j) := ⟨Sigma.mk j, continuous_sigmaMk⟩
      exact detects_nonboundary (P j) _ (hd j) (pull_boundary inc (n j) _ (hv (n j)))

