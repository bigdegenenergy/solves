import OMAStatements.S_oeis_a278992_c3

/-!
Proof of OMA.S_oeis_a278992_c3.main (OEIS A278992 D-finite recurrence for simple labeled
chord diagrams with n chords).

Reference: E. Krasko and A. Omelchenko, Enumeration of Chord Diagrams without Loops
and Parallel Chords, Electronic Journal of Combinatorics 24(3) (2017), P3.43.

Overview:
1. Combinatorics of linear diagrams (matchings on Fin (2 * m)):
   We count loops and linear parallel pairs and establish the insertion bijection
   LinearDiagram (n + 1) × Fin (2 * n + 3) ≃ LinearDiagram (n + 2), yielding the
   three-term recurrence for the factorial moments B(n, r, s) and their exact closed form.
2. Inclusion-exclusion recovers the count of simple linear diagrams with n + 1 chords
   as a binomial transform of the loopless linear counts L(m), which satisfy
   L(m + 2) = (2 * m + 3) * L(m + 1) + L(m).
3. Two combinatorial bijections glue simple linear diagrams into simple chord diagrams:
   barQ(n) + barQ(n - 1) = barA(n - 1) and a(n) + a(n - 1) = barQ(n) for n ≥ 2.
4. Analytic bridge: we show L(m) = iteratedDeriv m φ 0 and deduce (a n : ℝ) = iteratedDeriv n egf 0
   for all n ≥ 1.
5. The fourth-order recurrence for iteratedDeriv n egf 0 reuses the derivative-jet proof
   from oeis-a278992-c2.
-/

open OMA.S_oeis_a278992_c3 Filter
open scoped ContDiff Topology

namespace OMA.P_oeis_a278992_c3

open Classical
noncomputable section

/-! Part 1: Basic vertex insertion/deletion and matching operations -/

private def insPt {m : ℕ} (p : Fin (m + 1)) (x : Fin m) : Fin (m + 1) :=
  if h : x.1 < p.1 then ⟨x.1, by omega⟩ else ⟨x.1 + 1, by omega⟩

private def delPt {m : ℕ} (p x : Fin (m + 1)) (hx : x ≠ p) : Fin m :=
  if h : x.1 < p.1 then ⟨x.1, by omega⟩
  else ⟨x.1 - 1, by have : x.1 ≠ p.1 := fun h' => hx (Fin.ext h'); omega⟩

private lemma insPt_val {m : ℕ} (p : Fin (m + 1)) (x : Fin m) :
    (insPt p x).1 = if x.1 < p.1 then x.1 else x.1 + 1 := by
  unfold insPt; split_ifs <;> rfl

private lemma delPt_val {m : ℕ} (p x : Fin (m + 1)) (hx : x ≠ p) :
    (delPt p x hx).1 = if x.1 < p.1 then x.1 else x.1 - 1 := by
  unfold delPt; split_ifs <;> rfl

private lemma insPt_ne {m : ℕ} (p : Fin (m + 1)) (x : Fin m) : insPt p x ≠ p := by
  intro h
  have hv : (insPt p x).1 = p.1 := congrArg Fin.val h
  rw [insPt_val] at hv
  split_ifs at hv <;> omega

private lemma delPt_insPt {m : ℕ} (p : Fin (m + 1)) (x : Fin m) :
    delPt p (insPt p x) (insPt_ne p x) = x := by
  ext
  rw [delPt_val, insPt_val]
  split_ifs <;> omega

private lemma insPt_delPt {m : ℕ} (p x : Fin (m + 1)) (hx : x ≠ p) :
    insPt p (delPt p x hx) = x := by
  have hne : x.1 ≠ p.1 := fun h => hx (Fin.ext h)
  ext
  rw [insPt_val, delPt_val]
  split_ifs <;> omega

private lemma insPt_injective {m : ℕ} (p : Fin (m + 1)) : Function.Injective (insPt p) := by
  intro x y h
  have hv : (insPt p x).1 = (insPt p y).1 := congrArg Fin.val h
  rw [insPt_val, insPt_val] at hv
  ext
  split_ifs at hv <;> omega

private lemma insPt_lt_iff {m : ℕ} (p : Fin (m + 1)) (x y : Fin m) :
    insPt p x < insPt p y ↔ x < y := by
  simp only [Fin.lt_def, insPt_val]
  split_ifs <;> omega

private lemma insPt_adj {m : ℕ} (p : Fin (m + 1)) (x y : Fin m) :
    (insPt p x).1 + 1 = (insPt p y).1 ↔ x.1 + 1 = y.1 ∧ y.1 ≠ p.1 := by
  rw [insPt_val, insPt_val]
  split_ifs <;> omega

private def insMap {m : ℕ} (f : Fin m → Fin m) (p : Fin (m + 1)) (x : Fin (m + 2)) :
    Fin (m + 2) :=
  if hlast : x.1 = m + 1 then ⟨p.1, by omega⟩
  else if hp : x.1 = p.1 then ⟨m + 1, by omega⟩
  else
    let x' : Fin m := delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h))
    ⟨(insPt p (f x')).1, by omega⟩

private lemma insMap_last_val {m : ℕ} (f : Fin m → Fin m) (p : Fin (m + 1))
    (x : Fin (m + 2)) (hx : x.1 = m + 1) : (insMap f p x).1 = p.1 := by
  simp [insMap, hx]

private lemma insMap_p_val {m : ℕ} (f : Fin m → Fin m) (p : Fin (m + 1))
    (x : Fin (m + 2)) (hx : x.1 = p.1) : (insMap f p x).1 = m + 1 := by
  have hp1 : p.1 ≠ m + 1 := by omega
  simp [insMap, hx, hp1]

private lemma insMap_insPt_val {m : ℕ} (f : Fin m → Fin m) (p : Fin (m + 1))
    (u : Fin m) (x : Fin (m + 2)) (hx : x.1 = (insPt p u).1) :
    (insMap f p x).1 = (insPt p (f u)).1 := by
  have h1 : x.1 ≠ m + 1 := by have := (insPt p u).2; omega
  have h2 : x.1 ≠ p.1 := fun h => insPt_ne p u (Fin.ext (by omega))
  simp only [insMap, h1, h2, ↓reduceDIte]
  have hdel : delPt p ⟨x.1, by omega⟩ (fun h => h2 (congrArg Fin.val h)) = u := by
    ext
    have h0 := congrArg Fin.val (delPt_insPt p u)
    rw [delPt_val] at h0 ⊢
    simp [hx] at h0 ⊢
    exact h0
  rw [hdel]

private lemma insMap_invol {m : ℕ} {f : Fin m → Fin m} (hf : ∀ i, f (f i) = i)
    (p : Fin (m + 1)) (x : Fin (m + 2)) :
    insMap f p (insMap f p x) = x := by
  ext
  by_cases hlast : x.1 = m + 1
  · have h1 := insMap_last_val f p x hlast
    rw [insMap_p_val f p (insMap f p x) h1, hlast]
  · by_cases hp : x.1 = p.1
    · have h1 := insMap_p_val f p x hp
      rw [insMap_last_val f p (insMap f p x) h1, hp]
    · set u : Fin m := delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h))
      have hxu : x.1 = (insPt p u).1 :=
        (congrArg Fin.val (insPt_delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h)))).symm
      have h1 := insMap_insPt_val f p u x hxu
      have h2 := insMap_insPt_val f p (f u) (insMap f p x) h1
      rw [h2, hf u, ← hxu]

private lemma insMap_no_fixed {m : ℕ} {f : Fin m → Fin m} (hf : ∀ i, f i ≠ i)
    (p : Fin (m + 1)) (x : Fin (m + 2)) :
    insMap f p x ≠ x := by
  intro h
  have hv : (insMap f p x).1 = x.1 := congrArg Fin.val h
  by_cases hlast : x.1 = m + 1
  · rw [insMap_last_val f p x hlast] at hv; omega
  · by_cases hp : x.1 = p.1
    · rw [insMap_p_val f p x hp] at hv; omega
    · set u : Fin m := delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h))
      have hxu : x.1 = (insPt p u).1 :=
        (congrArg Fin.val (insPt_delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h)))).symm
      rw [insMap_insPt_val f p u x hxu, hxu] at hv
      exact hf u (insPt_injective p (Fin.ext hv))

private abbrev LinearDiagram (m : ℕ) :=
  { f : Fin (2 * m) → Fin (2 * m) // IsChordDiagram m f }

private def insDiag {m : ℕ} (τ : LinearDiagram m) (p : Fin (2 * m + 1)) :
    LinearDiagram (m + 1) :=
  ⟨insMap τ.1 p, ⟨insMap_invol τ.2.1 p, insMap_no_fixed τ.2.2 p⟩⟩

private def delLastMap {m : ℕ} (g : LinearDiagram (m + 1)) :
    LinearDiagram m × Fin (2 * m + 1) :=
  let plast : Fin (2 * (m + 1)) := g.1 ⟨2 * m + 1, by omega⟩
  have hplast_lt : plast.1 < 2 * m + 1 := by
    have hne := g.2.2 ⟨2 * m + 1, by omega⟩
    have : plast.1 ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
    omega
  let p : Fin (2 * m + 1) := ⟨plast.1, hplast_lt⟩
  let f : Fin (2 * m) → Fin (2 * m) := fun u =>
    let y : Fin (2 * (m + 1)) := g.1 ⟨(insPt p u).1, by omega⟩
    have hy1 : y.1 < 2 * m + 1 := by
      have hne : y ≠ ⟨2 * m + 1, by omega⟩ := by
        intro h
        have h2 := congrArg g.1 h
        rw [g.2.1] at h2
        have hv : (insPt p u).1 = plast.1 := congrArg Fin.val h2
        exact insPt_ne p u (Fin.ext hv)
      have : y.1 ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
      omega
    have hy2 : (⟨y.1, hy1⟩ : Fin (2 * m + 1)) ≠ p := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have h2 : y = plast := Fin.ext hv
      have h3 := congrArg g.1 h2
      rw [g.2.1, g.2.1] at h3
      have hv3 := congrArg Fin.val h3
      dsimp only at hv3
      have := (insPt p u).2
      omega
    delPt p ⟨y.1, hy1⟩ hy2
  have hf_invol : ∀ u, f (f u) = u := by
    intro u
    ext
    dsimp only [f]
    set y : Fin (2 * (m + 1)) := g.1 ⟨(insPt p u).1, by omega⟩
    have hy1 : y.1 < 2 * m + 1 := by
      have hne : y ≠ ⟨2 * m + 1, by omega⟩ := by
        intro h
        have h2 := congrArg g.1 h
        rw [g.2.1] at h2
        have hv2 := congrArg Fin.val h2
        dsimp only at hv2
        exact insPt_ne p u (Fin.ext hv2)
      have : y.1 ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
      omega
    have hy2 : (⟨y.1, hy1⟩ : Fin (2 * m + 1)) ≠ p := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have h2 : y = plast := Fin.ext hv
      have h3 := congrArg g.1 h2
      rw [g.2.1, g.2.1] at h3
      have hv3 := congrArg Fin.val h3
      dsimp only at hv3
      have := (insPt p u).2
      omega
    have hins : (insPt p (delPt p ⟨y.1, hy1⟩ hy2)).1 = y.1 :=
      congrArg Fin.val (insPt_delPt p ⟨y.1, hy1⟩ hy2)
    have hgy : g.1 ⟨(insPt p (delPt p ⟨y.1, hy1⟩ hy2)).1, by omega⟩ = ⟨(insPt p u).1, by omega⟩ := by
      have heq : (⟨(insPt p (delPt p ⟨y.1, hy1⟩ hy2)).1, by omega⟩ : Fin (2 * (m + 1))) = y :=
        Fin.ext hins
      rw [heq]
      exact g.2.1 _
    have hgyv : (g.1 ⟨(insPt p (delPt p ⟨y.1, hy1⟩ hy2)).1, by omega⟩).1 = (insPt p u).1 :=
      congrArg Fin.val hgy
    change (delPt p ⟨(g.1 ⟨(insPt p (delPt p ⟨y.1, hy1⟩ hy2)).1, by omega⟩).1, _⟩ _).1 = u.1
    rw [delPt_val, hgyv, ← delPt_val p (insPt p u) (insPt_ne p u), delPt_insPt]
  have hf_nf : ∀ u, f u ≠ u := by
    intro u h
    have h1 : (insPt p (f u)).1 = (insPt p u).1 := congrArg (fun z => (insPt p z).1) h
    dsimp only [f] at h1
    rw [congrArg Fin.val (insPt_delPt p _ _)] at h1
    exact g.2.2 ⟨(insPt p u).1, by omega⟩ (Fin.ext h1)
  (⟨f, ⟨hf_invol, hf_nf⟩⟩, p)

private def insertRightEquiv (m : ℕ) :
    LinearDiagram m × Fin (2 * m + 1) ≃ LinearDiagram (m + 1) where
  toFun := fun x => insDiag x.1 x.2
  invFun := delLastMap
  left_inv := by
    rintro ⟨τ, p⟩
    apply Prod.ext
    · ext u : 2
      apply Fin.ext
      dsimp only [delLastMap, insDiag]
      have hp : (insMap τ.1 p ⟨2 * m + 1, by omega⟩).1 = p.1 :=
        insMap_last_val τ.1 p ⟨2 * m + 1, by omega⟩ rfl
      have hpe : (⟨(insMap τ.1 p ⟨2 * m + 1, by omega⟩).1, by omega⟩ : Fin (2 * m + 1)) = p :=
        Fin.ext hp
      rw [delPt_val]
      have hval : (insMap τ.1 p
          ⟨(insPt ⟨(insMap τ.1 p ⟨2 * m + 1, by omega⟩).1, by omega⟩ u).1, by omega⟩).1 =
          (insPt p (τ.1 u)).1 := by
        apply insMap_insPt_val τ.1 p u
        simp [hpe]
      rw [hval]
      simp only [hp]
      rw [← delPt_val p (insPt p (τ.1 u)) (insPt_ne p (τ.1 u)), delPt_insPt]
    · ext
      dsimp only [delLastMap, insDiag]
      exact insMap_last_val τ.1 p ⟨2 * m + 1, by omega⟩ rfl
  right_inv := by
    intro g
    ext x : 2
    apply Fin.ext
    dsimp only [delLastMap, insDiag]
    set plast : Fin (2 * (m + 1)) := g.1 ⟨2 * m + 1, by omega⟩
    have hplast_lt : plast.1 < 2 * m + 1 := by
      have hne := g.2.2 ⟨2 * m + 1, by omega⟩
      have : plast.1 ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
      omega
    set p : Fin (2 * m + 1) := ⟨plast.1, hplast_lt⟩
    by_cases hlast : x.1 = 2 * m + 1
    · rw [insMap_last_val _ p x hlast]
      have hx : x = ⟨2 * m + 1, by omega⟩ := Fin.ext hlast
      rw [hx]
    · by_cases hp : x.1 = p.1
      · rw [insMap_p_val _ p x hp]
        have hx : x = plast := Fin.ext hp
        rw [hx]
        exact (congrArg Fin.val (g.2.1 ⟨2 * m + 1, by omega⟩)).symm
      · have hne_p : (⟨x.1, by omega⟩ : Fin (2 * m + 1)) ≠ p := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; exact hp hv
        set u : Fin (2 * m) := delPt p ⟨x.1, by omega⟩ hne_p
        have hxu : x.1 = (insPt p u).1 :=
          (congrArg Fin.val (insPt_delPt p ⟨x.1, by omega⟩ hne_p)).symm
        rw [insMap_insPt_val _ p u x hxu]
        rw [congrArg Fin.val (insPt_delPt p _ _)]
        have hxe : (⟨(insPt p u).1, by omega⟩ : Fin (2 * (m + 1))) = x := Fin.ext hxu.symm
        change (g.1 ⟨(insPt p u).1, by omega⟩).1 = (g.1 x).1
        rw [hxe]

/-! Part 2: Loops and linear parallel pairs -/

private def loopSet {m : ℕ} (f : Fin (2 * m) → Fin (2 * m)) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i => (f i).1 = i.1 + 1

private def parSet {m : ℕ} (f : Fin (2 * m) → Fin (2 * m)) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i =>
    i.1 + 1 < (f i).1 ∧ ∃ h : i.1 + 1 < 2 * m, (f ⟨i.1 + 1, h⟩).1 + 1 = (f i).1

private lemma mem_loopSet {m : ℕ} {f : Fin (2 * m) → Fin (2 * m)} {i : Fin (2 * m)} :
    i ∈ loopSet f ↔ (f i).1 = i.1 + 1 := by
  simp [loopSet]

private lemma mem_parSet {m : ℕ} {f : Fin (2 * m) → Fin (2 * m)} {i : Fin (2 * m)} :
    i ∈ parSet f ↔
      i.1 + 1 < (f i).1 ∧ ∃ h : i.1 + 1 < 2 * m, (f ⟨i.1 + 1, h⟩).1 + 1 = (f i).1 := by
  simp [parSet]

private def numLoops {m : ℕ} (τ : LinearDiagram m) : ℕ := (loopSet τ.1).card
private def numPar {m : ℕ} (τ : LinearDiagram m) : ℕ := (parSet τ.1).card

private lemma loopSet_insDiag {m : ℕ} (τ : LinearDiagram m) (p : Fin (2 * m + 1)) :
    loopSet (insDiag τ p).1 =
      (if p.1 = 2 * m then {⟨2 * m, by omega⟩} else ∅) ∪
      ((loopSet τ.1).filter (fun u => u.1 + 1 ≠ p.1)).image
        (fun u => (⟨(insPt p u).1, by omega⟩ : Fin (2 * (m + 1)))) := by
  ext x
  rw [mem_loopSet, Finset.mem_union, Finset.mem_image]
  simp only [insDiag, Finset.mem_filter, mem_loopSet]
  constructor
  · intro hx
    by_cases hlast : x.1 = 2 * m + 1
    · have := (insMap τ.1 p x).2; omega
    · by_cases hp : x.1 = p.1
      · rw [insMap_p_val τ.1 p x hp] at hx
        have hpm : p.1 = 2 * m := by omega
        left
        simp only [hpm, ↓reduceIte, Finset.mem_singleton]
        ext; dsimp only; omega
      · right
        set u : Fin (2 * m) := delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h))
        have hxu : x.1 = (insPt p u).1 :=
          (congrArg Fin.val (insPt_delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h)))).symm
        rw [insMap_insPt_val τ.1 p u x hxu, hxu] at hx
        have hadj := (insPt_adj p u (τ.1 u)).mp hx.symm
        exact ⟨u, ⟨hadj.1.symm, by omega⟩, Fin.ext hxu.symm⟩
  · rintro (hleft | ⟨u, ⟨hu1, hu2⟩, rfl⟩)
    · split_ifs at hleft with hpm
      · simp only [Finset.mem_singleton] at hleft
        subst hleft
        rw [insMap_p_val τ.1 p ⟨2 * m, by omega⟩ hpm.symm]
      · simp at hleft
    · rw [insMap_insPt_val τ.1 p u ⟨(insPt p u).1, by omega⟩ rfl]
      exact ((insPt_adj p u (τ.1 u)).mpr ⟨hu1.symm, by omega⟩).symm

private lemma parSet_insDiag {m : ℕ} (hm : 1 ≤ m) (τ : LinearDiagram m) (p : Fin (2 * m + 1)) :
    parSet (insDiag τ p).1 =
      (if p.1 = (τ.1 ⟨2 * m - 1, by omega⟩).1 then {⟨p.1, by omega⟩} else ∅) ∪
      ((parSet τ.1).filter (fun u => u.1 + 1 ≠ p.1 ∧ (τ.1 u).1 ≠ p.1)).image
        (fun u => (⟨(insPt p u).1, by omega⟩ : Fin (2 * (m + 1)))) := by
  ext x
  rw [mem_parSet, Finset.mem_union, Finset.mem_image]
  simp only [insDiag, Finset.mem_filter, mem_parSet]
  constructor
  · rintro ⟨hxlt, hxb, hxadj⟩
    by_cases hlast : x.1 = 2 * m + 1
    · omega
    · by_cases hp : x.1 = p.1
      · rw [insMap_p_val τ.1 p x hp] at hxlt hxadj
        have hplt : p.1 < 2 * m := by omega
        have hnext : (⟨x.1 + 1, hxb⟩ : Fin (2 * (m + 1))).1 = (insPt p ⟨p.1, hplt⟩).1 := by
          rw [insPt_val]; simp [hp]
        rw [insMap_insPt_val τ.1 p ⟨p.1, hplt⟩ ⟨x.1 + 1, hxb⟩ hnext] at hxadj
        rw [insPt_val] at hxadj
        have htau : (τ.1 ⟨p.1, hplt⟩).1 = 2 * m - 1 := by
          have := (τ.1 ⟨p.1, hplt⟩).2
          split_ifs at hxadj <;> omega
        have hpeq : p.1 = (τ.1 ⟨2 * m - 1, by omega⟩).1 := by
          have h1 : τ.1 ⟨p.1, hplt⟩ = ⟨2 * m - 1, by omega⟩ := Fin.ext htau
          have h2 := congrArg τ.1 h1
          rw [τ.2.1] at h2
          exact congrArg Fin.val h2
        left
        simp only [hpeq, ↓reduceIte, Finset.mem_singleton]
        ext; dsimp only; omega
      · right
        set u : Fin (2 * m) := delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h))
        have hxu : x.1 = (insPt p u).1 :=
          (congrArg Fin.val (insPt_delPt p ⟨x.1, by omega⟩ (fun h => hp (congrArg Fin.val h)))).symm
        rw [insMap_insPt_val τ.1 p u x hxu] at hxlt hxadj
        have hx1_ne_last : x.1 + 1 ≠ 2 * m + 1 := by
          have := (insPt p (τ.1 u)).2; omega
        have hx1_ne_p : x.1 + 1 ≠ p.1 := by
          intro hxp1
          rw [insMap_p_val τ.1 p ⟨x.1 + 1, hxb⟩ hxp1] at hxadj
          have := (insPt p (τ.1 u)).2; omega
        set v : Fin (2 * m) := delPt p ⟨x.1 + 1, by omega⟩ (fun h => hx1_ne_p (congrArg Fin.val h))
        have hxv : (⟨x.1 + 1, hxb⟩ : Fin (2 * (m + 1))).1 = (insPt p v).1 :=
          (congrArg Fin.val (insPt_delPt p ⟨x.1 + 1, by omega⟩ (fun h => hx1_ne_p (congrArg Fin.val h)))).symm
        rw [insMap_insPt_val τ.1 p v ⟨x.1 + 1, hxb⟩ hxv] at hxadj
        have hadj1 : (insPt p u).1 + 1 = (insPt p v).1 := by
          dsimp only at hxv; omega
        have h1 := (insPt_adj p u v).mp hadj1
        have h2 := (insPt_adj p (τ.1 v) (τ.1 u)).mp hxadj
        have hv_lt : v < τ.1 u := by
          rw [← insPt_lt_iff p, Fin.lt_def]
          omega
        have hv_eq' : v = ⟨u.1 + 1, by omega⟩ := Fin.ext h1.1.symm
        refine ⟨u, ⟨⟨?_, ⟨by omega, ?_⟩⟩, ⟨by omega, h2.2⟩⟩, Fin.ext hxu.symm⟩
        · have : v.1 < (τ.1 u).1 := hv_lt; omega
        · rw [← hv_eq']; exact h2.1
  · rintro (hleft | ⟨u, ⟨⟨hult, hu1, huadj⟩, ⟨hne1, hne2⟩⟩, rfl⟩)
    · split_ifs at hleft with hpeq
      · simp only [Finset.mem_singleton] at hleft
        subst hleft
        have hplt : p.1 < 2 * m - 1 := by
          have hne := τ.2.2 ⟨2 * m - 1, by omega⟩
          have : (τ.1 ⟨2 * m - 1, by omega⟩).1 ≠ 2 * m - 1 := fun h => hne (Fin.ext h)
          have := (τ.1 ⟨2 * m - 1, by omega⟩).2
          omega
        rw [insMap_p_val τ.1 p ⟨p.1, by omega⟩ rfl]
        refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
        have hnext : (⟨p.1 + 1, by omega⟩ : Fin (2 * (m + 1))).1 = (insPt p ⟨p.1, by omega⟩).1 := by
          rw [insPt_val]; simp
        rw [insMap_insPt_val τ.1 p ⟨p.1, by omega⟩ ⟨p.1 + 1, by omega⟩ hnext]
        have htau : τ.1 ⟨p.1, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by
          have h1 : (⟨p.1, by omega⟩ : Fin (2 * m)) = τ.1 ⟨2 * m - 1, by omega⟩ := Fin.ext hpeq
          rw [h1, τ.2.1]
        rw [htau, insPt_val]
        dsimp only
        split_ifs <;> omega
      · simp at hleft
    · rw [insMap_insPt_val τ.1 p u ⟨(insPt p u).1, by omega⟩ rfl]
      set v : Fin (2 * m) := ⟨u.1 + 1, hu1⟩
      have hadj1 : (insPt p u).1 + 1 = (insPt p v).1 :=
        (insPt_adj p u v).mpr ⟨rfl, hne1⟩
      have hadj2 : (insPt p (τ.1 v)).1 + 1 = (insPt p (τ.1 u)).1 :=
        (insPt_adj p (τ.1 v) (τ.1 u)).mpr ⟨huadj, hne2⟩
      have hv_lt : (insPt p v).1 < (insPt p (τ.1 u)).1 :=
        (insPt_lt_iff p v (τ.1 u)).mpr hult
      refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
      rw [insMap_insPt_val τ.1 p v ⟨(insPt p u).1 + 1, by omega⟩ hadj1]
      exact hadj2

/-! Part 3: Factorial moments B(n, r, s) and their three-term recurrence -/

private def B (n r s : ℕ) : ℕ :=
  ∑ τ : LinearDiagram (n + 1), (numLoops τ).choose r * (numPar τ).choose s

private lemma choose_sub_mul (N r : ℕ) (h : r ≤ N) :
    (N - r) * N.choose r = N * (N - 1).choose r := by
  cases N with
  | zero =>
    have hr : r = 0 := by omega
    subst hr; simp
  | succ N =>
    simp only [Nat.add_sub_cancel]
    by_cases hle : r ≤ N
    · have hfac := Nat.choose_mul_factorial_mul_factorial hle
      have hfac2 := Nat.choose_mul_factorial_mul_factorial h
      have hsub : N + 1 - r = (N - r) + 1 := by omega
      rw [hsub] at hfac2 ⊢
      have hpos : 0 < r.factorial * (N - r).factorial :=
        Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (N - r))
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        (N - r + 1) * (N + 1).choose r * (r.factorial * (N - r).factorial)
            = (N + 1).choose r * r.factorial * ((N - r + 1) * (N - r).factorial) := by ring
        _ = (N + 1).choose r * r.factorial * (N - r + 1).factorial := by rw [Nat.factorial_succ]
        _ = (N + 1).factorial := hfac2
        _ = (N + 1) * N.factorial := Nat.factorial_succ N
        _ = (N + 1) * (N.choose r * r.factorial * (N - r).factorial) := by rw [hfac]
        _ = (N + 1) * N.choose r * (r.factorial * (N - r).factorial) := by ring
    · have heq : r = N + 1 := by omega
      subst heq
      simp

private lemma mul_choose_eq (N r : ℕ) (hr : 1 ≤ r) (h : r ≤ N) :
    r * N.choose r = N * (N - 1).choose (r - 1) := by
  cases N with
  | zero => omega
  | succ N =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.add_sub_cancel]
      have hle : r ≤ N := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial hle
      have hfac2 := Nat.choose_mul_factorial_mul_factorial h
      have hsub : N + 1 - (r + 1) = N - r := by omega
      rw [hsub] at hfac2
      have hpos : 0 < r.factorial * (N - r).factorial :=
        Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (N - r))
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        (r + 1) * (N + 1).choose (r + 1) * (r.factorial * (N - r).factorial)
            = (N + 1).choose (r + 1) * ((r + 1) * r.factorial) * (N - r).factorial := by ring
        _ = (N + 1).choose (r + 1) * (r + 1).factorial * (N - r).factorial := by rw [Nat.factorial_succ]
        _ = (N + 1).factorial := hfac2
        _ = (N + 1) * N.factorial := Nat.factorial_succ N
        _ = (N + 1) * (N.choose r * r.factorial * (N - r).factorial) := by rw [hfac]
        _ = (N + 1) * N.choose r * (r.factorial * (N - r).factorial) := by ring

private lemma choose_mul_pred (k r : ℕ) :
    (k : ℤ) * ((k - 1).choose r : ℤ) = ((k : ℤ) - r) * (k.choose r : ℤ) := by
  cases k with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    by_cases h : r ≤ k + 1
    · have hnat := (choose_sub_mul (k + 1) r h).symm
      simp only [Nat.add_sub_cancel] at hnat
      have hcast : ((k + 1 : ℕ) : ℤ) * (k.choose r : ℤ) =
          (((k + 1 - r : ℕ) : ℤ)) * ((k + 1).choose r : ℤ) := by exact_mod_cast hnat
      rw [Nat.cast_sub h] at hcast
      push_cast at hcast ⊢
      linarith
    · have hgt1 : k + 1 < r := by omega
      have hgt2 : k < r := by omega
      simp [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]

private lemma choose_succ_int (k r : ℕ) :
    ((k + 1).choose r : ℤ) = (k.choose r : ℤ) + (if r = 0 then 0 else (k.choose (r - 1) : ℤ)) := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    ring

private lemma insertRight_sum_pointwise (n r s : ℕ) (τ : LinearDiagram (n + 1)) :
    (∑ p : Fin (2 * n + 3),
      ((numLoops (insDiag τ p)).choose r * (numPar (insDiag τ p)).choose s : ℤ)) =
    (if r = 0 then 0 else ((numLoops τ).choose (r - 1) * (numPar τ).choose s : ℤ)) +
    (if s = 0 then 0 else ((numLoops τ).choose r * (numPar τ).choose (s - 1) : ℤ)) +
    ((2 * n + 3 : ℤ) - r - 2 * s) * ((numLoops τ).choose r * (numPar τ).choose s : ℤ) := by
  set k := numLoops τ
  set l := numPar τ
  let S_newL : Finset (Fin (2 * n + 3)) := {⟨2 * n + 2, by omega⟩}
  let S_newP : Finset (Fin (2 * n + 3)) := {⟨(τ.1 ⟨2 * n + 1, by omega⟩).1, by omega⟩}
  let S_brkL : Finset (Fin (2 * n + 3)) := (loopSet τ.1).image (fun u => ⟨u.1 + 1, by omega⟩)
  let S_brkP1 : Finset (Fin (2 * n + 3)) := (parSet τ.1).image (fun u => ⟨u.1 + 1, by omega⟩)
  let S_brkP2 : Finset (Fin (2 * n + 3)) := (parSet τ.1).image (fun u => ⟨(τ.1 u).1, by omega⟩)
  have hcard_newL : S_newL.card = 1 := Finset.card_singleton _
  have hcard_newP : S_newP.card = 1 := Finset.card_singleton _
  have hcard_brkL : S_brkL.card = k := by
    apply Finset.card_image_of_injective
    intro a b h
    have hv : a.1 + 1 = b.1 + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hcard_brkP1 : S_brkP1.card = l := by
    apply Finset.card_image_of_injective
    intro a b h
    have hv : a.1 + 1 = b.1 + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hcard_brkP2 : S_brkP2.card = l := by
    apply Finset.card_image_of_injective
    intro a b h
    have hv := congrArg Fin.val h
    dsimp only at hv
    have h1 : τ.1 a = τ.1 b := Fin.ext hv
    have h2 := congrArg τ.1 h1
    simpa [τ.2.1] using h2
  have hd_NL_NP : Disjoint S_newL S_newP := by
    rw [Finset.disjoint_singleton]
    intro h
    have hv : 2 * n + 2 = (τ.1 ⟨2 * n + 1, by omega⟩).1 := congrArg Fin.val h
    have := (τ.1 ⟨2 * n + 1, by omega⟩).2
    omega
  have hd_NL_BL : Disjoint S_newL S_brkL := by
    rw [Finset.disjoint_singleton_left]
    simp only [S_brkL, Finset.mem_image, mem_loopSet]
    rintro ⟨u, hu, heq⟩
    have hv : u.1 + 1 = 2 * n + 2 := congrArg Fin.val heq
    have := (τ.1 u).2
    omega
  have hd_NL_BP1 : Disjoint S_newL S_brkP1 := by
    rw [Finset.disjoint_singleton_left]
    simp only [S_brkP1, Finset.mem_image, mem_parSet]
    rintro ⟨u, ⟨hu, _⟩, heq⟩
    have hv : u.1 + 1 = 2 * n + 2 := congrArg Fin.val heq
    have := (τ.1 u).2
    omega
  have hd_NL_BP2 : Disjoint S_newL S_brkP2 := by
    rw [Finset.disjoint_singleton_left]
    simp only [S_brkP2, Finset.mem_image]
    rintro ⟨u, _, heq⟩
    have hv : (τ.1 u).1 = 2 * n + 2 := congrArg Fin.val heq
    have := (τ.1 u).2
    omega
  have hd_NP_BL : Disjoint S_newP S_brkL := by
    rw [Finset.disjoint_singleton_left]
    simp only [S_brkL, Finset.mem_image, mem_loopSet]
    rintro ⟨u, hu, heq⟩
    have hv : u.1 + 1 = (τ.1 ⟨2 * n + 1, by omega⟩).1 := congrArg Fin.val heq
    have h1 : τ.1 u = τ.1 ⟨2 * n + 1, by omega⟩ := Fin.ext (by omega)
    have h2 := congrArg τ.1 h1
    rw [τ.2.1, τ.2.1] at h2
    have hv2 : u.1 = 2 * n + 1 := congrArg Fin.val h2
    have := (τ.1 u).2
    omega
  have hd_NP_BP1 : Disjoint S_newP S_brkP1 := by
    rw [Finset.disjoint_singleton_left]
    simp only [S_brkP1, Finset.mem_image, mem_parSet]
    rintro ⟨u, ⟨_, hu1, huadj⟩, heq⟩
    have hv : u.1 + 1 = (τ.1 ⟨2 * n + 1, by omega⟩).1 := congrArg Fin.val heq
    have h1 : (⟨u.1 + 1, hu1⟩ : Fin (2 * (n + 1))) = τ.1 ⟨2 * n + 1, by omega⟩ := Fin.ext hv
    have h2 := congrArg τ.1 h1
    rw [τ.2.1] at h2
    have h3 : (τ.1 ⟨u.1 + 1, hu1⟩).1 = 2 * n + 1 := congrArg Fin.val h2
    have := (τ.1 u).2
    omega
  have hd_NP_BP2 : Disjoint S_newP S_brkP2 := by
    rw [Finset.disjoint_singleton_left]
    simp only [S_brkP2, Finset.mem_image, mem_parSet]
    rintro ⟨u, ⟨hult, _⟩, heq⟩
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have h1 : τ.1 u = τ.1 ⟨2 * n + 1, by omega⟩ := Fin.ext hv
    have h2 := congrArg τ.1 h1
    rw [τ.2.1, τ.2.1] at h2
    have hv2 : u.1 = 2 * n + 1 := congrArg Fin.val h2
    have := (τ.1 u).2
    omega
  have hd_BL_BP1 : Disjoint S_brkL S_brkP1 := by
    rw [Finset.disjoint_left]
    simp only [S_brkL, S_brkP1, Finset.mem_image, mem_loopSet, mem_parSet]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, ⟨hvlt, _⟩, heq⟩
    have hv : v.1 + 1 = u.1 + 1 := congrArg Fin.val heq
    have huv : u = v := Fin.ext (by omega)
    subst huv
    omega
  have hd_BL_BP2 : Disjoint S_brkL S_brkP2 := by
    rw [Finset.disjoint_left]
    simp only [S_brkL, S_brkP2, Finset.mem_image, mem_loopSet, mem_parSet]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, ⟨hvlt, _⟩, heq⟩
    have hv : (τ.1 v).1 = u.1 + 1 := congrArg Fin.val heq
    have h1 : τ.1 v = τ.1 u := Fin.ext (by omega)
    have h2 := congrArg τ.1 h1
    rw [τ.2.1, τ.2.1] at h2
    subst h2
    omega
  have hd_BP1_BP2 : Disjoint S_brkP1 S_brkP2 := by
    rw [Finset.disjoint_left]
    simp only [S_brkP1, S_brkP2, Finset.mem_image, mem_parSet]
    rintro _ ⟨u, ⟨hult, hu1, huadj⟩, rfl⟩ ⟨v, ⟨hvlt, _⟩, heq⟩
    have hv : (τ.1 v).1 = u.1 + 1 := congrArg Fin.val heq
    have h1 : τ.1 v = ⟨u.1 + 1, hu1⟩ := Fin.ext hv
    have h2 := congrArg τ.1 h1
    rw [τ.2.1] at h2
    have hv_eq : v.1 = (τ.1 ⟨u.1 + 1, hu1⟩).1 := congrArg Fin.val h2
    omega
  have hloop_card : ∀ p : Fin (2 * n + 3),
      numLoops (insDiag τ p) =
        if p ∈ S_newL then k + 1 else if p ∈ S_brkL then k - 1 else k := by
    intro p
    unfold numLoops
    rw [loopSet_insDiag]
    have hinj : Function.Injective (fun u : Fin (2 * (n + 1)) =>
        (⟨(insPt p u).1, by omega⟩ : Fin (2 * (n + 1 + 1)))) := by
      intro a b h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact insPt_injective p (Fin.ext hv)
    by_cases h1 : p ∈ S_newL
    · have hp_eq : p.1 = 2 * (n + 1) := by
        simp only [S_newL, Finset.mem_singleton] at h1
        have hv : p.1 = 2 * n + 2 := congrArg Fin.val h1; omega
      simp only [h1, ↓reduceIte, hp_eq]
      have hfilt : (loopSet τ.1).filter (fun u => u.1 + 1 ≠ 2 * (n + 1)) = loopSet τ.1 := by
        apply Finset.filter_true_of_mem
        intro u hu
        rw [mem_loopSet] at hu
        have := (τ.1 u).2; omega
      rw [hfilt, Finset.card_union_of_disjoint]
      · rw [Finset.card_singleton, Finset.card_image_of_injective _ hinj]
        change 1 + k = k + 1; omega
      · rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨u, _, heq⟩
        have hv : (insPt p u).1 = 2 * (n + 1) := congrArg Fin.val heq
        rw [insPt_val] at hv
        have := u.2; split_ifs at hv <;> omega
    · have hp_ne : p.1 ≠ 2 * (n + 1) := by
        intro h; apply h1; simp only [S_newL, Finset.mem_singleton]; ext; omega
      simp only [h1, ↓reduceIte, hp_ne, Finset.empty_union, Finset.card_image_of_injective _ hinj]
      by_cases h2 : p ∈ S_brkL
      · simp only [h2, ↓reduceIte]
        simp only [S_brkL, Finset.mem_image] at h2
        rcases h2 with ⟨u0, hu0, hpu0⟩
        have hv0 : u0.1 + 1 = p.1 := congrArg Fin.val hpu0
        have hfilt : (loopSet τ.1).filter (fun u => u.1 + 1 ≠ p.1) = (loopSet τ.1).erase u0 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hu, hne⟩
            refine ⟨?_, hu⟩
            intro heq; subst heq; exact hne hv0
          · rintro ⟨hne, hu⟩
            refine ⟨hu, ?_⟩
            intro heq; exact hne (Fin.ext (by omega))
        rw [hfilt, Finset.card_erase_of_mem hu0]
        rfl
      · simp only [h2, ↓reduceIte]
        have hfilt : (loopSet τ.1).filter (fun u => u.1 + 1 ≠ p.1) = loopSet τ.1 := by
          apply Finset.filter_true_of_mem
          intro u hu heq
          apply h2
          simp only [S_brkL, Finset.mem_image]
          exact ⟨u, hu, Fin.ext heq⟩
        rw [hfilt]
        rfl
  have hpar_card : ∀ p : Fin (2 * n + 3),
      numPar (insDiag τ p) =
        if p ∈ S_newP then l + 1 else if p ∈ S_brkP1 ∨ p ∈ S_brkP2 then l - 1 else l := by
    intro p
    unfold numPar
    rw [parSet_insDiag (by omega : 1 ≤ n + 1)]
    have hinj : Function.Injective (fun u : Fin (2 * (n + 1)) =>
        (⟨(insPt p u).1, by omega⟩ : Fin (2 * (n + 1 + 1)))) := by
      intro a b h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact insPt_injective p (Fin.ext hv)
    have hidx : (⟨2 * (n + 1) - 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * n + 1, by omega⟩ := by
      ext; dsimp only; omega
    by_cases h1 : p ∈ S_newP
    · have hp_eq : p.1 = (τ.1 ⟨2 * (n + 1) - 1, by omega⟩).1 := by
        simp only [S_newP, Finset.mem_singleton] at h1
        rw [hidx]; exact congrArg Fin.val h1
      simp only [h1, ↓reduceIte, hp_eq]
      have hfilt : (parSet τ.1).filter (fun u => u.1 + 1 ≠ (τ.1 ⟨2 * (n + 1) - 1, by omega⟩).1 ∧
          (τ.1 u).1 ≠ (τ.1 ⟨2 * (n + 1) - 1, by omega⟩).1) = parSet τ.1 := by
        apply Finset.filter_true_of_mem
        intro u hu
        constructor
        · intro heq
          have : p ∈ S_brkP1 := by
            simp only [S_brkP1, Finset.mem_image]
            exact ⟨u, hu, by ext; dsimp only; omega⟩
          exact Finset.disjoint_left.mp hd_NP_BP1 h1 this
        · intro heq
          have : p ∈ S_brkP2 := by
            simp only [S_brkP2, Finset.mem_image]
            exact ⟨u, hu, by ext; dsimp only; omega⟩
          exact Finset.disjoint_left.mp hd_NP_BP2 h1 this
      rw [hfilt, Finset.card_union_of_disjoint]
      · rw [Finset.card_singleton, Finset.card_image_of_injective _ hinj]
        change 1 + l = l + 1; omega
      · rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨u, _, heq⟩
        have hv : (insPt p u).1 = (τ.1 ⟨2 * (n + 1) - 1, by omega⟩).1 := congrArg Fin.val heq
        exact insPt_ne p u (Fin.ext (by omega))
    · have hp_ne : p.1 ≠ (τ.1 ⟨2 * (n + 1) - 1, by omega⟩).1 := by
        intro h; apply h1; simp only [S_newP, Finset.mem_singleton]
        have htau : τ.1 ⟨2 * (n + 1) - 1, by omega⟩ = τ.1 ⟨2 * n + 1, by omega⟩ :=
          congrArg τ.1 hidx
        ext; dsimp only; rw [h, htau]
      simp only [h1, ↓reduceIte, hp_ne, Finset.empty_union, Finset.card_image_of_injective _ hinj]
      by_cases h2 : p ∈ S_brkP1
      · have hnot2 : p ∉ S_brkP2 := Finset.disjoint_left.mp hd_BP1_BP2 h2
        simp only [h2, true_or, ↓reduceIte]
        simp only [S_brkP1, Finset.mem_image] at h2
        rcases h2 with ⟨u0, hu0, hpu0⟩
        have hv0 : u0.1 + 1 = p.1 := congrArg Fin.val hpu0
        have hfilt : (parSet τ.1).filter (fun u => u.1 + 1 ≠ p.1 ∧ (τ.1 u).1 ≠ p.1) =
            (parSet τ.1).erase u0 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hu, hne1, _⟩
            refine ⟨?_, hu⟩
            intro heq; subst heq; exact hne1 hv0
          · rintro ⟨hne, hu⟩
            refine ⟨hu, ?_, ?_⟩
            · intro heq; exact hne (Fin.ext (by omega))
            · intro heq; apply hnot2
              simp only [S_brkP2, Finset.mem_image]
              exact ⟨u, hu, Fin.ext heq⟩
        rw [hfilt, Finset.card_erase_of_mem hu0]
        rfl
      · by_cases h3 : p ∈ S_brkP2
        · simp only [h3, or_true, ↓reduceIte]
          simp only [S_brkP2, Finset.mem_image] at h3
          rcases h3 with ⟨u0, hu0, hpu0⟩
          have hv0 : (τ.1 u0).1 = p.1 := congrArg Fin.val hpu0
          have hfilt : (parSet τ.1).filter (fun u => u.1 + 1 ≠ p.1 ∧ (τ.1 u).1 ≠ p.1) =
              (parSet τ.1).erase u0 := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hu, _, hne2⟩
              refine ⟨?_, hu⟩
              intro heq; subst heq; exact hne2 hv0
            · rintro ⟨hne, hu⟩
              refine ⟨hu, ?_, ?_⟩
              · intro heq; apply h2
                simp only [S_brkP1, Finset.mem_image]
                exact ⟨u, hu, Fin.ext heq⟩
              · intro heq; apply hne
                have h1' : τ.1 u = τ.1 u0 := Fin.ext (by omega)
                have h2' := congrArg τ.1 h1'
                simpa [τ.2.1] using h2'
          rw [hfilt, Finset.card_erase_of_mem hu0]
          rfl
        · simp only [h2, h3, or_self, ↓reduceIte]
          have hfilt : (parSet τ.1).filter (fun u => u.1 + 1 ≠ p.1 ∧ (τ.1 u).1 ≠ p.1) =
              parSet τ.1 := by
            apply Finset.filter_true_of_mem
            intro u hu
            constructor
            · intro heq; apply h2; simp only [S_brkP1, Finset.mem_image]; exact ⟨u, hu, Fin.ext heq⟩
            · intro heq; apply h3; simp only [S_brkP2, Finset.mem_image]; exact ⟨u, hu, Fin.ext heq⟩
          rw [hfilt]
          rfl
  let U1 := S_newL ∪ S_newP
  let U2 := U1 ∪ S_brkL
  let U3 := U2 ∪ S_brkP1
  let U4 := U3 ∪ S_brkP2
  let Rest := Finset.univ \ U4
  have hU4_sub : U4 ⊆ Finset.univ := Finset.subset_univ _
  have hd_U1_BL : Disjoint U1 S_brkL := Finset.disjoint_union_left.mpr ⟨hd_NL_BL, hd_NP_BL⟩
  have hd_U2_BP1 : Disjoint U2 S_brkP1 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_NL_BP1, hd_NP_BP1⟩, hd_BL_BP1⟩
  have hd_U3_BP2 : Disjoint U3 S_brkP2 :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_NL_BP2, hd_NP_BP2⟩, hd_BL_BP2⟩, hd_BP1_BP2⟩
  have hcard_U4 : U4.card = 2 + k + 2 * l := by
    simp only [U4, U3, U2, U1]
    rw [Finset.card_union_of_disjoint hd_U3_BP2,
        Finset.card_union_of_disjoint hd_U2_BP1,
        Finset.card_union_of_disjoint hd_U1_BL,
        Finset.card_union_of_disjoint hd_NL_NP,
        hcard_newL, hcard_newP, hcard_brkL, hcard_brkP1, hcard_brkP2]
    omega
  have hcard_U4_le : U4.card ≤ 2 * n + 3 := by
    calc U4.card ≤ (Finset.univ : Finset (Fin (2 * n + 3))).card := Finset.card_le_univ _
      _ = 2 * n + 3 := by simp
  have hcard_Rest : (Rest.card : ℤ) = (2 * n + 1 : ℤ) - k - 2 * l := by
    have hr : Rest.card = (Finset.univ : Finset (Fin (2 * n + 3))).card - U4.card := by
      simp [Rest, Finset.card_sdiff]
    have huniv : (Finset.univ : Finset (Fin (2 * n + 3))).card = 2 * n + 3 := by simp
    rw [hr, huniv, Nat.cast_sub hcard_U4_le, hcard_U4]
    push_cast
    ring
  let term : Fin (2 * n + 3) → ℤ := fun p =>
    ((numLoops (insDiag τ p)).choose r * (numPar (insDiag τ p)).choose s : ℤ)
  have hsplit : ∑ p : Fin (2 * n + 3), term p =
      (∑ p ∈ S_newL, term p) + (∑ p ∈ S_newP, term p) +
      (∑ p ∈ S_brkL, term p) + (∑ p ∈ S_brkP1, term p) +
      (∑ p ∈ S_brkP2, term p) + (∑ p ∈ Rest, term p) := by
    have h1 : ∑ p : Fin (2 * n + 3), term p = (∑ p ∈ U4, term p) + (∑ p ∈ Rest, term p) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hU4_sub]
    rw [h1]
    simp only [U4, U3, U2, U1]
    rw [Finset.sum_union hd_U3_BP2, Finset.sum_union hd_U2_BP1,
        Finset.sum_union hd_U1_BL, Finset.sum_union hd_NL_NP]
  have hS1 : ∑ p ∈ S_newL, term p = ((k + 1).choose r : ℤ) * (l.choose s : ℤ) := by
    have : ∀ p ∈ S_newL, term p = ((k + 1).choose r : ℤ) * (l.choose s : ℤ) := by
      intro p hp
      have hnp : p ∉ S_newP := Finset.disjoint_left.mp hd_NL_NP hp
      have hbp1 : p ∉ S_brkP1 := Finset.disjoint_left.mp hd_NL_BP1 hp
      have hbp2 : p ∉ S_brkP2 := Finset.disjoint_left.mp hd_NL_BP2 hp
      simp [term, hloop_card p, hpar_card p, hp, hnp, hbp1, hbp2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard_newL, one_nsmul]
  have hS2 : ∑ p ∈ S_newP, term p = (k.choose r : ℤ) * ((l + 1).choose s : ℤ) := by
    have : ∀ p ∈ S_newP, term p = (k.choose r : ℤ) * ((l + 1).choose s : ℤ) := by
      intro p hp
      have hnl : p ∉ S_newL := Finset.disjoint_right.mp hd_NL_NP hp
      have hbl : p ∉ S_brkL := Finset.disjoint_left.mp hd_NP_BL hp
      simp [term, hloop_card p, hpar_card p, hp, hnl, hbl]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard_newP, one_nsmul]
  have hS3 : ∑ p ∈ S_brkL, term p = (k : ℤ) * (((k - 1).choose r : ℤ) * (l.choose s : ℤ)) := by
    have : ∀ p ∈ S_brkL, term p = ((k - 1).choose r : ℤ) * (l.choose s : ℤ) := by
      intro p hp
      have hnl : p ∉ S_newL := Finset.disjoint_right.mp hd_NL_BL hp
      have hnp : p ∉ S_newP := Finset.disjoint_right.mp hd_NP_BL hp
      have hbp1 : p ∉ S_brkP1 := Finset.disjoint_left.mp hd_BL_BP1 hp
      have hbp2 : p ∉ S_brkP2 := Finset.disjoint_left.mp hd_BL_BP2 hp
      simp [term, hloop_card p, hpar_card p, hp, hnl, hnp, hbp1, hbp2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard_brkL, nsmul_eq_mul]
  have hS4 : ∑ p ∈ S_brkP1, term p = (l : ℤ) * ((k.choose r : ℤ) * ((l - 1).choose s : ℤ)) := by
    have : ∀ p ∈ S_brkP1, term p = (k.choose r : ℤ) * ((l - 1).choose s : ℤ) := by
      intro p hp
      have hnl : p ∉ S_newL := Finset.disjoint_right.mp hd_NL_BP1 hp
      have hnp : p ∉ S_newP := Finset.disjoint_right.mp hd_NP_BP1 hp
      have hbl : p ∉ S_brkL := Finset.disjoint_right.mp hd_BL_BP1 hp
      simp [term, hloop_card p, hpar_card p, hp, hnl, hnp, hbl]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard_brkP1, nsmul_eq_mul]
  have hS5 : ∑ p ∈ S_brkP2, term p = (l : ℤ) * ((k.choose r : ℤ) * ((l - 1).choose s : ℤ)) := by
    have : ∀ p ∈ S_brkP2, term p = (k.choose r : ℤ) * ((l - 1).choose s : ℤ) := by
      intro p hp
      have hnl : p ∉ S_newL := Finset.disjoint_right.mp hd_NL_BP2 hp
      have hnp : p ∉ S_newP := Finset.disjoint_right.mp hd_NP_BP2 hp
      have hbl : p ∉ S_brkL := Finset.disjoint_right.mp hd_BL_BP2 hp
      simp [term, hloop_card p, hpar_card p, hp, hnl, hnp, hbl]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard_brkP2, nsmul_eq_mul]
  have hS6 : ∑ p ∈ Rest, term p = (Rest.card : ℤ) * ((k.choose r : ℤ) * (l.choose s : ℤ)) := by
    have : ∀ p ∈ Rest, term p = (k.choose r : ℤ) * (l.choose s : ℤ) := by
      intro p hp
      simp only [Rest, U4, U3, U2, U1, Finset.mem_sdiff, Finset.mem_union, not_or] at hp
      rcases hp with ⟨_, ⟨⟨⟨⟨hnl, hnp⟩, hbl⟩, hbp1⟩, hbp2⟩⟩
      simp [term, hloop_card p, hpar_card p, hnl, hnp, hbl, hbp1, hbp2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  change ∑ p : Fin (2 * n + 3), term p = _
  rw [hsplit, hS1, hS2, hS3, hS4, hS5, hS6, hcard_Rest]
  rw [choose_succ_int k r, choose_succ_int l s]
  have hkr := choose_mul_pred k r
  have hls := choose_mul_pred l s
  have h3' : (k : ℤ) * (((k - 1).choose r : ℤ) * (l.choose s : ℤ)) =
      ((k : ℤ) - r) * (k.choose r : ℤ) * (l.choose s : ℤ) := by
    calc (k : ℤ) * (((k - 1).choose r : ℤ) * (l.choose s : ℤ))
        = ((k : ℤ) * ((k - 1).choose r : ℤ)) * (l.choose s : ℤ) := by ring
      _ = ((k : ℤ) - r) * (k.choose r : ℤ) * (l.choose s : ℤ) := by rw [hkr]
  have h4' : (l : ℤ) * ((k.choose r : ℤ) * ((l - 1).choose s : ℤ)) =
      (k.choose r : ℤ) * (((l : ℤ) - s) * (l.choose s : ℤ)) := by
    calc (l : ℤ) * ((k.choose r : ℤ) * ((l - 1).choose s : ℤ))
        = (k.choose r : ℤ) * ((l : ℤ) * ((l - 1).choose s : ℤ)) := by ring
      _ = (k.choose r : ℤ) * (((l : ℤ) - s) * (l.choose s : ℤ)) := by rw [hls]
  rw [h3', h4']
  split_ifs <;> push_cast <;> ring

private lemma B_rec (n r s : ℕ) :
    (B (n + 1) r s : ℤ) =
      (if r = 0 then 0 else (B n (r - 1) s : ℤ)) +
      (if s = 0 then 0 else (B n r (s - 1) : ℤ)) +
      ((2 * n + 3 : ℤ) - r - 2 * s) * (B n r s : ℤ) := by
  unfold B
  push_cast
  rw [← Fintype.sum_equiv (insertRightEquiv (n + 1)) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hpt : ∀ τ : LinearDiagram (n + 1),
      (∑ p : Fin (2 * (n + 1) + 1),
        ((numLoops (insertRightEquiv (n + 1) (τ, p))).choose r *
          (numPar (insertRightEquiv (n + 1) (τ, p))).choose s : ℤ)) =
      (if r = 0 then 0 else ((numLoops τ).choose (r - 1) * (numPar τ).choose s : ℤ)) +
      (if s = 0 then 0 else ((numLoops τ).choose r * (numPar τ).choose (s - 1) : ℤ)) +
      ((2 * n + 3 : ℤ) - r - 2 * s) * ((numLoops τ).choose r * (numPar τ).choose s : ℤ) :=
    fun τ => insertRight_sum_pointwise n r s τ
  rw [Finset.sum_congr rfl (fun τ _ => hpt τ)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> try simp only [Finset.sum_const_zero, zero_add, add_zero]

/-! Part 4: Closed form for B(n, r, s) and inclusion-exclusion for simple linear diagrams -/

private def oddDFact : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + 2) * oddDFact k

private lemma oddDFact_two_mul_add_one (j : ℕ) :
    oddDFact (2 * j + 1) = (2 * j + 1) * oddDFact (2 * j - 1) := by
  cases j with
  | zero => rfl
  | succ j =>
    have h1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    have h2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [h1, h2]
    rfl

private def cSeq (m r : ℕ) : ℕ :=
  if r ≤ m then (2 * m - r).choose r * oddDFact (2 * m - 1 - 2 * r) else 0

private def bSeq (n r s : ℕ) : ℕ :=
  if s ≤ n then n.choose s * cSeq (n - s + 1) r else 0

private lemma cSeq_rec (m r : ℕ) :
    (cSeq (m + 1) r : ℤ) =
      (if r = 0 then 0 else (cSeq m (r - 1) : ℤ)) +
      ((2 * m + 1 : ℤ) - r) * (cSeq m r : ℤ) := by
  cases r with
  | zero =>
    simp only [cSeq, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, one_mul,
      Nat.mul_zero, Nat.cast_zero, sub_zero, zero_add]
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, oddDFact_two_mul_add_one m]
    push_cast; ring
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hrm : r + 1 ≤ m
    · have hrm1 : r + 1 ≤ m + 1 := by omega
      have hrm_prev : r ≤ m := by omega
      simp only [cSeq, hrm, hrm1, hrm_prev, ↓reduceIte]
      have hd1 : 2 * (m + 1) - 1 - 2 * (r + 1) = 2 * (m - (r + 1)) + 1 := by omega
      have hd2 : 2 * m - 1 - 2 * r = 2 * (m - (r + 1)) + 1 := by omega
      have hd3 : 2 * m - 1 - 2 * (r + 1) = 2 * (m - (r + 1)) - 1 := by omega
      rw [hd1, hd2, hd3, oddDFact_two_mul_add_one (m - (r + 1))]
      have hpas : (2 * (m + 1) - (r + 1)).choose (r + 1) =
          (2 * m - r).choose r + (2 * m - r).choose (r + 1) := by
        have h1 : 2 * (m + 1) - (r + 1) = (2 * m - r) + 1 := by omega
        rw [h1, Nat.choose_succ_succ]
      have hsub := choose_sub_mul (2 * m - r) (r + 1) (by omega)
      have hsub1 : (2 * m - r) - (r + 1) = 2 * (m - (r + 1)) + 1 := by omega
      have hsub2 : (2 * m - r) - 1 = 2 * m - (r + 1) := by omega
      rw [hsub1, hsub2] at hsub
      rw [hpas]
      have hcast : ((2 * (m - (r + 1)) + 1 : ℕ) : ℤ) * ((2 * m - r).choose (r + 1) : ℤ) =
          ((2 * m - r : ℕ) : ℤ) * ((2 * m - (r + 1)).choose (r + 1) : ℤ) := by exact_mod_cast hsub
      have hcast2 : ((2 * m - r : ℕ) : ℤ) = (2 * m + 1 : ℤ) - ((r + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast2] at hcast
      push_cast at hcast ⊢
      linear_combination (oddDFact (2 * (m - (r + 1)) - 1) : ℤ) * hcast
    · by_cases hreq : r = m
      · subst r
        have h1 : ¬ (m + 1 ≤ m) := by omega
        simp only [cSeq, le_refl, h1, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
        have ha : 2 * (m + 1) - (m + 1) = m + 1 := by omega
        have hb : 2 * (m + 1) - 1 - 2 * (m + 1) = 0 := by omega
        have hc : 2 * m - m = m := by omega
        have hd : 2 * m - 1 - 2 * m = 0 := by omega
        rw [ha, hb, hc, hd, Nat.choose_self, Nat.choose_self]
      · have h1 : ¬ (r + 1 ≤ m + 1) := by omega
        have h2 : ¬ (r ≤ m) := by omega
        simp [cSeq, hrm, h1, h2]

private lemma bSeq_rec (n r s : ℕ) :
    (bSeq (n + 1) r s : ℤ) =
      (if r = 0 then 0 else (bSeq n (r - 1) s : ℤ)) +
      (if s = 0 then 0 else (bSeq n r (s - 1) : ℤ)) +
      ((2 * n + 3 : ℤ) - r - 2 * s) * (bSeq n r s : ℤ) := by
  cases s with
  | zero =>
    simp only [bSeq, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, one_mul, Nat.sub_zero,
      Nat.cast_zero, mul_zero, sub_zero, add_zero]
    have h := cSeq_rec (n + 1) r
    have h1 : (2 * (n + 1 : ℕ) + 1 : ℤ) - r = (2 * n + 3 : ℤ) - r := by push_cast; ring
    rw [h1] at h
    exact h
  | succ s =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hsn : s + 1 ≤ n
    · have hsn1 : s + 1 ≤ n + 1 := by omega
      have hsprev : s ≤ n := by omega
      simp only [bSeq, hsn, hsn1, hsprev, ↓reduceIte]
      have hpas : (n + 1).choose (s + 1) = n.choose s + n.choose (s + 1) :=
        Nat.choose_succ_succ n s
      have hm1 : n + 1 - (s + 1) + 1 = (n - (s + 1) + 1) + 1 := by omega
      have hm2 : n - s + 1 = (n - (s + 1) + 1) + 1 := by omega
      rw [hpas, hm1, hm2]
      have hcr := cSeq_rec (n - (s + 1) + 1) r
      have hcoef : (2 * (n - (s + 1) + 1 : ℕ) + 1 : ℤ) - r =
          (2 * n + 3 : ℤ) - r - 2 * ((s + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub hsn]; push_cast; ring
      rw [hcoef] at hcr
      cases r with
      | zero =>
        simp only [↓reduceIte, Nat.cast_zero, sub_zero, zero_add] at hcr ⊢
        push_cast at hcr ⊢
        linear_combination (n.choose (s + 1) : ℤ) * hcr
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcr ⊢
        push_cast at hcr ⊢
        linear_combination (n.choose (s + 1) : ℤ) * hcr
    · by_cases hseq : s = n
      · subst s
        have hnot : ¬ (n + 1 ≤ n) := by omega
        simp only [bSeq, le_refl, hnot, ↓reduceIte, Nat.sub_self, zero_add, Nat.choose_self,
          one_mul, Nat.cast_zero, mul_zero, add_zero]
        split_ifs <;> simp
      · have hnot1 : ¬ (s + 1 ≤ n + 1) := by omega
        have hnot2 : ¬ (s ≤ n) := by omega
        simp [bSeq, hsn, hnot1, hnot2]

private lemma B_zero (r s : ℕ) : B 0 r s = bSeq 0 r s := by
  let f0 : Fin 2 → Fin 2 := fun i => ⟨1 - i.1, by omega⟩
  have hf0 : IsChordDiagram 1 f0 := by
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [f0]
  let d0 : LinearDiagram 1 := ⟨f0, hf0⟩
  have huniq : ∀ τ : LinearDiagram 1, τ = d0 := by
    intro τ
    ext i : 2
    have hnf := τ.2.2 i
    fin_cases i
    · dsimp only at hnf ⊢
      have : (τ.1 ⟨0, by omega⟩).1 ≠ 0 := fun h => hnf (Fin.ext h)
      have := (τ.1 ⟨0, by omega⟩).2
      ext; dsimp only [d0, f0]; omega
    · dsimp only at hnf ⊢
      have : (τ.1 ⟨1, by omega⟩).1 ≠ 1 := fun h => hnf (Fin.ext h)
      have := (τ.1 ⟨1, by omega⟩).2
      ext; dsimp only [d0, f0]; omega
  have hB : B 0 r s = (numLoops d0).choose r * (numPar d0).choose s := by
    unfold B
    rw [Finset.sum_eq_single d0]
    · intro τ _ hne; exact absurd (huniq τ) hne
    · intro h; exact absurd (Finset.mem_univ d0) h
  have hL : numLoops d0 = 1 := by
    have : loopSet d0.1 = {0} := by
      ext i; fin_cases i <;> simp [loopSet, d0, f0]
    simp [numLoops, this]
  have hP : numPar d0 = 0 := by
    have : parSet d0.1 = ∅ := by
      ext i; fin_cases i <;> simp [parSet, d0, f0]
    simp [numPar, this]
  rw [hB, hL, hP]
  cases s with
  | zero =>
    cases r with
    | zero => simp [bSeq, cSeq, oddDFact]
    | succ r =>
      cases r with
      | zero => simp [bSeq, cSeq, oddDFact]
      | succ r =>
        have hnot : ¬ (r + 1 + 1 ≤ 1) := by omega
        have hcz : (1 : ℕ).choose (r + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [bSeq, cSeq, hnot, hcz]
  | succ s => simp [bSeq]

private lemma B_eq_bSeq (n r s : ℕ) : B n r s = bSeq n r s := by
  induction n generalizing r s with
  | zero => exact B_zero r s
  | succ n ih =>
    have h1 := B_rec n r s
    have h2 := bSeq_rec n r s
    have h3 : (B (n + 1) r s : ℤ) = (bSeq (n + 1) r s : ℤ) := by
      rw [h1, h2]
      simp_rw [ih]
    exact_mod_cast h3

private def LSeq (m : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (m + 1), (-1 : ℤ) ^ r * (cSeq m r : ℤ)

private lemma LSeq_zero : LSeq 0 = 1 := by
  simp [LSeq, cSeq, oddDFact]

private lemma LSeq_one : LSeq 1 = 0 := by
  simp [LSeq, Finset.sum_range_succ, cSeq, oddDFact]

private lemma cSeq_mul_succ (m r : ℕ) :
    ((r + 1 : ℕ) : ℤ) * (cSeq (m + 1) (r + 1) : ℤ) =
      (cSeq (m + 1) r : ℤ) - (if r = 0 then 0 else (cSeq m (r - 1) : ℤ)) := by
  have hrec := cSeq_rec m r
  have h1 : ((r + 1 : ℕ) : ℤ) * (cSeq (m + 1) (r + 1) : ℤ) =
      ((2 * m + 1 : ℤ) - r) * (cSeq m r : ℤ) := by
    by_cases hrm : r + 1 ≤ m + 1
    · have hrm' : r ≤ m := by omega
      simp only [cSeq, hrm, hrm', ↓reduceIte]
      have hmul := mul_choose_eq (2 * (m + 1) - (r + 1)) (r + 1) (by omega) (by omega)
      have hsub1 : 2 * (m + 1) - (r + 1) - 1 = 2 * m - r := by omega
      have hsub2 : 2 * (m + 1) - 1 - 2 * (r + 1) = 2 * m - 1 - 2 * r := by omega
      rw [hsub1, Nat.add_sub_cancel] at hmul
      rw [hsub2]
      have hcast : ((r + 1 : ℕ) : ℤ) * ((2 * (m + 1) - (r + 1)).choose (r + 1) : ℤ) =
          ((2 * (m + 1) - (r + 1) : ℕ) : ℤ) * ((2 * m - r).choose r : ℤ) := by
        exact_mod_cast hmul
      have hcast2 : ((2 * (m + 1) - (r + 1) : ℕ) : ℤ) = (2 * m + 1 : ℤ) - r := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast2] at hcast
      push_cast at hcast ⊢
      linear_combination (oddDFact (2 * m - 1 - 2 * r) : ℤ) * hcast
    · have h1' : ¬ (r ≤ m) := by omega
      simp [cSeq, hrm, h1']
  linarith

private lemma LSeq_rec (m : ℕ) :
    LSeq (m + 2) = (2 * (m : ℤ) + 3) * LSeq (m + 1) + LSeq m := by
  have hsum_ext : ∀ k N, k ≤ N →
      LSeq k = ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (cSeq k r : ℤ) := by
    intro k N hkN
    unfold LSeq
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro r _ hr
    simp only [Finset.mem_range, not_lt] at hr
    have hgt : ¬ (r ≤ k) := by omega
    simp [cSeq, hgt]
  have hL2 : LSeq (m + 2) = ∑ r ∈ Finset.range (m + 3), (-1 : ℤ) ^ r * (cSeq (m + 2) r : ℤ) :=
    rfl
  rw [hL2]
  have hstep : ∀ r, (-1 : ℤ) ^ r * (cSeq (m + 2) r : ℤ) =
      (-1 : ℤ) ^ r * (if r = 0 then 0 else (cSeq (m + 1) (r - 1) : ℤ)) +
      (2 * (m : ℤ) + 3) * ((-1 : ℤ) ^ r * (cSeq (m + 1) r : ℤ)) -
      (-1 : ℤ) ^ r * ((r : ℤ) * (cSeq (m + 1) r : ℤ)) := by
    intro r
    have h := cSeq_rec (m + 1) r
    push_cast at h ⊢
    linear_combination (-1 : ℤ) ^ r * h
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm1 : ∑ r ∈ Finset.range (m + 3),
      (-1 : ℤ) ^ r * (if r = 0 then 0 else (cSeq (m + 1) (r - 1) : ℤ)) = - LSeq (m + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero, pow_succ]
    rw [hsum_ext (m + 1) (m + 1) le_rfl, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _; ring
  have hterm2 : ∑ r ∈ Finset.range (m + 3), (-1 : ℤ) ^ r * (cSeq (m + 1) r : ℤ) = LSeq (m + 1) :=
    (hsum_ext (m + 1) (m + 2) (by omega)).symm
  have hterm3 : ∑ r ∈ Finset.range (m + 3), (-1 : ℤ) ^ r * ((r : ℤ) * (cSeq (m + 1) r : ℤ)) =
      - LSeq (m + 1) - LSeq m := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hinner : ∀ r, (-1 : ℤ) ^ (r + 1) * (((r + 1 : ℕ) : ℤ) * (cSeq (m + 1) (r + 1) : ℤ)) =
        (-1 : ℤ) ^ (r + 1) * (cSeq (m + 1) r : ℤ) -
        (-1 : ℤ) ^ (r + 1) * (if r = 0 then 0 else (cSeq m (r - 1) : ℤ)) := by
      intro r
      have hc := cSeq_mul_succ m r
      linear_combination (-1 : ℤ) ^ (r + 1) * hc
    simp_rw [hinner, Finset.sum_sub_distrib]
    have ha : ∑ r ∈ Finset.range (m + 2), (-1 : ℤ) ^ (r + 1) * (cSeq (m + 1) r : ℤ) =
        - LSeq (m + 1) := by
      rw [hsum_ext (m + 1) (m + 1) le_rfl, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _; rw [pow_succ]; ring
    have hb : ∑ r ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ (r + 1) * (if r = 0 then 0 else (cSeq m (r - 1) : ℤ)) = LSeq m := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero]
      rw [hsum_ext m m le_rfl]
      apply Finset.sum_congr rfl
      intro r _
      have : (-1 : ℤ) ^ (r + 1 + 1) = (-1 : ℤ) ^ r := by rw [pow_succ, pow_succ]; ring
      rw [this]
    rw [ha, hb]
  rw [hterm1, hterm2, hterm3]
  ring

private lemma alt_sum_choose (k N : ℕ) (hk : k ≤ N) :
    (∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (k.choose r : ℤ)) =
      if k = 0 then 1 else 0 := by
  have hsub : (∑ r ∈ Finset.range (k + 1), (-1 : ℤ) ^ r * (k.choose r : ℤ)) =
      ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (k.choose r : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro r _ hr
    simp only [Finset.mem_range, not_lt] at hr
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [← hsub]
  have hbin := add_pow (-1 : ℤ) 1 k
  have hzero : ((-1 : ℤ) + 1) ^ k = if k = 0 then 1 else 0 := by
    cases k with
    | zero => simp
    | succ k => simp
  rw [hzero] at hbin
  rw [hbin]
  apply Finset.sum_congr rfl
  intro r _
  simp [mul_comm]

private abbrev SimpleLinear (m : ℕ) :=
  { τ : LinearDiagram m // numLoops τ = 0 ∧ numPar τ = 0 }

private def barA (n : ℕ) : ℕ :=
  Fintype.card (SimpleLinear (n + 1))

private lemma barA_formula (n : ℕ) :
    (barA n : ℤ) = ∑ s ∈ Finset.range (n + 1), (-1 : ℤ) ^ s * (n.choose s : ℤ) * LSeq (n - s + 1) := by
  set N := 2 * n + 2
  have hLHS : (barA n : ℤ) =
      ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ (r + s) * (B n r s : ℤ) := by
    have hcard : (barA n : ℤ) =
        ∑ τ : LinearDiagram (n + 1),
          (if numLoops τ = 0 then (1 : ℤ) else 0) * (if numPar τ = 0 then (1 : ℤ) else 0) := by
      unfold barA
      have h1 : Fintype.card (SimpleLinear (n + 1)) =
          ((Finset.univ : Finset (LinearDiagram (n + 1))).filter
            (fun τ => numLoops τ = 0 ∧ numPar τ = 0)).card := by
        rw [Fintype.card_subtype]
      rw [h1, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro τ _
      split_ifs <;> simp_all
    rw [hcard]
    have hpt : ∀ τ : LinearDiagram (n + 1),
        (if numLoops τ = 0 then (1 : ℤ) else 0) * (if numPar τ = 0 then (1 : ℤ) else 0) =
        ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (r + s) * ((numLoops τ).choose r * (numPar τ).choose s : ℤ) := by
      intro τ
      have hk : numLoops τ ≤ N := by
        unfold numLoops
        calc (loopSet τ.1).card ≤ (Finset.univ : Finset (Fin (2 * (n + 1)))).card :=
              Finset.card_le_univ _
          _ = N := by simp [N]; omega
      have hl : numPar τ ≤ N := by
        unfold numPar
        calc (parSet τ.1).card ≤ (Finset.univ : Finset (Fin (2 * (n + 1)))).card :=
              Finset.card_le_univ _
          _ = N := by simp [N]; omega
      rw [← alt_sum_choose (numLoops τ) N hk, ← alt_sum_choose (numPar τ) N hl]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_add]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    unfold B
    push_cast
    rw [Finset.mul_sum]
  rw [hLHS]
  simp_rw [B_eq_bSeq]
  rw [Finset.sum_comm]
  have htrunc : ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (r + s) * (bSeq n r s : ℤ) =
      ∑ s ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ (r + s) * (bSeq n r s : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro s _ hs
    simp only [Finset.mem_range, not_lt] at hs
    have hgt : ¬ (s ≤ n) := by omega
    simp [bSeq, hgt]
  rw [← htrunc]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_range] at hs
  have hsn : s ≤ n := by omega
  have hinner : ∑ r ∈ Finset.range (n - s + 1 + 1), (-1 : ℤ) ^ (r + s) * (bSeq n r s : ℤ) =
      ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ (r + s) * (bSeq n r s : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro r _ hr
    simp only [Finset.mem_range, not_lt] at hr
    have hgt : ¬ (r ≤ n - s + 1) := by omega
    simp [bSeq, hsn, cSeq, hgt]
  rw [← hinner]
  unfold LSeq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [bSeq, hsn, ↓reduceIte, Nat.cast_mul, pow_add]
  ring

/-! Part 5: Gluing bijections from simple linear diagrams to simple chord diagrams -/

private lemma numLoops_eq_zero_iff {m : ℕ} (τ : LinearDiagram m) :
    numLoops τ = 0 ↔ ∀ i : Fin (2 * m), (τ.1 i).1 ≠ i.1 + 1 := by
  simp [numLoops, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_loopSet]

private lemma numPar_eq_zero_iff {m : ℕ} (τ : LinearDiagram m) :
    numPar τ = 0 ↔
      ∀ i : Fin (2 * m), i.1 + 1 < (τ.1 i).1 →
        ∀ h : i.1 + 1 < 2 * m, (τ.1 ⟨i.1 + 1, h⟩).1 + 1 ≠ (τ.1 i).1 := by
  simp [numPar, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_parSet]

private abbrev SimpleNoOuter (m : ℕ) :=
  { τ : SimpleLinear m // ∀ h : 0 < 2 * m, (τ.1.1 ⟨0, h⟩).1 ≠ 2 * m - 1 }

private def barQ (m : ℕ) : ℕ :=
  Fintype.card (SimpleNoOuter m)

private lemma barQ_one : barQ 1 = 0 := by
  have hbarA0 : barA 0 = 0 := by
    have h := barA_formula 0
    simp [LSeq_one] at h
    exact_mod_cast h
  have hle : barQ 1 ≤ barA 0 := by
    unfold barQ barA
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega

private lemma card_split {α : Type*} [Fintype α] (P : α → Prop) :
    Fintype.card α = Fintype.card { x : α // ¬ P x } + Fintype.card { x : α // P x } := by
  have h1 := Fintype.card_subtype_compl P
  have h2 : Fintype.card { x : α // P x } ≤ Fintype.card α := Fintype.card_subtype_le P
  omega

private lemma barQ_rec (m : ℕ) : barQ (m + 2) + barQ (m + 1) = barA (m + 1) := by
  have hsplit := card_split (α := SimpleLinear (m + 2))
    (fun τ => (τ.1.1 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1)
  have h1 : Fintype.card { τ : SimpleLinear (m + 2) // ¬ (τ.1.1 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1 } =
      barQ (m + 2) := by
    unfold barQ
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨τ, h⟩ => ⟨τ, fun _ => h⟩
        invFun := fun ⟨τ, h⟩ => ⟨τ, h (by omega)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h2 : Fintype.card { τ : SimpleLinear (m + 2) // (τ.1.1 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1 } =
      barQ (m + 1) := by
    unfold barQ
    symm
    apply Fintype.card_congr
    let p0 : Fin (2 * (m + 1) + 1) := ⟨0, by omega⟩
    have hp0_val : p0.1 = 0 := rfl
    have hins0 : ∀ u : Fin (2 * (m + 1)), (insPt p0 u).1 = u.1 + 1 := by
      intro u; rw [insPt_val, hp0_val]; simp
    let toF : SimpleNoOuter (m + 1) →
        { τ : SimpleLinear (m + 2) // (τ.1.1 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1 } := fun g =>
      let d := insDiag g.1.1 p0
      have hdL : numLoops d = 0 := by
        unfold numLoops
        rw [loopSet_insDiag]
        have hp0 : p0.1 ≠ 2 * (m + 1) := by omega
        have hgL : loopSet g.1.1.1 = ∅ := Finset.card_eq_zero.mp g.1.2.1
        simp [hp0, hgL]
      have hdP : numPar d = 0 := by
        unfold numPar
        rw [parSet_insDiag (by omega : 1 ≤ m + 1)]
        have hp0 : p0.1 ≠ (g.1.1.1 ⟨2 * (m + 1) - 1, by omega⟩).1 := by
          intro h
          have h1' : g.1.1.1 ⟨2 * (m + 1) - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by omega)
          have h2' := congrArg g.1.1.1 h1'
          rw [g.1.1.2.1] at h2'
          exact g.2 (by omega) (congrArg Fin.val h2'.symm)
        have hgP : parSet g.1.1.1 = ∅ := Finset.card_eq_zero.mp g.1.2.2
        simp [hp0, hgP]
      have h0 : (d.1 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1 := by
        have hv := insMap_p_val g.1.1.1 p0 ⟨0, by omega⟩ rfl
        change (insMap g.1.1.1 p0 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1
        omega
      ⟨⟨d, ⟨hdL, hdP⟩⟩, h0⟩
    let invF : { τ : SimpleLinear (m + 2) // (τ.1.1 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1 } →
        SimpleNoOuter (m + 1) := fun x =>
      let pair := (insertRightEquiv (m + 1)).symm x.1.1
      have hp_eq : pair.2 = p0 := by
        have hx0 : x.1.1.1 ⟨0, by omega⟩ = ⟨2 * (m + 1) + 1, by omega⟩ := by
          ext; dsimp only; have := x.2; omega
        have hlast := congrArg x.1.1.1 hx0
        rw [x.1.1.2.1] at hlast
        ext
        exact (congrArg Fin.val hlast).symm
      have hx_eq : x.1.1 = insDiag pair.1 p0 := by
        have h1' := (insertRightEquiv (m + 1)).apply_symm_apply x.1.1
        change insDiag pair.1 pair.2 = x.1.1 at h1'
        rw [hp_eq] at h1'
        exact h1'.symm
      have hgL : numLoops pair.1 = 0 := by
        rw [numLoops_eq_zero_iff]
        intro u hu
        have h0L := (numLoops_eq_zero_iff x.1.1).mp x.1.2.1 ⟨(insPt p0 u).1, by omega⟩
        rw [hx_eq] at h0L
        change (insMap pair.1.1 p0 ⟨(insPt p0 u).1, by omega⟩).1 ≠ (insPt p0 u).1 + 1 at h0L
        rw [insMap_insPt_val pair.1.1 p0 u ⟨(insPt p0 u).1, by omega⟩ rfl] at h0L
        rw [hins0, hins0] at h0L
        omega
      have hgP : numPar pair.1 = 0 := by
        rw [numPar_eq_zero_iff]
        intro u hult hu1 huadj
        have h0P := (numPar_eq_zero_iff x.1.1).mp x.1.2.2 ⟨(insPt p0 u).1, by omega⟩
        rw [hx_eq] at h0P
        change (insPt p0 u).1 + 1 < (insMap pair.1.1 p0 ⟨(insPt p0 u).1, by omega⟩).1 →
          ∀ h : (insPt p0 u).1 + 1 < 2 * (m + 2),
          (insMap pair.1.1 p0 ⟨(insPt p0 u).1 + 1, h⟩).1 + 1 ≠
            (insMap pair.1.1 p0 ⟨(insPt p0 u).1, by omega⟩).1 at h0P
        have hval_u := insMap_insPt_val pair.1.1 p0 u ⟨(insPt p0 u).1, by omega⟩ rfl
        have hlt' : (insPt p0 u).1 + 1 < (insPt p0 (pair.1.1 u)).1 := by
          rw [hins0, hins0]; omega
        have hne := h0P (by rw [hval_u]; exact hlt') (by rw [hins0]; omega)
        have hnext : (⟨(insPt p0 u).1 + 1, by rw [hins0]; omega⟩ : Fin (2 * (m + 2))).1 =
            (insPt p0 ⟨u.1 + 1, hu1⟩).1 := by
          dsimp only; rw [hins0, hins0]
        rw [hval_u, insMap_insPt_val pair.1.1 p0 ⟨u.1 + 1, hu1⟩ _ hnext] at hne
        have hne2 : (insPt p0 (pair.1.1 ⟨u.1 + 1, hu1⟩)).1 + 1 ≠ (insPt p0 (pair.1.1 u)).1 := hne
        rw [hins0, hins0] at hne2
        omega
      have hno : ∀ h : 0 < 2 * (m + 1), (pair.1.1 ⟨0, h⟩).1 ≠ 2 * (m + 1) - 1 := by
        intro _ heq
        have h0P := (numPar_eq_zero_iff x.1.1).mp x.1.2.2 ⟨0, by omega⟩
        have hx0 : (x.1.1.1 ⟨0, by omega⟩).1 = 2 * (m + 2) - 1 := x.2
        have hlt0 : (⟨0, by omega⟩ : Fin (2 * (m + 2))).1 + 1 < (x.1.1.1 ⟨0, by omega⟩).1 := by
          dsimp only; omega
        have hne := h0P hlt0 (by omega)
        rw [hx_eq] at hne
        change (insMap pair.1.1 p0 ⟨1, by omega⟩).1 + 1 ≠ (insMap pair.1.1 p0 ⟨0, by omega⟩).1 at hne
        have h1e : (⟨1, by omega⟩ : Fin (2 * (m + 2))).1 = (insPt p0 ⟨0, by omega⟩).1 := by
          dsimp only; rw [hins0]
        rw [insMap_insPt_val pair.1.1 p0 ⟨0, by omega⟩ ⟨1, by omega⟩ h1e,
            insMap_p_val pair.1.1 p0 ⟨0, by omega⟩ rfl, hins0] at hne
        omega
      ⟨⟨pair.1, ⟨hgL, hgP⟩⟩, hno⟩
    refine ⟨toF, invF, ?_, ?_⟩
    · intro g
      ext1; ext1
      dsimp only [toF, invF]
      have h := (insertRightEquiv (m + 1)).left_inv (g.1.1, p0)
      exact congrArg Prod.fst h
    · intro x
      ext1; ext1
      dsimp only [toF, invF]
      set pair := (insertRightEquiv (m + 1)).symm x.1.1
      have hp_eq : pair.2 = p0 := by
        have hx0 : x.1.1.1 ⟨0, by omega⟩ = ⟨2 * (m + 1) + 1, by omega⟩ := by
          ext; dsimp only; have := x.2; omega
        have hlast := congrArg x.1.1.1 hx0
        rw [x.1.1.2.1] at hlast
        ext; exact (congrArg Fin.val hlast).symm
      have h := (insertRightEquiv (m + 1)).right_inv x.1.1
      change insDiag pair.1 pair.2 = x.1.1 at h
      rw [← hp_eq]
      exact h
  change barQ (m + 2) + barQ (m + 1) = Fintype.card (SimpleLinear (m + 2))
  rw [hsplit]
  exact congrArg₂ (· + ·) (by convert h1.symm) (by convert h2.symm)

private lemma isSimpleChord_iff_noOuter_and_noWrap {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (2 * n) → Fin (2 * n)) :
    IsSimpleChordDiagram n f ↔
      ∃ hcd : IsChordDiagram n f,
        numLoops ⟨f, hcd⟩ = 0 ∧ numPar ⟨f, hcd⟩ = 0 ∧
        (f ⟨0, by omega⟩).1 ≠ 2 * n - 1 ∧
        (f ⟨2 * n - 1, by omega⟩).1 ≠ (f ⟨0, by omega⟩).1 + 1 := by
  constructor
  · rintro ⟨hcd, hnl, hnp⟩
    refine ⟨hcd, ?_, ?_, ?_, ?_⟩
    · rw [numLoops_eq_zero_iff]
      intro i hi
      apply hnl i
      left
      have hlt : i.1 + 1 < 2 * n := by have := (f i).2; omega
      rw [Nat.mod_eq_of_lt hlt, hi]
    · rw [numPar_eq_zero_iff]
      intro i hilt hi1 hiadj
      change i.1 + 1 < (f i).1 at hilt
      change (f ⟨i.1 + 1, hi1⟩).1 + 1 = (f i).1 at hiadj
      have hne1 : (⟨i.1 + 1, hi1⟩ : Fin (2 * n)) ≠ i := fun h => by
        have hv : i.1 + 1 = i.1 := congrArg Fin.val h; omega
      have hne2 : (⟨i.1 + 1, hi1⟩ : Fin (2 * n)) ≠ f i := fun h => by
        have hv : i.1 + 1 = (f i).1 := congrArg Fin.val h; omega
      have hadj1 : IsCircleAdj i ⟨i.1 + 1, hi1⟩ := by
        left; rw [Nat.mod_eq_of_lt hi1]
      have hadj2 : IsCircleAdj (f i) (f ⟨i.1 + 1, hi1⟩) := by
        right
        have hlt : (f ⟨i.1 + 1, hi1⟩).1 + 1 < 2 * n := by have := (f i).2; omega
        rw [Nat.mod_eq_of_lt hlt, hiadj]
      have hcr := hnp i ⟨i.1 + 1, hi1⟩ hne1 hne2 hadj1 hadj2
      have hmk : (⟨i.1 + 1, hi1⟩ : Fin (2 * n)).1 = i.1 + 1 := rfl
      unfold ChordsCross at hcr
      simp only [Fin.lt_def, Fin.le_def, min_def, max_def] at hcr
      split_ifs at hcr <;> omega
    · intro h0
      apply hnl ⟨0, by omega⟩
      right
      rw [h0]
      have : 2 * n - 1 + 1 = 2 * n := by omega
      rw [this, Nat.mod_self]
    · intro hwrap
      set p : Fin (2 * n) := ⟨0, by omega⟩
      set p' : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
      have hpv : p.1 = 0 := rfl
      have hp'v : p'.1 = 2 * n - 1 := rfl
      have hne1 : p' ≠ p := fun h => by have hv : 2 * n - 1 = 0 := congrArg Fin.val h; omega
      have hne2 : p' ≠ f p := fun h => by
        apply hnl p; right
        have hv : 2 * n - 1 = (f p).1 := congrArg Fin.val h
        rw [← hv]
        have : 2 * n - 1 + 1 = 2 * n := by omega
        rw [this, Nat.mod_self]
      have hadj1 : IsCircleAdj p p' := by
        right; have : p'.1 + 1 = 2 * n := by rw [hp'v]; omega
        rw [this, Nat.mod_self]
      have hadj2 : IsCircleAdj (f p) (f p') := by
        left
        have hlt : (f p).1 + 1 < 2 * n := by have := (f p').2; omega
        rw [Nat.mod_eq_of_lt hlt, hwrap]
      have hcr := hnp p p' hne1 hne2 hadj1 hadj2
      have hfp_ne0 : (f p).1 ≠ 0 := fun h => hcd.2 p (Fin.ext h)
      have hfp'_lt : (f p').1 < 2 * n - 1 := by
        have hnf := hcd.2 p'
        have : (f p').1 ≠ 2 * n - 1 := fun h => hnf (Fin.ext h)
        have := (f p').2
        omega
      unfold ChordsCross at hcr
      simp only [Fin.lt_def, Fin.le_def, min_def, max_def] at hcr
      split_ifs at hcr <;> omega
  · rintro ⟨hcd, hL, hP, hno, hnw⟩
    have hL' := (numLoops_eq_zero_iff ⟨f, hcd⟩).mp hL
    have hP' := (numPar_eq_zero_iff ⟨f, hcd⟩).mp hP
    dsimp only at hL' hP'
    have hcircle_adj_cases : ∀ x y : Fin (2 * n), IsCircleAdj x y →
        y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 ∨ (x.1 = 0 ∧ y.1 = 2 * n - 1) ∨ (y.1 = 0 ∧ x.1 = 2 * n - 1) := by
      intro x y h
      rcases h with h | h
      · by_cases hx : x.1 + 1 < 2 * n
        · left; rw [Nat.mod_eq_of_lt hx] at h; exact h.symm
        · right; right; right
          have hx' : x.1 = 2 * n - 1 := by omega
          have : x.1 + 1 = 2 * n := by omega
          rw [this, Nat.mod_self] at h
          exact ⟨h.symm, hx'⟩
      · by_cases hy : y.1 + 1 < 2 * n
        · right; left; rw [Nat.mod_eq_of_lt hy] at h; exact h.symm
        · right; right; left
          have hy' : y.1 = 2 * n - 1 := by omega
          have : y.1 + 1 = 2 * n := by omega
          rw [this, Nat.mod_self] at h
          exact ⟨h.symm, hy'⟩
    refine ⟨hcd, ?_, ?_⟩
    · intro i hadj
      rcases hcircle_adj_cases i (f i) hadj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hL' i h
      · have hfi := hL' (f i)
        rw [hcd.1] at hfi
        exact hfi h
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h1
        rw [hi] at h2
        exact hno h2
      · have hfi : f i = ⟨0, by omega⟩ := Fin.ext h1
        have h2' := congrArg f hfi
        rw [hcd.1] at h2'
        exact hno (by rw [← h2']; exact h2)
    · intro p p' hne1 hne2 hadj1 hadj2
      by_contra hnc
      have hfp_ne_p : f p ≠ p := hcd.2 p
      have hfp'_ne_p' : f p' ≠ p' := hcd.2 p'
      have hfp'_ne_p : f p' ≠ p := fun h => hne2 (by rw [← h, hcd.1])
      have hfp'_ne_fp : f p' ≠ f p := fun h => hne1 (by have := congrArg f h; simpa [hcd.1] using this)
      have hv1 : p'.1 ≠ p.1 := fun h => hne1 (Fin.ext h)
      have hv2 : p'.1 ≠ (f p).1 := fun h => hne2 (Fin.ext h)
      have hv3 : (f p).1 ≠ p.1 := fun h => hfp_ne_p (Fin.ext h)
      have hv4 : (f p').1 ≠ p'.1 := fun h => hfp'_ne_p' (Fin.ext h)
      have hv5 : (f p').1 ≠ p.1 := fun h => hfp'_ne_p (Fin.ext h)
      have hv6 : (f p').1 ≠ (f p).1 := fun h => hfp'_ne_fp (Fin.ext h)
      unfold ChordsCross at hnc
      simp only [Fin.lt_def, Fin.le_def, min_def, max_def] at hnc
      rcases hcircle_adj_cases p p' hadj1 with h1 | h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hcircle_adj_cases (f p) (f p') hadj2 with h2 | h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · split_ifs at hnc <;> omega
      · by_cases hlt : p.1 + 1 < (f p).1
        · have hne := hP' p hlt (by omega)
          have hp' : p' = ⟨p.1 + 1, by omega⟩ := Fin.ext h1
          rw [← hp'] at hne; omega
        · have hlt2 : (f p').1 + 1 < p'.1 := by omega
          have hne := hP' (f p') (by rw [hcd.1]; exact hlt2) (by omega)
          have hfp : f p = ⟨(f p').1 + 1, by omega⟩ := Fin.ext h2
          rw [← hfp, hcd.1, hcd.1] at hne; omega
      · have hp : p = f ⟨0, by omega⟩ := by
          have : f p = ⟨0, by omega⟩ := Fin.ext h2a
          rw [← this, hcd.1]
        have hp' : p' = f ⟨2 * n - 1, by omega⟩ := by
          have : f p' = ⟨2 * n - 1, by omega⟩ := Fin.ext h2b
          rw [← this, hcd.1]
        exact hnw (by rw [← hp', ← hp]; exact h1)
      · split_ifs at hnc <;> omega
      · by_cases hlt : p'.1 + 1 < (f p').1
        · have hne := hP' p' hlt (by omega)
          have hp : p = ⟨p'.1 + 1, by omega⟩ := Fin.ext h1
          rw [← hp] at hne; omega
        · have hlt2 : (f p).1 + 1 < p.1 := by omega
          have hne := hP' (f p) (by rw [hcd.1]; exact hlt2) (by omega)
          have hfp' : f p' = ⟨(f p).1 + 1, by omega⟩ := Fin.ext h2
          rw [← hfp', hcd.1, hcd.1] at hne; omega
      · split_ifs at hnc <;> omega
      · split_ifs at hnc <;> omega
      · have hp' : p' = f ⟨0, by omega⟩ := by
          have : f p' = ⟨0, by omega⟩ := Fin.ext h2a
          rw [← this, hcd.1]
        have hp : p = f ⟨2 * n - 1, by omega⟩ := by
          have : f p = ⟨2 * n - 1, by omega⟩ := Fin.ext h2b
          rw [← this, hcd.1]
        exact hnw (by rw [← hp, ← hp']; exact h1)
      · have hp : p = ⟨0, by omega⟩ := Fin.ext h1a
        have hp' : p' = ⟨2 * n - 1, by omega⟩ := Fin.ext h1b
        rw [hp, hp'] at h2
        exact hnw h2
      · split_ifs at hnc <;> omega
      · omega
      · omega
      · split_ifs at hnc <;> omega
      · have hp' : p' = ⟨0, by omega⟩ := Fin.ext h1a
        have hp : p = ⟨2 * n - 1, by omega⟩ := Fin.ext h1b
        rw [hp, hp'] at h2
        exact hnw h2
      · omega
      · omega

private lemma a_one : a 1 = 0 := by
  unfold a
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, hcd, hnl, _⟩ => ?_⟩
  have h0 : f ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have hnf := hcd.2 ⟨0, by omega⟩
    have : (f ⟨0, by omega⟩).1 ≠ 0 := fun h => hnf (Fin.ext h)
    have := (f ⟨0, by omega⟩).2
    ext; dsimp only; omega
  apply hnl ⟨0, by omega⟩
  left
  rw [h0]
  rfl

private lemma a_rec (m : ℕ) : a (m + 2) + a (m + 1) = barQ (m + 2) := by
  have hsplit := card_split (α := SimpleNoOuter (m + 2))
    (fun τ => (τ.1.1.1 ⟨2 * (m + 2) - 1, by omega⟩).1 = (τ.1.1.1 ⟨0, by omega⟩).1 + 1)
  have h1 : Fintype.card { τ : SimpleNoOuter (m + 2) //
      ¬ (τ.1.1.1 ⟨2 * (m + 2) - 1, by omega⟩).1 = (τ.1.1.1 ⟨0, by omega⟩).1 + 1 } = a (m + 2) := by
    unfold a
    apply Fintype.card_congr
    refine
      { toFun := fun x =>
          ⟨x.1.1.1.1, (isSimpleChord_iff_noOuter_and_noWrap (by omega) x.1.1.1.1).mpr
            ⟨x.1.1.1.2, x.1.1.2.1, x.1.1.2.2, x.1.2 (by omega), x.2⟩⟩
        invFun := fun y =>
          let h := (isSimpleChord_iff_noOuter_and_noWrap (by omega) y.1).mp y.2
          ⟨⟨⟨⟨y.1, h.1⟩, ⟨h.2.1, h.2.2.1⟩⟩, fun _ => h.2.2.2.1⟩, h.2.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h2 : Fintype.card { τ : SimpleNoOuter (m + 2) //
      (τ.1.1.1 ⟨2 * (m + 2) - 1, by omega⟩).1 = (τ.1.1.1 ⟨0, by omega⟩).1 + 1 } = a (m + 1) := by
    cases m with
    | zero =>
      rw [a_one, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨τ, hwrap⟩ => ?_⟩
      have hL := (numLoops_eq_zero_iff τ.1.1).mp τ.1.2.1
      have h0_ne0 : (τ.1.1.1 ⟨0, by omega⟩).1 ≠ 0 := fun h => τ.1.1.2.2 ⟨0, by omega⟩ (Fin.ext h)
      have h0_ne1 : (τ.1.1.1 ⟨0, by omega⟩).1 ≠ 1 := hL ⟨0, by omega⟩
      have h0_ne3 : (τ.1.1.1 ⟨0, by omega⟩).1 ≠ 3 := τ.2 (by omega)
      have h0_eq2 : (τ.1.1.1 ⟨0, by omega⟩).1 = 2 := by have := (τ.1.1.1 ⟨0, by omega⟩).2; omega
      have h3e : (⟨2 * (0 + 2) - 1, by omega⟩ : Fin (2 * (0 + 2))) = ⟨3, by omega⟩ := rfl
      rw [h3e] at hwrap
      have h3_eq3 : (τ.1.1.1 ⟨3, by omega⟩).1 = 3 := by omega
      exact τ.1.1.2.2 ⟨3, by omega⟩ (Fin.ext h3_eq3)
    | succ m =>
      unfold a
      symm
      apply Fintype.card_congr
      let toF : { f : Fin (2 * (m + 2)) → Fin (2 * (m + 2)) // IsSimpleChordDiagram (m + 2) f } →
          { τ : SimpleNoOuter (m + 3) //
            (τ.1.1.1 ⟨2 * (m + 3) - 1, by omega⟩).1 = (τ.1.1.1 ⟨0, by omega⟩).1 + 1 } := fun g =>
        have hg := (isSimpleChord_iff_noOuter_and_noWrap (by omega) g.1).mp g.2
        let gd : LinearDiagram (m + 2) := ⟨g.1, hg.1⟩
        have hb_ge2 : 2 ≤ (g.1 ⟨0, by omega⟩).1 := by
          have h1' : (g.1 ⟨0, by omega⟩).1 ≠ 0 := fun h => hg.1.2 ⟨0, by omega⟩ (Fin.ext h)
          have h2' := (numLoops_eq_zero_iff gd).mp hg.2.1 ⟨0, by omega⟩
          dsimp only [gd] at h2'
          omega
        have hb_le : (g.1 ⟨0, by omega⟩).1 ≤ 2 * (m + 2) - 2 := by
          have := (g.1 ⟨0, by omega⟩).2
          have := hg.2.2.2.1
          omega
        let p : Fin (2 * (m + 2) + 1) := ⟨(g.1 ⟨0, by omega⟩).1 + 1, by omega⟩
        let d := insDiag gd p
        have hdL : numLoops d = 0 := by
          unfold numLoops
          rw [loopSet_insDiag]
          have hp_ne : p.1 ≠ 2 * (m + 2) := by dsimp only [p]; omega
          have hgL : loopSet gd.1 = ∅ := Finset.card_eq_zero.mp hg.2.1
          simp [hp_ne, hgL]
        have hdP : numPar d = 0 := by
          unfold numPar
          rw [parSet_insDiag (by omega : 1 ≤ m + 2)]
          have hp_ne : p.1 ≠ (gd.1 ⟨2 * (m + 2) - 1, by omega⟩).1 := by
            intro h
            exact hg.2.2.2.2 h.symm
          have hgP : parSet gd.1 = ∅ := Finset.card_eq_zero.mp hg.2.2.1
          simp [hp_ne, hgP]
        have hd0 : (d.1 ⟨0, by omega⟩).1 = (g.1 ⟨0, by omega⟩).1 := by
          have h0e : (⟨0, by omega⟩ : Fin (2 * (m + 3))).1 = (insPt p ⟨0, by omega⟩).1 := by
            rw [insPt_val]; dsimp only [p]; split_ifs <;> omega
          change (insMap gd.1 p ⟨0, by omega⟩).1 = (g.1 ⟨0, by omega⟩).1
          rw [insMap_insPt_val gd.1 p ⟨0, by omega⟩ ⟨0, by omega⟩ h0e, insPt_val]
          dsimp only [gd, p]
          split_ifs <;> omega
        have hdlast : (d.1 ⟨2 * (m + 3) - 1, by omega⟩).1 = (g.1 ⟨0, by omega⟩).1 + 1 := by
          change (insMap gd.1 p ⟨2 * (m + 3) - 1, by omega⟩).1 = (g.1 ⟨0, by omega⟩).1 + 1
          rw [insMap_last_val gd.1 p ⟨2 * (m + 3) - 1, by omega⟩ (by dsimp only; omega)]
        have hno : ∀ h : 0 < 2 * (m + 3), (d.1 ⟨0, h⟩).1 ≠ 2 * (m + 3) - 1 := by
          intro _; rw [hd0]; omega
        ⟨⟨⟨d, ⟨hdL, hdP⟩⟩, hno⟩, by rw [hd0, hdlast]⟩
      let invF : { τ : SimpleNoOuter (m + 3) //
            (τ.1.1.1 ⟨2 * (m + 3) - 1, by omega⟩).1 = (τ.1.1.1 ⟨0, by omega⟩).1 + 1 } →
          { f : Fin (2 * (m + 2)) → Fin (2 * (m + 2)) // IsSimpleChordDiagram (m + 2) f } := fun x =>
        let pair := (insertRightEquiv (m + 2)).symm x.1.1.1
        have hx_eq : x.1.1.1 = insDiag pair.1 pair.2 :=
          ((insertRightEquiv (m + 2)).apply_symm_apply x.1.1.1).symm
        have hp_val : pair.2.1 = (x.1.1.1.1 ⟨0, by omega⟩).1 + 1 := by
          have h1 : pair.2.1 = (x.1.1.1.1 ⟨2 * (m + 2) + 1, by omega⟩).1 := rfl
          have h2 : (⟨2 * (m + 2) + 1, by omega⟩ : Fin (2 * (m + 3))) = ⟨2 * (m + 3) - 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [h1, h2]
          exact x.2
        have hb_ge2 : 2 ≤ (x.1.1.1.1 ⟨0, by omega⟩).1 := by
          have h1' : (x.1.1.1.1 ⟨0, by omega⟩).1 ≠ 0 :=
            fun h => x.1.1.1.2.2 ⟨0, by omega⟩ (Fin.ext h)
          have h2' := (numLoops_eq_zero_iff x.1.1.1).mp x.1.1.2.1 ⟨0, by omega⟩
          dsimp only at h2'
          omega
        have hb_le : (x.1.1.1.1 ⟨0, by omega⟩).1 ≤ 2 * (m + 3) - 4 := by
          have hL := (numLoops_eq_zero_iff x.1.1.1).mp x.1.1.2.1 ⟨2 * (m + 3) - 2, by omega⟩
          have hlast_ne : (x.1.1.1.1 ⟨2 * (m + 3) - 1, by omega⟩).1 ≠ 2 * (m + 3) - 2 := by
            intro h
            have h1' : x.1.1.1.1 ⟨2 * (m + 3) - 1, by omega⟩ = ⟨2 * (m + 3) - 2, by omega⟩ := Fin.ext h
            have h2' := congrArg x.1.1.1.1 h1'
            rw [x.1.1.1.2.1] at h2'
            have hv : (x.1.1.1.1 ⟨2 * (m + 3) - 2, by omega⟩).1 = 2 * (m + 3) - 1 :=
              congrArg Fin.val h2'.symm
            exact hL (by omega)
          have hlast_ne2 : (x.1.1.1.1 ⟨2 * (m + 3) - 1, by omega⟩).1 ≠ 2 * (m + 3) - 1 :=
            fun h => x.1.1.1.2.2 ⟨2 * (m + 3) - 1, by omega⟩ (Fin.ext h)
          have := (x.1.1.1.1 ⟨2 * (m + 3) - 1, by omega⟩).2
          have := x.2
          omega
        have hg0 : (pair.1.1 ⟨0, by omega⟩).1 = (x.1.1.1.1 ⟨0, by omega⟩).1 := by
          have h0e : (⟨0, by omega⟩ : Fin (2 * (m + 3))).1 =
              (insPt pair.2 ⟨0, by omega⟩).1 := by
            rw [insPt_val]; dsimp only; split_ifs <;> omega
          have hv : (x.1.1.1.1 ⟨0, by omega⟩).1 = (insPt pair.2 (pair.1.1 ⟨0, by omega⟩)).1 := by
            rw [hx_eq]
            exact insMap_insPt_val pair.1.1 pair.2 ⟨0, by omega⟩ ⟨0, by omega⟩ h0e
          rw [insPt_val] at hv
          split_ifs at hv <;> omega
        have hgL : numLoops pair.1 = 0 := by
          rw [numLoops_eq_zero_iff]
          intro u hu
          by_cases hup : u.1 + 1 = pair.2.1
          · have hu_eq : u = pair.1.1 ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hu_eq, pair.1.2.1] at hu
            dsimp only at hu; omega
          · have h0L := (numLoops_eq_zero_iff x.1.1.1).mp x.1.1.2.1 ⟨(insPt pair.2 u).1, by omega⟩
            rw [hx_eq] at h0L
            change (insMap pair.1.1 pair.2 ⟨(insPt pair.2 u).1, by omega⟩).1 ≠
              (insPt pair.2 u).1 + 1 at h0L
            rw [insMap_insPt_val pair.1.1 pair.2 u ⟨(insPt pair.2 u).1, by omega⟩ rfl] at h0L
            have hadj := (insPt_adj pair.2 u (pair.1.1 u)).mpr ⟨hu.symm, by omega⟩
            exact h0L hadj.symm
        have hgP : numPar pair.1 = 0 := by
          rw [numPar_eq_zero_iff]
          intro u hult hu1 huadj
          by_cases hup1 : u.1 + 1 = pair.2.1
          · have hu_eq : u = pair.1.1 ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hu_eq, pair.1.2.1] at hult
            dsimp only at hult; omega
          · by_cases hup2 : (pair.1.1 u).1 = pair.2.1
            · have h1' : pair.1.1 ⟨u.1 + 1, hu1⟩ = pair.1.1 ⟨0, by omega⟩ := Fin.ext (by omega)
              have h2' := congrArg pair.1.1 h1'
              rw [pair.1.2.1, pair.1.2.1] at h2'
              have hv : u.1 + 1 = 0 := congrArg Fin.val h2'
              omega
            · have h0P := (numPar_eq_zero_iff x.1.1.1).mp x.1.1.2.2 ⟨(insPt pair.2 u).1, by omega⟩
              rw [hx_eq] at h0P
              change (insPt pair.2 u).1 + 1 <
                  (insMap pair.1.1 pair.2 ⟨(insPt pair.2 u).1, by omega⟩).1 →
                ∀ h : (insPt pair.2 u).1 + 1 < 2 * (m + 3),
                (insMap pair.1.1 pair.2 ⟨(insPt pair.2 u).1 + 1, h⟩).1 + 1 ≠
                  (insMap pair.1.1 pair.2 ⟨(insPt pair.2 u).1, by omega⟩).1 at h0P
              have hval_u := insMap_insPt_val pair.1.1 pair.2 u ⟨(insPt pair.2 u).1, by omega⟩ rfl
              set v : Fin (2 * (m + 2)) := ⟨u.1 + 1, hu1⟩
              have hadj1 := (insPt_adj pair.2 u v).mpr ⟨rfl, hup1⟩
              have hadj2 := (insPt_adj pair.2 (pair.1.1 v) (pair.1.1 u)).mpr ⟨huadj, hup2⟩
              have hlt' : (insPt pair.2 u).1 + 1 < (insPt pair.2 (pair.1.1 u)).1 := by
                have := (insPt_lt_iff pair.2 v (pair.1.1 u)).mpr hult
                rw [Fin.lt_def] at this; omega
              have hne := h0P (by rw [hval_u]; exact hlt') (by have := (insPt pair.2 v).2; omega)
              rw [hval_u, insMap_insPt_val pair.1.1 pair.2 v ⟨(insPt pair.2 u).1 + 1, by
                have := (insPt pair.2 v).2; omega⟩ hadj1] at hne
              exact hne hadj2
        have hgno : (pair.1.1 ⟨0, by omega⟩).1 ≠ 2 * (m + 2) - 1 := by
          rw [hg0]; omega
        have hgnw : (pair.1.1 ⟨2 * (m + 2) - 1, by omega⟩).1 ≠ (pair.1.1 ⟨0, by omega⟩).1 + 1 := by
          intro hwrap
          have hmem : (⟨pair.2.1, by omega⟩ : Fin (2 * (m + 3))) ∈ parSet x.1.1.1.1 := by
            rw [hx_eq, parSet_insDiag (by omega : 1 ≤ m + 2)]
            have hpeq : pair.2.1 = (pair.1.1 ⟨2 * (m + 2) - 1, by omega⟩).1 := by
              rw [hp_val, ← hg0, hwrap]
            simp [hpeq]
          have h0 : parSet x.1.1.1.1 = ∅ := Finset.card_eq_zero.mp x.1.1.2.2
          rw [h0] at hmem
          exact Finset.notMem_empty _ hmem
        ⟨pair.1.1, (isSimpleChord_iff_noOuter_and_noWrap (by omega) pair.1.1).mpr
          ⟨pair.1.2, hgL, hgP, hgno, hgnw⟩⟩
      refine ⟨toF, invF, ?_, ?_⟩
      · intro g
        ext1
        dsimp only [toF, invF]
        have hg := (isSimpleChord_iff_noOuter_and_noWrap (by omega) g.1).mp g.2
        have h := (insertRightEquiv (m + 2)).left_inv
          (⟨g.1, hg.1⟩, ⟨(g.1 ⟨0, by omega⟩).1 + 1, by
            have := (g.1 ⟨0, by omega⟩).2; omega⟩)
        exact congrArg (fun z => z.1.1) h
      · intro x
        ext1; ext1; ext1
        dsimp only [toF, invF]
        set pair := (insertRightEquiv (m + 2)).symm x.1.1.1
        have hx_eq : x.1.1.1 = insDiag pair.1 pair.2 :=
          ((insertRightEquiv (m + 2)).apply_symm_apply x.1.1.1).symm
        have hp_val : pair.2.1 = (x.1.1.1.1 ⟨0, by omega⟩).1 + 1 := by
          have h1 : pair.2.1 = (x.1.1.1.1 ⟨2 * (m + 2) + 1, by omega⟩).1 := rfl
          have h2 : (⟨2 * (m + 2) + 1, by omega⟩ : Fin (2 * (m + 3))) = ⟨2 * (m + 3) - 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [h1, h2]; exact x.2
        have hg0 : (pair.1.1 ⟨0, by omega⟩).1 = (x.1.1.1.1 ⟨0, by omega⟩).1 := by
          have h0e : (⟨0, by omega⟩ : Fin (2 * (m + 3))).1 =
              (insPt pair.2 ⟨0, by omega⟩).1 := by
            rw [insPt_val]; dsimp only; split_ifs <;> omega
          have hv : (x.1.1.1.1 ⟨0, by omega⟩).1 = (insPt pair.2 (pair.1.1 ⟨0, by omega⟩)).1 := by
            rw [hx_eq]
            exact insMap_insPt_val pair.1.1 pair.2 ⟨0, by omega⟩ ⟨0, by omega⟩ h0e
          rw [insPt_val] at hv
          split_ifs at hv <;> omega
        have hp_eq : (⟨(pair.1.1 ⟨0, by omega⟩).1 + 1, by omega⟩ : Fin (2 * (m + 2) + 1)) = pair.2 := by
          ext; dsimp only; omega
        rw [hp_eq]
        exact hx_eq.symm
  unfold barQ
  rw [hsplit]
  exact congrArg₂ (· + ·) (by convert h1.symm) (by convert h2.symm)

/-! Part 6: Analytic EGF, derivative jets (reusing oeis-a278992-c2), and bridge to a(n) -/

private def sFn (x : ℝ) := Real.sqrt (1 - 2 * x)
private def uFn (x : ℝ) := Real.exp (-1 - x + sFn x)
private def vFn (x : ℝ) := uFn x / sFn x
private def wFn (x : ℝ) := Real.exp (-x)
private def eFn (x : ℝ) := (2 - x) * wFn x
private def egfFn (x : ℝ) := uFn x + vFn x - eFn x
private def phiFn (x : ℝ) := Real.exp (-1 + sFn x) / sFn x
private def VFn (x : ℝ) := vFn x - wFn x
private abbrev J (f : ℝ → ℝ) (n : ℕ) := iteratedDeriv n f

private lemma dj {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    HasDerivAt (J f n) (J f (n + 1) x) x := by
  have h' : ContDiffAt ℝ ∞ (J f n) x := by
    induction n with
    | zero => simpa [J] using h
    | succ n ih =>
      unfold J
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (by simp)
  unfold J
  rw [iteratedDeriv_succ]
  exact (h'.differentiableAt (by simp)).hasDerivAt

private lemma eqd {f g : ℝ → ℝ} {x a b : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (h : ∀ᶠ y in 𝓝 x, f y = g y) : a = b :=
  (hf.congr_of_eventuallyEq (show g =ᶠ[𝓝 x] f from
    (show f =ᶠ[𝓝 x] g from h).symm)).unique hg

private lemma contDiff_helpers {x : ℝ} (hx : 0 < 1 - 2 * x) :
    ContDiffAt ℝ ∞ sFn x ∧
    ContDiffAt ℝ ∞ uFn x ∧
    ContDiffAt ℝ ∞ vFn x ∧
    ContDiffAt ℝ ∞ wFn x ∧
    ContDiffAt ℝ ∞ eFn x ∧
    ContDiffAt ℝ ∞ egfFn x ∧
    ContDiffAt ℝ ∞ phiFn x ∧
    ContDiffAt ℝ ∞ VFn x := by
  have hs : sFn x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have cs : ContDiffAt ℝ ∞ sFn x := by
    unfold sFn
    exact (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt hx.ne'
  have cu : ContDiffAt ℝ ∞ uFn x := (contDiffAt_const.sub contDiffAt_id |>.add cs).exp
  have cv : ContDiffAt ℝ ∞ vFn x := cu.div cs hs
  have cw : ContDiffAt ℝ ∞ wFn x := contDiffAt_id.neg.exp
  have ce : ContDiffAt ℝ ∞ eFn x := (contDiffAt_const.sub contDiffAt_id).mul cw
  have cf : ContDiffAt ℝ ∞ egfFn x := (cu.add cv).sub ce
  have cphi : ContDiffAt ℝ ∞ phiFn x := (contDiffAt_const.add cs).exp.div cs hs
  have cV : ContDiffAt ℝ ∞ VFn x := cv.sub cw
  exact ⟨cs, cu, cv, cw, ce, cf, cphi, cV⟩

set_option maxHeartbeats 1200000 in
private lemma jets (n : ℕ) (x : ℝ) (hx : 0 < 1 - 2 * x) :
    J egfFn n x = J uFn n x + J vFn n x - J eFn n x ∧
    J uFn (n + 1) x = -J uFn n x - J vFn n x ∧
    J wFn (n + 1) x = -J wFn n x ∧
    J eFn (n + 1) x = -J wFn n x - J eFn n x ∧
    (1 - 2 * x) * (J vFn (n + 1) x + J vFn n x) =
      J vFn n x - J uFn n x + 2 * n * (J vFn n x + J vFn (n - 1) x) := by
  induction n generalizing x with
  | zero =>
    have hs : 0 < sFn x := Real.sqrt_pos.2 hx
    have sq : sFn x ^ 2 = 1 - 2 * x := Real.sq_sqrt hx.le
    have dx := hasDerivAt_id' x
    have ds : HasDerivAt sFn (-1 / sFn x) x := by
      convert ((dx.const_mul 2).const_sub 1).sqrt hx.ne' using 1 <;> try rfl
      change -1 / sFn x = -(2 * 1) / (2 * sFn x)
      field_simp
    have du : HasDerivAt uFn (-uFn x - vFn x) x := by
      convert ((dx.const_sub (-1)).add ds).exp using 1 <;> try rfl
      change -uFn x - vFn x = uFn x * _
      unfold vFn
      field_simp
      ring
    have dv := du.div ds hs.ne'
    have dw : HasDerivAt wFn (-wFn x) x := by
      convert dx.neg.exp using 1 <;> try rfl
      change -wFn x = wFn x * -1
      ring
    have de := (dx.const_sub 2).mul dw
    simp only [J, iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_zero, mul_zero, zero_mul,
      add_zero]
    refine ⟨rfl, du.deriv, dw.deriv, ?_, ?_⟩
    · change deriv ((fun y : ℝ => 2 - y) * wFn) x = _
      unfold eFn
      rw [de.deriv]
      ring
    · change (1 - 2 * x) * (deriv (uFn / sFn) x + vFn x) = _
      rw [dv.deriv, ← sq]
      unfold vFn
      field_simp
      ring
  | succ n ih =>
    rcases contDiff_helpers hx with ⟨_, cu, cv, cw, ce, cf, _, _⟩
    have H := (show ∀ᶠ y in 𝓝 x, 0 < 1 - 2 * y from
      (show Continuous (fun y : ℝ => 1 - 2 * y) by fun_prop).continuousAt.eventually
        (lt_mem_nhds hx)).mono (fun y hy => ih y hy)
    refine ⟨eqd (dj cf n) (((dj cu n).add (dj cv n)).sub (dj ce n))
      (H.mono fun _ h => h.1), eqd (dj cu (n + 1)) ((dj cu n).neg.sub (dj cv n))
      (H.mono fun _ h => h.2.1), eqd (dj cw (n + 1)) (dj cw n).neg
      (H.mono fun _ h => h.2.2.1), eqd (dj ce (n + 1)) ((dj cw n).neg.sub (dj ce n))
      (H.mono fun _ h => h.2.2.2.1), ?_⟩
    have d := eqd ((((hasDerivAt_id' x).const_mul 2).const_sub 1).mul
      ((dj cv (n + 1)).add (dj cv n))) (((dj cv n).sub (dj cu n)).add
        (((dj cv n).add (dj cv (n - 1))).const_mul (2 * (n : ℝ))))
      (H.mono fun _ h => h.2.2.2.2)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp only [Pi.add_apply] at d
    cases n with
    | zero => simp only [Nat.cast_zero] at d ⊢; linear_combination d
    | succ k => rw [Nat.add_sub_cancel] at d; linear_combination d

private lemma phi_jet (m : ℕ) (x : ℝ) (hx : 0 < 1 - 2 * x) :
    (1 - 2 * x) * J phiFn (m + 2) x = (2 * (m : ℝ) + 3) * J phiFn (m + 1) x + J phiFn m x := by
  induction m generalizing x with
  | zero =>
    have hphi1 : ∀ y, 0 < 1 - 2 * y →
        J phiFn 1 y = phiFn y * (1 - sFn y) / (1 - 2 * y) := by
      intro y hy
      have hs : 0 < sFn y := Real.sqrt_pos.2 hy
      have sq : sFn y ^ 2 = 1 - 2 * y := Real.sq_sqrt hy.le
      have dy := hasDerivAt_id' y
      have ds : HasDerivAt sFn (-1 / sFn y) y := by
        convert ((dy.const_mul 2).const_sub 1).sqrt hy.ne' using 1 <;> try rfl
        change -1 / sFn y = -(2 * 1) / (2 * sFn y)
        field_simp
      have dexp : HasDerivAt (fun z => Real.exp (-1 + sFn z))
          (Real.exp (-1 + sFn y) * (-1 / sFn y)) y :=
        (ds.const_add (-1 : ℝ)).exp
      have dphi := dexp.div ds hs.ne'
      rw [J, iteratedDeriv_one]
      change deriv ((fun z => Real.exp (-1 + sFn z)) / sFn) y = _
      rw [dphi.deriv, ← sq]
      unfold phiFn
      have hne : sFn y ≠ 0 := hs.ne'
      field_simp
      ring
    have hs : 0 < sFn x := Real.sqrt_pos.2 hx
    have sq : sFn x ^ 2 = 1 - 2 * x := Real.sq_sqrt hx.le
    have cphi := (contDiff_helpers hx).2.2.2.2.2.2.1
    have H := (show ∀ᶠ y in 𝓝 x, 0 < 1 - 2 * y from
      (show Continuous (fun y : ℝ => 1 - 2 * y) by fun_prop).continuousAt.eventually
        (lt_mem_nhds hx)).mono (fun y hy => hphi1 y hy)
    have dx := hasDerivAt_id' x
    have ds : HasDerivAt sFn (-1 / sFn x) x := by
      convert ((dx.const_mul 2).const_sub 1).sqrt hx.ne' using 1 <;> try rfl
      change -1 / sFn x = -(2 * 1) / (2 * sFn x)
      field_simp
    have dphi1 : HasDerivAt (J phiFn 1) (J phiFn 2 x) x := dj cphi 1
    have dphi0 : HasDerivAt phiFn (J phiFn 1 x) x := by
      simpa [J] using dj cphi 0
    have drhs := ((dphi0.mul ((hasDerivAt_const x (1 : ℝ)).sub ds)).div
      ((dx.const_mul 2).const_sub 1) hx.ne')
    have heq := eqd dphi1 drhs H
    have hp1 := hphi1 x hx
    simp only [Nat.cast_zero, mul_zero, zero_add, Pi.mul_apply, Pi.sub_apply] at heq hp1 ⊢
    rw [heq]
    have hne : 1 - 2 * x ≠ 0 := hx.ne'
    have hsne : sFn x ≠ 0 := hs.ne'
    have hp0 : J phiFn 0 x = phiFn x := by simp [J]
    rw [hp0, hp1]
    field_simp
    rw [← sq]
    ring
  | succ m ih =>
    have cphi := (contDiff_helpers hx).2.2.2.2.2.2.1
    have H := (show ∀ᶠ y in 𝓝 x, 0 < 1 - 2 * y from
      (show Continuous (fun y : ℝ => 1 - 2 * y) by fun_prop).continuousAt.eventually
        (lt_mem_nhds hx)).mono (fun y hy => ih y hy)
    have d := eqd
      ((((hasDerivAt_id' x).const_mul 2).const_sub 1).mul (dj cphi (m + 2)))
      (((dj cphi (m + 1)).const_mul (2 * (m : ℝ) + 3)).add (dj cphi m))
      H
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination d

private lemma J_phi_zero_eq_LSeq (m : ℕ) : J phiFn m 0 = (LSeq m : ℝ) := by
  have h0 : J phiFn 0 0 = 1 := by
    simp [J, phiFn, sFn]
  have h1 : J phiFn 1 0 = 0 := by
    have hs : 0 < sFn 0 := by simp [sFn]
    have dx := hasDerivAt_id' (0 : ℝ)
    have ds : HasDerivAt sFn (-1 / sFn 0) 0 := by
      convert ((dx.const_mul 2).const_sub 1).sqrt (by norm_num : (1 - 2 * (0 : ℝ)) ≠ 0) using 1
      · rfl
      · change -1 / sFn 0 = -(2 * 1) / (2 * sFn 0); field_simp
    have dexp : HasDerivAt (fun z => Real.exp (-1 + sFn z))
        (Real.exp (-1 + sFn 0) * (-1 / sFn 0)) 0 :=
      (ds.const_add (-1 : ℝ)).exp
    have dphi := dexp.div ds hs.ne'
    rw [J, iteratedDeriv_one]
    change deriv ((fun z => Real.exp (-1 + sFn z)) / sFn) 0 = 0
    rw [dphi.deriv]
    simp [sFn]
  have hrec : ∀ k, J phiFn (k + 2) 0 = (2 * (k : ℝ) + 3) * J phiFn (k + 1) 0 + J phiFn k 0 := by
    intro k
    have h := phi_jet k 0 (by norm_num)
    linarith
  have hpair : ∀ k, J phiFn k 0 = (LSeq k : ℝ) ∧ J phiFn (k + 1) 0 = (LSeq (k + 1) : ℝ) := by
    intro k
    induction k with
    | zero =>
      rw [h0, h1, LSeq_zero, LSeq_one]
      simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec k, ih.1, ih.2, LSeq_rec k]
      push_cast; ring
  exact (hpair m).1

private lemma J_v_eq_leibniz (n : ℕ) (x : ℝ) (hx : 0 < 1 - 2 * x) :
    J vFn n x = wFn x * ∑ s ∈ Finset.range (n + 1),
      (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s) x := by
  induction n generalizing x with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul, J,
      iteratedDeriv_zero]
    unfold vFn uFn wFn phiFn
    rw [show -1 - x + sFn x = -x + (-1 + sFn x) by ring, Real.exp_add]
    ring
  | succ n ih =>
    rcases contDiff_helpers hx with ⟨_, _, cv, cw, _, _, cphi, _⟩
    have H := (show ∀ᶠ y in 𝓝 x, 0 < 1 - 2 * y from
      (show Continuous (fun y : ℝ => 1 - 2 * y) by fun_prop).continuousAt.eventually
        (lt_mem_nhds hx)).mono (fun y hy => ih y hy)
    have dw : HasDerivAt wFn (-wFn x) x := by
      have h := (jets 0 x hx).2.2.1
      have hd := dj cw 0
      simpa [J, h] using hd
    have dsum : HasDerivAt
        (fun y => ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s) y)
        (∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) x) x := by
      have := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun s _ =>
        ((dj cphi (n - s)).const_mul ((n.choose s : ℝ) * (-1 : ℝ) ^ s)))
      exact this
    have dprod := dw.mul dsum
    have heq := eqd (dj cv n) dprod H
    rw [heq]
    have hsplit : ∑ s ∈ Finset.range (n + 1 + 1),
        ((n + 1).choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n + 1 - s) x =
        (∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) x) -
        (∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s) x) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      have hexp : ∀ s ∈ Finset.range (n + 1),
          ((n.choose s : ℝ) + (n.choose (s + 1) : ℝ)) * (-1 : ℝ) ^ (s + 1) * J phiFn (n - s) x =
          ((n.choose (s + 1) : ℝ) * (-1 : ℝ) ^ (s + 1) * J phiFn (n - s) x) -
          ((n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s) x) := by
        intro s _; rw [pow_succ]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib]
      have hshift : (∑ s ∈ Finset.range (n + 1),
          (n.choose (s + 1) : ℝ) * (-1 : ℝ) ^ (s + 1) * J phiFn (n - s) x) + J phiFn (n + 1) x =
          ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) x := by
        have h1 := Finset.sum_range_succ'
          (fun s => (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) x) (n + 1)
        have h2 := Finset.sum_range_succ
          (fun s => (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) x) (n + 1)
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at h1
        have hzero : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
        simp only [hzero, Nat.cast_zero, zero_mul, add_zero] at h2
        rw [← h2, h1]
        congr 1
        apply Finset.sum_congr rfl
        intro s hs
        simp only [Finset.mem_range] at hs
        by_cases hlt : s + 1 ≤ n
        · have hsub' : n - (s + 1) + 1 = n - s := by omega
          rw [hsub']
        · have hcz : n.choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hcz]
      linarith
    rw [hsplit]
    ring

private lemma J_v_add_eq_barA (n : ℕ) :
    J vFn (n + 1) 0 + J vFn n 0 = (barA n : ℝ) := by
  rw [J_v_eq_leibniz (n + 1) 0 (by norm_num), J_v_eq_leibniz n 0 (by norm_num)]
  have hw0 : wFn 0 = 1 := by simp [wFn]
  rw [hw0, one_mul, one_mul]
  have h1 : (∑ s ∈ Finset.range (n + 1 + 1),
      ((n + 1).choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n + 1 - s) 0) +
      (∑ s ∈ Finset.range (n + 1),
        (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s) 0) =
      ∑ s ∈ Finset.range (n + 1),
        (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) 0 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
    have hexp : ∀ s ∈ Finset.range (n + 1),
        ((n.choose s : ℝ) + (n.choose (s + 1) : ℝ)) * (-1 : ℝ) ^ (s + 1) * J phiFn (n - s) 0 =
        ((n.choose (s + 1) : ℝ) * (-1 : ℝ) ^ (s + 1) * J phiFn (n - s) 0) -
        ((n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s) 0) := by
      intro s _; rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib]
    have hshift : (∑ s ∈ Finset.range (n + 1),
        (n.choose (s + 1) : ℝ) * (-1 : ℝ) ^ (s + 1) * J phiFn (n - s) 0) + J phiFn (n + 1) 0 =
        ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) 0 := by
      have ha := Finset.sum_range_succ'
        (fun s => (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) 0) (n + 1)
      have hb := Finset.sum_range_succ
        (fun s => (n.choose s : ℝ) * (-1 : ℝ) ^ s * J phiFn (n - s + 1) 0) (n + 1)
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at ha
      have hzero : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
      simp only [hzero, Nat.cast_zero, zero_mul, add_zero] at hb
      rw [← hb, ha]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_range] at hs
      by_cases hlt : s + 1 ≤ n
      · have hsub' : n - (s + 1) + 1 = n - s := by omega
        rw [hsub']
      · have hcz : n.choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hcz]
    linarith
  rw [h1]
  have hbarA : ((barA n : ℤ) : ℝ) =
      ∑ s ∈ Finset.range (n + 1), (-1 : ℝ) ^ s * (n.choose s : ℝ) * (LSeq (n - s + 1) : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) (barA_formula n)
    simpa [Int.cast_sum] using h
  rw [← Int.cast_natCast (R := ℝ), hbarA]
  apply Finset.sum_congr rfl
  intro s _
  rw [J_phi_zero_eq_LSeq]
  ring

private lemma J_V_eq (n : ℕ) (x : ℝ) (hx : 0 < 1 - 2 * x) :
    J VFn n x = J vFn n x - J wFn n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rcases contDiff_helpers hx with ⟨_, _, cv, cw, _, _, _, cV⟩
    have H := (show ∀ᶠ y in 𝓝 x, 0 < 1 - 2 * y from
      (show Continuous (fun y : ℝ => 1 - 2 * y) by fun_prop).continuousAt.eventually
        (lt_mem_nhds hx)).mono (fun y hy => ih y hy)
    exact eqd (dj cV n) ((dj cv n).sub (dj cw n)) H

private lemma barQ_eq_J_V (n : ℕ) (hn : 1 ≤ n) : (barQ n : ℝ) = J VFn n 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero =>
    rw [barQ_one, J_V_eq 1 0 (by norm_num)]
    have hv1 : J vFn 1 0 = -1 := by
      have h := (jets 0 0 (by norm_num)).2.2.2.2
      simp only [J, iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, mul_zero, sub_zero,
        one_mul, zero_mul, add_zero, vFn, uFn, sFn] at h ⊢
      norm_num at h
      linarith
    have hw1 : J wFn 1 0 = -1 := by
      have h := (jets 0 0 (by norm_num)).2.2.1
      simp only [J, iteratedDeriv_zero, wFn, neg_zero, Real.exp_zero] at h
      linarith
    rw [hv1, hw1]
    norm_num
  | succ k ih =>
    have hrec : (barQ (k + 2) : ℝ) + (barQ (k + 1) : ℝ) = (barA (k + 1) : ℝ) := by
      exact_mod_cast barQ_rec k
    have hV : J VFn (k + 2) 0 + J VFn (k + 1) 0 = (barA (k + 1) : ℝ) := by
      rw [J_V_eq (k + 2) 0 (by norm_num), J_V_eq (k + 1) 0 (by norm_num)]
      have hw := (jets (k + 1) 0 (by norm_num)).2.2.1
      have hv := J_v_add_eq_barA (k + 1)
      linarith
    linarith

private lemma a_eq_J_egf (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) = J egfFn n 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero =>
    rw [a_one]
    have H0 := jets 0 0 (by norm_num)
    have H1 := jets 1 0 (by norm_num)
    have hv1 : J vFn 1 0 = -1 := by
      have h := H0.2.2.2.2
      simp only [J, iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, mul_zero, sub_zero,
        one_mul, zero_mul, add_zero, vFn, uFn, sFn] at h ⊢
      norm_num at h; linarith
    have hu0 : J uFn 0 0 = 1 := by simp [J, uFn, sFn]
    have hv0 : J vFn 0 0 = 1 := by simp [J, vFn, uFn, sFn]
    have hw0 : J wFn 0 0 = 1 := by simp [J, wFn]
    have he0 : J eFn 0 0 = 2 := by simp [J, eFn, wFn]
    have hu1 : J uFn 1 0 = -2 := by linarith [H0.2.1]
    have he1 : J eFn 1 0 = -3 := by linarith [H0.2.2.2.1]
    have hegf1 : J egfFn 1 0 = 0 := by linarith [H1.1]
    rw [hegf1]; simp
  | succ k ih =>
    have hrec : (a (k + 2) : ℝ) + (a (k + 1) : ℝ) = (barQ (k + 2) : ℝ) := by
      exact_mod_cast a_rec k
    have hE : J egfFn (k + 2) 0 + J egfFn (k + 1) 0 = J VFn (k + 2) 0 := by
      have H1 := jets (k + 1) 0 (by norm_num)
      have H2 := jets (k + 2) 0 (by norm_num)
      rw [J_V_eq (k + 2) 0 (by norm_num)]
      linarith [H1.1, H1.2.1, H1.2.2.1, H1.2.2.2.1, H2.1]
    rw [barQ_eq_J_V (k + 2) (by omega)] at hrec
    linarith

end

end OMA.P_oeis_a278992_c3

open OMA.P_oeis_a278992_c3

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278992_c3.main := by
  intro n hn
  suffices hR :
      (2 - (n : ℝ)) * (a n : ℝ)
      + (2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 7) * (a (n - 1) : ℝ)
      + (6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 11) * (a (n - 2) : ℝ)
      + ((n : ℝ) - 1) * (6 * (n : ℝ) - 11) * (a (n - 3) : ℝ)
      + 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (a (n - 4) : ℝ) = 0 by
    exact_mod_cast hR
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
  have hk : 1 ≤ k := by omega
  rw [a_eq_J_egf (k + 4) (by omega), a_eq_J_egf (k + 3) (by omega),
      a_eq_J_egf (k + 2) (by omega), a_eq_J_egf (k + 1) (by omega),
      a_eq_J_egf k hk]
  have H (m : ℕ) := jets m 0 (by norm_num)
  have V (m : ℕ) : J vFn (m + 1 + 1) 0 =
      -J uFn (m + 1) 0 + 2 * ((m : ℝ) + 1) * (J vFn (m + 1) 0 + J vFn m 0) := by
    have d := (H (m + 1)).2.2.2.2
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_zero, sub_zero, one_mul] at d
    linear_combination d
  have A (m : ℕ) : J egfFn m 0 = J uFn m 0 + J vFn m 0 - J eFn m 0 := (H m).1
  simp only [A]
  rw [(H (k + 3)).2.1, (H (k + 3)).2.2.2.1, V (k + 2)]
  rw [(H (k + 2)).2.1, (H (k + 2)).2.2.2.1, (H (k + 2)).2.2.1, V (k + 1)]
  rw [(H (k + 1)).2.1, (H (k + 1)).2.2.2.1, (H (k + 1)).2.2.1, V k]
  rw [(H k).2.1, (H k).2.2.2.1, (H k).2.2.1]
  have E (j : ℕ) : J eFn j 0 = ((j : ℝ) + 2) * J wFn j 0 := by
    induction j with
    | zero => simp [J, eFn]
    | succ j ih =>
      rw [(H j).2.2.2.1, (H j).2.2.1, ih, Nat.cast_succ]
      ring
  rw [E k]
  push_cast
  ring
