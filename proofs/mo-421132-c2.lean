import OMAStatements.S_mo_421132_c2

open OMA.S_mo_421132_c2

theorem OMA.solution : type_of% @OMA.S_mo_421132_c2.main := by
  intro I R X G _ _ _ _ _ D sep hb
  obtain ⟨p, hp⟩ := sep
  have adj (x y : X) (i : I) :
      D.val (D.adjust x y) i = D.val x i + (D.val y (D.succ i) - D.val y i) := by
    simp only [Sequences.adjust, D.val_add, D.val_shift, D.val_scale]
    ring
  have conv_add {x y : X} {a b : R} (hx : D.Converges x a)
      (hy : D.Converges y b) : D.Converges (D.add x y) (a + b) := by
    intro e he
    obtain ⟨n, hn⟩ := hx (e / 2) (by positivity)
    obtain ⟨m, hm⟩ := hy (e / 2) (by positivity)
    refine ⟨max n m, fun i hi => ?_⟩
    have h₁ := abs_le.mp (hn i ((le_max_left n m).trans hi))
    have h₂ := abs_le.mp (hm i ((le_max_right n m).trans hi))
    rw [D.val_add, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have conv_scale (c : R) {x : X} {a : R} (hx : D.Converges x a) :
      D.Converges (D.scale c x) (c * a) := by
    intro e he
    have hpos : 0 < |c| + 1 := by positivity
    obtain ⟨n, hn⟩ := hx (e / (|c| + 1)) (div_pos he hpos)
    refine ⟨n, fun i hi => ?_⟩
    rw [D.val_scale, ← mul_sub, abs_mul]
    calc
      |c| * |D.val x i - a| ≤ (|c| + 1) * |D.val x i - a| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (|c| + 1) * (e / (|c| + 1)) := mul_le_mul_of_nonneg_left (hn i hi) hpos.le
      _ = e := by field_simp
  have conv_const (a : R) : D.Converges (D.const a) a := by
    intro e he
    exact ⟨D.first, fun i _ => by simpa only [D.val_const, sub_self, abs_zero] using he.le⟩
  have regular {x : X} {a : R} (hx : D.Converges x a) : D.mem p x a := by
    apply (hp x a).2
    refine ⟨D.const 0, ?_⟩
    have h : D.adjust x (D.const 0) = x := D.ext _ _ fun i => by
      simp only [adj, D.val_const, sub_self, add_zero]
    rwa [h]
  have pa {x z : X} {a b : R} (hx : D.mem p x a) (hz : D.mem p z b) :
      D.mem p (D.add x z) (a + b) := by
    obtain ⟨y, hy⟩ := (hp x a).1 hx
    obtain ⟨w, hw⟩ := (hp z b).1 hz
    refine (hp _ _).2 ⟨D.add y w, ?_⟩
    have h : D.adjust (D.add x z) (D.add y w) =
        D.add (D.adjust x y) (D.adjust z w) := D.ext _ _ fun i => by
      simp only [adj, D.val_add]
      ring
    rw [h]
    exact conv_add hy hw
  have ps (c : R) {x : X} {a : R} (hx : D.mem p x a) :
      D.mem p (D.scale c x) (c * a) := by
    obtain ⟨y, hy⟩ := (hp x a).1 hx
    refine (hp _ _).2 ⟨D.scale c y, ?_⟩
    have h : D.adjust (D.scale c x) (D.scale c y) =
        D.scale c (D.adjust x y) := D.ext _ _ fun i => by
      simp only [adj, D.val_scale]
      ring
    rw [h]
    exact conv_scale c hy
  have upper {x y : X} {a M : R} (hy : D.Converges (D.adjust x y) a)
      (hM : ∀ i, D.val x i ≤ M) : a ≤ M := by
    by_contra! h
    have he : 0 < (a - M) / 2 := by linarith
    obtain ⟨n, hn⟩ := hy _ he
    obtain ⟨s, hs, hsmin⟩ := D.tailSup y n
    have hsmall : s ≤ s - (a - M) / 2 := hsmin _ fun i hi => by
      have h₁ := (abs_le.mp (hn i hi)).1
      rw [adj] at h₁
      have h₂ := hs (D.succ i) (hi.trans (D.advance i).le)
      linarith [hM i]
    linarith
  have pb {x : X} {a : R} (hx : D.mem p x a) (M : R)
      (hM : ∀ i, |D.val x i| ≤ M) : |a| ≤ M := by
    obtain ⟨y, hy⟩ := (hp x a).1 hx
    have h₁ := upper hy fun i => (abs_le.mp (hM i)).2
    obtain ⟨z, hz⟩ := (hp _ _).1 (ps (-1) hx)
    have h₂ := upper hz (M := M) fun i => by
      rw [D.val_scale]
      linarith [(abs_le.mp (hM i)).1]
    exact abs_le.mpr ⟨by linarith, h₁⟩
  have pcontract : D.Contraction p := by
    refine ⟨regular (conv_const 0), pa, ps, ?_, pb⟩
    intro x a b ha hb'
    have h := pb (pa ha (ps (-1) hb')) 0 fun i => by
      rw [D.val_add, D.val_scale]
      simp
    have hz := (abs_le.mp h)
    linarith [hz.1, hz.2]
  obtain ⟨g, hg, ht, hext⟩ := hb p pcontract
  refine ⟨g, ⟨hg, ht, hext _ _ (regular (conv_const 1)), ?_, ?_, ?_⟩⟩
  · intro x a hx hpos
    obtain ⟨M, hM⟩ := D.bounded x
    have h := hg.bound (hg.add (hext _ _ (regular (conv_const M))) (hg.scale (-1) hx))
        M fun i => by
      rw [D.val_add, D.val_const, D.val_scale, abs_le]
      have hi := (abs_le.mp (hM i)).2
      constructor <;> linarith [hpos i]
    linarith [(abs_le.mp h).2]
  · intro x a hx
    have hd : D.mem p (D.add (D.shift x) (D.scale (-1) x)) 0 := by
      refine (hp _ _).2 ⟨D.scale (-1) x, ?_⟩
      have h : D.adjust (D.add (D.shift x) (D.scale (-1) x)) (D.scale (-1) x) =
          D.const 0 := D.ext _ _ fun i => by
        simp only [adj, D.val_add, D.val_scale, D.val_shift, D.val_const]
        ring
      rw [h]
      exact conv_const 0
    have h := hg.add hx (hext _ _ hd)
    have eqx : D.add x (D.add (D.shift x) (D.scale (-1) x)) = D.shift x :=
      D.ext _ _ fun i => by
        simp only [D.val_add, D.val_scale]
        ring
    rwa [eqx, add_zero] at h
  · intro x a hx
    exact hext _ _ (regular hx)
