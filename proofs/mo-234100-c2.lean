import OMAStatements.S_mo_234100_c2

open OMA.S_mo_234100_c2 MvPolynomial

namespace OMA
variable {p : ℕ} [Fact p.Prime]

private def pt {ι : Type} (c : ι → ZMod p) (a b : ZMod p) :
    Option (Option ι) → ZMod p
  | none => a
  | some none => b
  | some (some i) => c i * a

private theorem line_on {ι : Type} (c : ι → ZMod p) (a b : ZMod p) :
    OnCone (line c) (pt c a b) := by
  rintro f ⟨i, rfl⟩
  simp [pt]

private theorem line_coord {ι : Type} {c : ι → ZMod p} {x}
    (hx : OnCone (line c) x) (i : ι) :
    x (some (some i)) = c i * x none := by
  have h := hx _ ⟨i, rfl⟩
  simpa [sub_eq_zero] using h

private theorem pointed {ι : Type} (c : ι → ZMod p) :
    PointedVariety 1 (line c) := by
  refine ⟨?_, ?_, pt c 0 1, ?_, line_on c 0 1⟩
  · rintro f ⟨i, rfl⟩
    exact ⟨1, le_rfl, (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩
  · classical
    let K := AlgebraicClosure (ZMod p)
    let z : Option (Option ι) → MvPolynomial Bool K
      | none => X false
      | some none => X true
      | some (some i) => C (algebraMap (ZMod p) K (c i)) * X false
    let s := eval₂Hom C z
    intro g h hgh
    have eval_s (v : Bool → K) (f : MvPolynomial (Option (Option ι)) K) :
        eval v (s f) = eval (fun i => eval v (z i)) f := by
      change (eval v).comp s f = _
      congr 1
      ext i <;> simp [s]
    have hzero (f : MvPolynomial (Option (Option ι)) K)
        (hf : ∀ x : Option (Option ι) → K,
          (∀ F ∈ line c, eval₂ (algebraMap (ZMod p) K) x F = 0) → eval x f = 0) :
        s f = 0 := by
      apply MvPolynomial.funext
      intro v
      rw [eval_s]
      apply hf
      rintro _ ⟨i, rfl⟩
      simp [z]
    have back (f : MvPolynomial (Option (Option ι)) K) (hf : s f = 0)
        (x : Option (Option ι) → K)
        (hx : ∀ F ∈ line c, eval₂ (algebraMap (ZMod p) K) x F = 0) :
        eval x f = 0 := by
      let v : Bool → K := fun b => if b then x (some none) else x none
      have he : (fun i => eval v (z i)) = x := by
        funext i
        rcases i with _ | (_ | i)
        · simp [z, v]
        · simp [z, v]
        · have hh := hx _ ⟨i, rfl⟩
          simp [sub_eq_zero] at hh
          simpa [z, v] using hh.symm
      simpa [hf, he] using (eval_s v f).symm
    have hh := hzero (g * h) hgh
    rw [map_mul, mul_eq_zero] at hh
    exact hh.imp (back g) (back h)
  · intro h
    exact one_ne_zero (congrFun h (some none))

private theorem small_of_val {ι : Type} {E : Set (MvPolynomial ι (ZMod p))}
    {x : ι → ZMod p} {B : ℕ} (hn : x ≠ 0) (hx : OnCone E x)
    (hb : ∀ i, (if x i = 0 then p else (x i).val) ≤ B) : Small E B := by
  let a := fun i => if x i = 0 then p else (x i).val
  have ha : (fun i => (a i : ZMod p)) = x := by
    funext i
    by_cases hi : x i = 0 <;> simp [a, hi, ZMod.natCast_zmod_val]
  exact ⟨a, fun i => ⟨by
    by_cases hi : x i = 0
    · simp only [a, hi, if_true]
      exact (Fact.out : p.Prime).pos
    · have hp : (x i).val ≠ 0 := by simpa using hi
      simp [a, hi, Nat.one_le_iff_ne_zero, hp], hb i⟩, ha ▸ hn, ha ▸ hx⟩

private theorem val_le {B : ℕ} (hB : B < p) {a : ℕ} (ha : 1 ≤ a ∧ a ≤ B) :
    ((a : ZMod p).val) = a :=
  ZMod.val_cast_of_lt (lt_of_le_of_lt ha.2 hB)

private theorem torus_bound {ι : Type} [Fintype ι] [Nonempty ι]
    {D B : ℕ} {E : Set (MvPolynomial ι (ZMod p))}
    (hE : PointedVariety D E) (hT : MeetsTorus E)
    (hB : Fintype.card ι * (p - 1 - B) < p - 1) : Small E B := by
  classical
  obtain ⟨x, hn, hx⟩ := hT
  let bad (i : ι) := (Finset.Ico (B+1) p).image
    (fun n : ℕ => (n : ZMod p) / x i)
  let allBad := Finset.univ.biUnion bad
  have hc : allBad.card ≤ Fintype.card ι * (p - 1 - B) := by
    calc
      _ ≤ ∑ i : ι, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : ι, (p - 1 - B) := Finset.sum_le_sum fun i _ => by
        have := Finset.card_image_le (s := Finset.Ico (B+1) p)
          (f := fun n => (n : ZMod p) / x i)
        rw [Nat.card_Ico] at this
        simpa only [bad, Nat.sub_sub, Nat.add_comm] using this
      _ = _ := by simp
  have he : ∃ a : ZMod p, a ≠ 0 ∧ a ∉ allBad := by
    by_contra! hh
    have hs : (Finset.univ.erase (0 : ZMod p)) ⊆ allBad := by
      intro a ha
      exact hh a (Finset.mem_erase.mp ha).1
    have := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at this
    omega
  obtain ⟨a, ha, hab⟩ := he
  have hax (i : ι) : a * x i ≠ 0 := mul_ne_zero ha (hn i)
  apply small_of_val (x := fun i => a * x i)
  · intro hh
    exact hax (Classical.arbitrary ι) (congrFun hh _)
  · intro f hf
    obtain ⟨d, _, hd⟩ := hE.1 f hf
    have hs : eval (fun i => a * x i) f = a ^ d * eval x f := by
      conv_lhs => rw [f.as_sum]
      conv_rhs => rw [f.as_sum]
      simp only [map_sum, eval_monomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ← hd.degree_eq_sum_deg_support hm]
      ac_rfl
    rw [hs, hx f hf, mul_zero]
  · intro i
    simp only [hax i, if_false]
    by_contra! hv
    apply hab
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨
      (a * x i).val, Finset.mem_Ico.mpr ⟨hv, ZMod.val_lt _⟩, ?_⟩⟩
    rw [ZMod.natCast_zmod_val, mul_div_cancel_right₀ _ (hn i)]

private theorem signed_bound {k : ℕ} (c : Fin k × Bool → ZMod p)
    (hc : c = fun i => if i.2 then ((i.1.val + 1 : ℕ) : ZMod p)
      else -((i.1.val + 1 : ℕ) : ZMod p)) (hk : 1 ≤ k) (hkp : k < p) :
    IsLeast {B : ℕ | Small (line c) B} (p - p / (k + 1)) := by
  subst c
  let q := p / (k + 1)
  have hq : 0 < q := Nat.div_pos (by omega) (by omega)
  have hmul : (k + 1) * q ≤ p := Nat.mul_div_le _ _
  have hlt : p < (k + 1) * (q + 1) := by
    have h := Nat.mod_add_div p (k + 1)
    have h' := Nat.mod_lt p (show 0 < k + 1 by omega)
    rw [Nat.mul_succ]
    change p % (k + 1) + (k + 1) * q = p at h
    omega
  have hqq : q ≤ p - q := by
    have hh := Nat.mul_le_mul_right q hk
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hqp : q < p := by omega
  have val_product (j : Fin k) :
      ((((j.val+1 : ℕ) : ZMod p) * (q : ZMod p))).val = (j.val+1) * q := by
    have hm := Nat.mul_le_mul_right q (show j.val+1 ≤ k by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hh : (j.val+1) * q < p := by omega
    rw [← Nat.cast_mul, ZMod.val_cast_of_lt hh]
  refine ⟨?_, ?_⟩
  · let c : Fin k × Bool → ZMod p := fun i =>
      if i.2 then ((i.1.val + 1 : ℕ) : ZMod p) else -((i.1.val + 1 : ℕ) : ZMod p)
    change Small (line c) (p - q)
    have hqn : (q : ZMod p) ≠ 0 := by
      intro h
      have hv := ZMod.val_cast_of_lt hqp
      rw [h, ZMod.val_zero] at hv
      omega
    apply small_of_val (x := pt c (q : ZMod p) (q : ZMod p))
      (fun h => hqn (congrFun h none)) (line_on c _ _)
    intro i
    rcases i with _ | (_ | ⟨j,b⟩)
    · simpa [pt, hqn, ZMod.val_cast_of_lt hqp] using hqq
    · simpa [pt, hqn, ZMod.val_cast_of_lt hqp] using hqq
    · let z : ZMod p := ((j.val+1 : ℕ) : ZMod p) * (q : ZMod p)
      have hz : z.val = (j.val+1) * q := val_product j
      have hqz : q ≤ z.val := by rw [hz, Nat.add_mul, one_mul]; omega
      have hzp : z.val ≤ p - q := by
        have hm := Nat.mul_le_mul_right q (show j.val+1 ≤ k by omega)
        rw [Nat.add_mul, one_mul] at hmul
        omega
      have hzn : z ≠ 0 := by
        intro h
        rw [h, ZMod.val_zero] at hqz
        omega
      letI : NeZero z := ⟨hzn⟩
      cases b
      · have he : pt c (q : ZMod p) (q : ZMod p) (some (some (j,false))) = -z := by
          simp only [pt, c, Bool.false_eq_true, if_false, neg_mul, z]
        rw [he]
        simp only [neg_eq_zero, hzn, if_false, ZMod.val_neg_of_ne_zero]
        omega
      · change (if z = 0 then p else z.val) ≤ p - q
        simpa [hzn] using hzp
  · intro B hB
    change p - q ≤ B
    by_contra! hltB
    obtain ⟨a, ha, _, hz⟩ := hB
    have hBp : B < p := by omega
    let t : ZMod p := (a none : ZMod p)
    have ht : t ≠ 0 := by
      intro he
      have hv := val_le hBp (ha none)
      change t.val = a none at hv
      rw [he, ZMod.val_zero] at hv
      have := (ha none).1
      omega
    have coord (j : Fin k) (b : Bool) :
        (a (some (some (j,b))) : ZMod p) =
          if b then ((j.val+1 : ℕ) : ZMod p) * t
          else -(((j.val+1 : ℕ) : ZMod p) * t) := by
      have h := line_coord hz (j,b)
      cases b <;>
        simpa only [Bool.false_eq_true, if_false, if_true, neg_mul, t] using h
    have bounds (j : Fin k) (b : Bool) :
        q < (if b then ((j.val+1 : ℕ) : ZMod p) * t
          else -(((j.val+1 : ℕ) : ZMod p) * t)).val ∧
        (if b then ((j.val+1 : ℕ) : ZMod p) * t
          else -(((j.val+1 : ℕ) : ZMod p) * t)).val < p - q := by
      let z : ZMod p := ((j.val+1 : ℕ) : ZMod p) * t
      have hpos : z.val ≤ B := by
        rw [← show (a (some (some (j,true))) : ZMod p) = z from coord j true]
        rw [val_le hBp (ha _)]
        exact (ha _).2
      have hneg : (-z).val ≤ B := by
        rw [← show (a (some (some (j,false))) : ZMod p) = -z from coord j false]
        rw [val_le hBp (ha _)]
        exact (ha _).2
      have hzn : z ≠ 0 := by
        intro h
        have hv := val_le hBp (ha (some (some (j,true))))
        rw [show (a (some (some (j,true))) : ZMod p) = z from coord j true, h,
          ZMod.val_zero] at hv
        have := (ha (some (some (j,true)))).1
        omega
      letI : NeZero z := ⟨hzn⟩
      have hsum := ZMod.val_neg_of_ne_zero z
      have hv := ZMod.val_lt z
      cases b
      · change q < (-z).val ∧ (-z).val < p - q
        omega
      · change q < z.val ∧ z.val < p - q
        omega
    let F : Fin (k+1) × Fin (q+1) → ZMod p := fun ij =>
      (ij.1.val : ZMod p) * t + (ij.2.val : ZMod p)
    have sep (i i' : Fin (k+1)) (j j' : Fin (q+1))
        (hi : i.val < i'.val) (he : F (i,j) = F (i',j')) : False := by
      let m : Fin k := ⟨i'.val - i.val - 1, by omega⟩
      have hm : m.val + 1 + i.val = i'.val := by dsimp [m]; omega
      have hc' : ((m.val+1 : ℕ) : ZMod p) + (i.val : ZMod p) = (i'.val : ZMod p) := by
        rw [← Nat.cast_add, hm]
      change (i.val : ZMod p) * t + (j.val : ZMod p) =
        (i'.val : ZMod p) * t + (j'.val : ZMod p) at he
      rw [← hc', add_mul] at he
      by_cases hj : j'.val ≤ j.val
      · have hn : j.val - j'.val + j'.val = j.val := by omega
        have hn' : ((j.val - j'.val : ℕ) : ZMod p) + (j'.val : ZMod p) = (j.val : ZMod p) := by
          rw [← Nat.cast_add, hn]
        have he' : ((m.val+1 : ℕ) : ZMod p) * t = ((j.val-j'.val : ℕ) : ZMod p) := by
          rw [← hn'] at he
          linear_combination -he
        have hb := (bounds m true).1
        simp only [if_true] at hb
        rw [he', ZMod.val_cast_of_lt (by omega : j.val-j'.val < p)] at hb
        omega
      · have hn : j'.val - j.val + j.val = j'.val := by omega
        have hn' : ((j'.val - j.val : ℕ) : ZMod p) + (j.val : ZMod p) = (j'.val : ZMod p) := by
          rw [← Nat.cast_add, hn]
        have he' : -(((m.val+1 : ℕ) : ZMod p) * t) = ((j'.val-j.val : ℕ) : ZMod p) := by
          rw [← hn'] at he
          linear_combination he
        have hb := (bounds m false).1
        simp only [Bool.false_eq_true, if_false] at hb
        rw [he', ZMod.val_cast_of_lt (by omega : j'.val-j.val < p)] at hb
        omega
    have hin : Function.Injective F := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ h
      rcases lt_trichotomy i.val i'.val with hlt | he | hgt
      · exact (sep i i' j j' hlt h).elim
      · have hi : i = i' := Fin.ext he
        subst i'
        have hj : (j.val : ZMod p) = (j'.val : ZMod p) := add_left_cancel h
        have hh := congrArg ZMod.val hj
        rw [ZMod.val_cast_of_lt (by omega : j.val < p),
          ZMod.val_cast_of_lt (by omega : j'.val < p)] at hh
        rw [show j = j' from Fin.ext hh]
      · exact (sep i' i j' j hgt h.symm).elim
    have hf := Fintype.card_le_of_injective F hin
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card] at hf
    omega

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_234100_c2.main := by
  intro p hp
  letI := hp
  refine ⟨?_, fun ι _ _ D B E => torus_bound, ?_⟩
  · intro D hD
    refine ⟨?_, ?_⟩
    · intro ι _ E hE
      obtain ⟨x, hn, hx⟩ := hE.2.2
      exact small_of_val hn hx fun i => by
        split
        · exact le_rfl
        · exact (ZMod.val_lt _).le
    · intro B hB
      by_contra! hh
      let c : Unit → ZMod p := fun _ => 0
      have hpv := pointed c
      obtain ⟨a, ha, _, hz⟩ := hB _ (line c) ⟨fun f hf => by
        obtain ⟨d, hd, he⟩ := hpv.1 f hf
        exact ⟨d, hd.trans hD, he⟩, hpv.2⟩
      have h := line_coord hz ()
      simp [c] at h
      have hv := val_le hh (ha (some (some ())))
      rw [h] at hv
      have := (ha (some (some ()))).1
      simp at hv
      omega
  · intro k hk hkp
    let c : Fin k × Bool → ZMod p := fun i =>
      if i.2 then ((i.1.val + 1 : ℕ) : ZMod p) else -((i.1.val + 1 : ℕ) : ZMod p)
    change PointedVariety 1 (line c) ∧ MeetsTorus (line c) ∧ _
    refine ⟨pointed c, ⟨pt c 1 1, ?_, line_on c 1 1⟩, ?_⟩
    · intro i
      rcases i with _ | (_ | ⟨j,b⟩)
      · simp [pt]
      · simp [pt]
      · have hn : ((j.val + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h
          have hv := ZMod.val_cast_of_lt (a := j.val + 1) (n := p) (by omega : j.val + 1 < p)
          rw [h, ZMod.val_zero] at hv
          omega
        cases b
        · simpa only [pt, c, Bool.false_eq_true, if_false, mul_one] using neg_ne_zero.mpr hn
        · simpa only [pt, c, if_true, mul_one] using hn
    · exact signed_bound c rfl hk hkp

