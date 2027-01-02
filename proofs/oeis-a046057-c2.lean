import OMAStatements.S_oeis_a046057_c2

open OMA.S_oeis_a046057_c2
open Function

private noncomputable abbrev structureOn {m : ℕ} {A : Type} [Group A]
    (e : Fin m ≃ A) : Group (Fin m) := e.group

private noncomputable def chart {m : ℕ} {A : Type} [Group A]
    (e : Fin m ≃ A) : @MulEquiv (Fin m) A (structureOn e).toMul inferInstance :=
  e.mulEquiv

private theorem same {m : ℕ} {G H : Group (Fin m)}
    (h : Quot.mk (IsoRel m) G = Quot.mk (IsoRel m) H) : IsoRel m G H := by
  have hh := Quot.eq.mp h
  clear h
  induction hh with
  | rel _ _ he => exact he
  | refl G => exact ⟨@MulEquiv.refl _ G.toMul⟩
  | symm X Y _ ih => exact ⟨@MulEquiv.symm _ _ X.toMul Y.toMul ih.some⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    exact ⟨@MulEquiv.trans _ _ _ X.toMul Y.toMul Z.toMul ih₁.some ih₂.some⟩

private noncomputable def coordinates {m : ℕ} {A : Type} [Fintype A]
    (h : Fintype.card A = m) : Fin m ≃ A :=
  Fintype.equivOfCardEq (by simpa using h.symm)

private noncomputable def encode {m : ℕ} (A : Type) [Group A] [Fintype A]
    (h : Fintype.card A = m) : Quot (IsoRel m) :=
  Quot.mk _ (structureOn (coordinates h))

private theorem encode_iso {m : ℕ} {A B : Type} [Group A] [Group B]
    [Fintype A] [Fintype B] {ha : Fintype.card A = m} {hb : Fintype.card B = m}
    (h : encode A ha = encode B hb) : Nonempty (A ≃* B) := by
  let ma := (structureOn (coordinates ha)).toMul
  let mb := (structureOn (coordinates hb)).toMul
  have e : @MulEquiv (Fin m) (Fin m) ma mb := (same h).some
  exact ⟨@MulEquiv.trans A (Fin m) B inferInstance ma inferInstance
    (@MulEquiv.symm (Fin m) A ma inferInstance (chart (coordinates ha)))
    (@MulEquiv.trans (Fin m) (Fin m) B ma mb inferInstance e (chart (coordinates hb)))⟩

private theorem finiteQuot (m : ℕ) : Finite (Quot (IsoRel m)) := by
  let f : Group (Fin m) → Fin m → Fin m → Fin m := fun G => G.mul
  have hf : Injective f := by
    intro G H h
    exact Group.ext h
  letI : Finite (Group (Fin m)) := Finite.of_injective f hf
  infer_instance

private theorem lower (p k : ℕ) (hp : p.Prime) : k / 2 + 1 ≤ gnu (p ^ k) := by
  letI : Finite (Quot (IsoRel (p ^ k))) := finiteQuot _
  haveI (j : ℕ) : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A (i : Fin (k / 2 + 1)) := Multiplicative (ZMod (p ^ (i : ℕ))) ×
    Multiplicative (ZMod (p ^ (k - (i : ℕ))))
  have cardA (i : Fin (k / 2 + 1)) : Fintype.card (A i) = p ^ k := by
    change Fintype.card (_ × _) = _
    rw [Fintype.card_prod]
    simp only [Fintype.card_multiplicative, ZMod.card]
    rw [← pow_add, Nat.add_sub_of_le (by omega : (i : ℕ) ≤ k)]
  have hexp (i : Fin (k / 2 + 1)) : Monoid.exponent (A i) = p ^ (k - (i : ℕ)) := by
    change Monoid.exponent (_ × _) = _
    rw [Monoid.exponent_prod]
    simp only [Monoid.exponent_multiplicative, ZMod.exponent]
    exact Nat.lcm_eq_right (pow_dvd_pow p (by omega))
  have hinj : Injective (fun i => encode (A i) (cardA i)) := by
    intro i j h
    have he := Monoid.exponent_eq_of_mulEquiv (encode_iso h).some
    rw [hexp, hexp] at he
    have hk : k - (i : ℕ) = k - (j : ℕ) :=
      (pow_right_strictMono₀ hp.one_lt).injective he
    exact Fin.ext (by omega)
  simpa [gnu] using Nat.card_le_card_of_injective _ hinj

private theorem eqEncode {m : ℕ} (G : Group (Fin m)) {A : Type}
    [Group A] [Fintype A] (ha : Fintype.card A = m)
    (e : @MulEquiv A (Fin m) inferInstance G.toMul) :
    Quot.mk (IsoRel m) G = encode A ha := by
  apply Eq.symm
  let ma := (structureOn (coordinates ha)).toMul
  exact Quot.sound (show IsoRel m _ G from
    ⟨@MulEquiv.trans (Fin m) A (Fin m) ma inferInstance G.toMul (chart (coordinates ha)) e⟩)

private theorem singleton_count (m : ℕ) (hm : 0 < m) (hc : m = 1 ∨ m.Prime) :
    gnu m = 1 := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hcard : Fintype.card (Multiplicative (ZMod m)) = m := by simp
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨encode _ hcard, ?_⟩
  intro q
  induction q using Quot.inductionOn with
  | _ G =>
    letI := G
    have hfin : Nat.card (Fin m) = m := by simp
    have hcyc : IsCyclic (Fin m) := by
      rcases hc with rfl | hp
      · infer_instance
      · letI : Fact m.Prime := ⟨hp⟩
        exact isCyclic_of_prime_card hfin
    have e := zmodCyclicMulEquiv hcyc
    rw [hfin] at e
    exact eqEncode G hcard e

private theorem countFour : gnu 4 = 2 := by
  let C := Multiplicative (ZMod 4)
  let K := Multiplicative (ZMod 2 × ZMod 2)
  have hC : Fintype.card C = 4 := by simp [C]
  have hK : Fintype.card K = 4 := by simp [K]
  let f : Bool → Quot (IsoRel 4) := fun b => if b then encode C hC else encode K hK
  have hs : Surjective f := by
    intro q
    induction q using Quot.inductionOn with
    | _ G =>
      letI := G
      have hfin : Nat.card (Fin 4) = 4 := by simp
      by_cases hcyc : IsCyclic (Fin 4)
      · have e := zmodCyclicMulEquiv hcyc
        rw [hfin] at e
        exact ⟨true, (eqEncode G hC e).symm⟩
      · have hpow (x : Fin 4) : orderOf x ≠ 4 := fun hx =>
          hcyc (isCyclic_of_orderOf_eq_card x (hx.trans hfin.symm))
        haveI : IsKleinFour (Fin 4) := by
          refine ⟨hfin, (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr ?_⟩
          intro x hx
          have hd := orderOf_dvd_natCard x
          rw [hfin] at hd
          have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
          have hne := hpow x
          have hno : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
          interval_cases hh : orderOf x <;> simp_all
        have e : Nonempty (@MulEquiv K (Fin 4) inferInstance G.toMul) :=
          IsKleinFour.nonempty_mulEquiv
        exact ⟨false, (eqEncode G hK e.some).symm⟩
  apply le_antisymm
  · simpa [gnu] using Nat.card_le_card_of_surjective f hs
  · letI : Finite (Quot (IsoRel 4)) := finiteQuot _
    have hn : encode C hC ≠ encode K hK := by
      intro he
      have he' := Monoid.exponent_eq_of_mulEquiv (encode_iso he).some
      simp [C, K, Monoid.exponent_multiplicative, AddMonoid.exponent_prod] at he'
    have hi : Injective f := by
      intro a b h
      cases a <;> cases b <;> simp_all [f, Ne.symm hn]
    simpa [gnu] using Nat.card_le_card_of_injective f hi

theorem OMA.solution : type_of% @OMA.S_oeis_a046057_c2.main := by
  refine ⟨?_, ⟨?_, ?_⟩, lower⟩
  · by_contra! h
    obtain ⟨b, hb⟩ := h.bddAbove
    let m := 2 ^ (2 * b)
    have hl : (2 * b) / 2 + 1 ≤ gnu m := lower 2 (2 * b) Nat.prime_two
    have ha : a (gnu m) ≠ 0 := by
      have hs : {i : ℕ | 0 < i ∧ gnu i = gnu m}.Nonempty :=
        ⟨m, pow_pos (by decide) _, rfl⟩
      exact Nat.ne_of_gt (Nat.sInf_mem hs).1
    have hu := hb (show gnu m ∈ {n : ℕ | 1 ≤ n ∧ a n ≠ 0} from ⟨by omega, ha⟩)
    omega
  · apply le_antisymm
    · exact Nat.sInf_le ⟨by decide, singleton_count 1 (by decide) (Or.inl rfl)⟩
    · have hs : {m : ℕ | 0 < m ∧ gnu m = 1}.Nonempty :=
        ⟨1, by decide, singleton_count 1 (by decide) (Or.inl rfl)⟩
      exact (Nat.sInf_mem hs).1
  · have hs : {m : ℕ | 0 < m ∧ gnu m = 2}.Nonempty :=
      ⟨4, by decide, countFour⟩
    have hu : a 2 ≤ 4 := Nat.sInf_le ⟨by decide, countFour⟩
    have hm : 0 < a 2 ∧ gnu (a 2) = 2 := Nat.sInf_mem hs
    have h₁ := singleton_count 1 (by decide) (Or.inl rfl)
    have h₂ := singleton_count 2 (by decide) (Or.inr Nat.prime_two)
    have h₃ := singleton_count 3 (by decide) (Or.inr Nat.prime_three)
    interval_cases hh : a 2 <;> simp_all
