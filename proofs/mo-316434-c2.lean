import OMAStatements.S_mo_316434_c2

open OMA.S_mo_316434_c2
open Pointwise

namespace OMA.P_mo_316434_c2

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

def segment (a : G) (n : ℕ) : Set G := {x | ∃ k : ℕ, k < n ∧ x = a ^ k}

lemma image_segment (f : G →* H) (a : G) (n : ℕ) :
    f '' segment a n = segment (f a) n := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, map_pow f a k⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨a ^ k, ⟨k, hk, rfl⟩, map_pow f a k⟩

lemma segment_card_le (a : G) (n : ℕ) : (segment a n).ncard ≤ n := by
  have he : segment a n = (a ^ ·) '' Set.Iio n := by
    ext x
    exact exists_congr fun k => and_congr_right fun _ => eq_comm
  rw [he]
  calc
    _ ≤ (Set.Iio n).ncard := Set.ncard_image_le (Set.finite_Iio n)
    _ = n := Set.ncard_Iio_nat n

lemma cyclic_image (f : G →* H) (hf : Function.Injective f) {A : Set G}
    (h : IsCyclicSet A) : IsCyclicSet (f '' A) := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨f a, ⟨a, ha, rfl⟩, ?_⟩
  change f '' A = segment (f a) (f '' A).ncard
  change A = segment a A.ncard at he
  rw [Set.ncard_image_of_injective _ hf, ← image_segment, ← he]

def Factors (p : ℕ → Prop) (c : Prop) (G : Type) [Group G] : Prop :=
  ∃ L : List (Set G), IsFactorization L ∧
    ∀ A ∈ L, p A.ncard ∧ (c → IsCyclicSet A)

lemma lift_set (f : G →* H) (hf : Function.Surjective f) (c : Prop) (A : Set H)
    (h : c → IsCyclicSet A) :
    ∃ B : Set G, f '' B = A ∧ B.ncard = A.ncard ∧ (c → IsCyclicSet B) := by
  classical
  by_cases hc : c
  · obtain ⟨a, ha, he⟩ := h hc
    obtain ⟨b, rfl⟩ := hf a
    let B := segment b A.ncard
    have him : f '' B = A := (image_segment f b A.ncard).trans he.symm
    have hcard : B.ncard = A.ncard :=
      le_antisymm (segment_card_le b A.ncard) (him ▸ Set.ncard_image_le)
    have hn : 0 < A.ncard := (Set.ncard_pos).mpr ⟨_, ha⟩
    refine ⟨B, him, hcard, fun _ => ?_⟩
    by_cases h1 : 1 < A.ncard
    · exact ⟨b, ⟨1, h1, (pow_one b).symm⟩, by rw [hcard]; rfl⟩
    · have hA : A.ncard = 1 := by omega
      refine ⟨1, ⟨0, hn, (pow_zero b).symm⟩, ?_⟩
      change segment b A.ncard = segment 1 B.ncard
      ext x
      simp [segment, hcard, hA, Nat.lt_one_iff]
  · obtain ⟨s, hs⟩ := hf.hasRightInverse
    refine ⟨s '' A, ?_, Set.ncard_image_of_injective _ hs.injective, fun h => (hc h).elim⟩
    rw [Set.image_image]
    change (f ∘ s) '' A = A
    rw [hs.id, Set.image_id]

lemma extension (N : Subgroup G) [N.Normal] (p : ℕ → Prop) (c : Prop)
    (hN : Factors p c N) (hQ : Factors p c (G ⧸ N)) : Factors p c G := by
  classical
  obtain ⟨L, ⟨hL, hLc⟩, hLp⟩ := hN
  obtain ⟨K, ⟨hK, hKc⟩, hKp⟩ := hQ
  let f := QuotientGroup.mk' N
  let im (A : Set N) : Set G := N.subtype '' A
  have hlift (A : Set (G ⧸ N)) :
      ∃ B : Set G, f '' B = A ∧ B.ncard = A.ncard ∧
        (A ∈ K → c → IsCyclicSet B) := by
    by_cases h : A ∈ K
    · obtain ⟨B, hi, hn, hc⟩ := lift_set f (QuotientGroup.mk'_surjective N) c A (hKp A h).2
      exact ⟨B, hi, hn, fun _ => hc⟩
    · obtain ⟨B, hi, hn, _⟩ := lift_set f (QuotientGroup.mk'_surjective N) False A False.elim
      exact ⟨B, hi, hn, fun hm => (h hm).elim⟩
  choose lift hl using hlift
  refine ⟨L.map im ++ K.map lift, ⟨?_, ?_⟩, ?_⟩
  · have hleft : (L.map im).prod = (N : Set G) := by
      rw [← Set.image_list_prod N.subtype L, hL]
      ext x
      simp [Set.mem_image]
    have hright : f '' (K.map lift).prod = Set.univ := by
      rw [Set.image_list_prod, List.map_map, ← hK]
      congr 1
      simpa only [List.map_id_fun, id_eq, Function.comp_def] using
        (List.map_congr_left (l := K) (g := id) fun A _ => (hl A).1)
    rw [List.prod_append, hleft, ← QuotientGroup.preimage_image_coe]
    change (f : G → G ⧸ N) ⁻¹' (f '' (K.map lift).prod) = Set.univ
    rw [hright, Set.preimage_univ]
  · have hleft : (L.map im).map Set.ncard = L.map Set.ncard := by
      rw [List.map_map]
      exact List.map_congr_left fun A _ => Set.ncard_image_of_injective A N.subtype_injective
    have hright : (K.map lift).map Set.ncard = K.map Set.ncard := by
      rw [List.map_map]
      exact List.map_congr_left fun A _ => (hl A).2.1
    rw [List.map_append, List.prod_append, hleft, hright, hLc, hKc,
      Subgroup.card_eq_card_quotient_mul_card_subgroup N, mul_comm]
  · intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact ⟨by rw [Set.ncard_image_of_injective _ N.subtype_injective]; exact (hLp B hB).1,
        fun hc => cyclic_image N.subtype N.subtype_injective ((hLp B hB).2 hc)⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact ⟨(hl B).2.1 ▸ (hKp B hB).1, (hl B).2.2 hB⟩

lemma prime_group (hp : (Nat.card G).Prime) : Factors Nat.Prime True G := by
  classical
  letI : Fact (Nat.card G).Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card (rfl : Nat.card G = Nat.card G))
  have ho : orderOf a = Nat.card G := by rw [← Nat.card_zpowers, ha, Subgroup.card_top]
  refine ⟨[Set.univ], ⟨by simp, by simp⟩, ?_⟩
  intro A hA
  have h : A = Set.univ := by simpa using hA
  subst A
  refine ⟨by simpa using hp, fun _ => ⟨a, Set.mem_univ _, ?_⟩⟩
  ext x
  have hx : x ∈ Subgroup.zpowers a := by rw [ha]; trivial
  simpa [ho, eq_comm] using (mem_zpowers_iff_mem_range_orderOf.mp hx)

lemma solvable (n : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hn : Nat.card G = n) : Factors Nat.Prime True G := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases ht : Nat.card G = 1
    · haveI := (Nat.card_eq_one_iff_unique.mp ht).1
      exact ⟨[], ⟨by ext x; simp [Subsingleton.elim x 1], by simp [ht]⟩, by simp⟩
    by_cases hp : (Nat.card G).Prime
    · exact prime_group hp
    haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
      have : 0 < Nat.card G := Nat.card_pos
      omega)
    have split (N : Subgroup G) [N.Normal] (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
        Factors Nat.Prime True G := by
      have hs : 1 < Nat.card N := by
        have : 0 < Nat.card N := Nat.card_pos
        have := mt N.card_eq_one.mp hbot
        omega
      have hq : 1 < Nat.card (G ⧸ N) := N.one_lt_index_of_ne_top htop
      have he := N.card_eq_card_quotient_mul_card_subgroup
      exact extension N _ _
        (ih _ (by nlinarith) N rfl) (ih _ (by nlinarith) (G ⧸ N) rfl)
    by_cases hc : commutator G = ⊥
    · haveI : IsMulCommutative G := (commutator_eq_bot_iff G).mp hc
      let p := (Nat.card G).minFac
      have hprime : p.Prime := Nat.minFac_prime ht
      letI : Fact p.Prime := ⟨hprime⟩
      obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (Nat.minFac_dvd _)
      let N := Subgroup.zpowers a
      have hs : Nat.card N = p := (Nat.card_zpowers a).trans ha
      apply split N
      · intro h
        exact hprime.ne_one (hs.symm.trans (N.card_eq_one.mpr h))
      · intro h
        exact hp ((N.card_eq_iff_eq_top.mpr h).symm ▸ (hs.symm ▸ hprime))
    · exact split (commutator G) hc (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne

end OMA.P_mo_316434_c2

open OMA.P_mo_316434_c2

theorem OMA.solution : type_of% @OMA.S_mo_316434_c2.main := by
  intro G _ _
  refine ⟨?_, ?_⟩
  · intro N _
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨L, hL, hLp⟩ ⟨K, hK, hKp⟩
      obtain ⟨M, hM, hMp⟩ := extension N (fun n => n.Prime ∨ n = 4) False
        ⟨L, hL, fun A h => ⟨hLp A h, False.elim⟩⟩ ⟨K, hK, fun A h => ⟨hKp A h, False.elim⟩⟩
      exact ⟨M, hM, fun A h => (hMp A h).1⟩
    · rintro ⟨L, hL, hLp⟩ ⟨K, hK, hKp⟩
      obtain ⟨M, hM, hMp⟩ := extension N Nat.Prime False
        ⟨L, hL, fun A h => ⟨hLp A h, False.elim⟩⟩ ⟨K, hK, fun A h => ⟨hKp A h, False.elim⟩⟩
      exact ⟨M, hM, fun A h => (hMp A h).1⟩
    · rintro ⟨L, hL, hLp⟩ ⟨K, hK, hKp⟩
      obtain ⟨M, hM, hMp⟩ := extension N (fun _ => True) True
        ⟨L, hL, fun A h => ⟨trivial, fun _ => hLp A h⟩⟩
        ⟨K, hK, fun A h => ⟨trivial, fun _ => hKp A h⟩⟩
      exact ⟨M, hM, fun A h => (hMp A h).2 trivial⟩
  · intro h
    letI := h
    obtain ⟨L, hL, hLp⟩ := solvable (Nat.card G) G rfl
    exact ⟨L, hL, fun A h => ⟨(hLp A h).2 trivial, (hLp A h).1⟩⟩
