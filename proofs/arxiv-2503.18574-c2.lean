import OMAStatements.S_arxiv_2503_18574_c2

namespace OMA.P_arxiv_2503_18574_c2

open Finset PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology BigOperators
open OMA.S_arxiv_2503_18574_c2

abbrev S := PowerSeries ℤ

noncomputable section

abbrev V (d : ℕ) (f : S) (hd : d ≠ 0 := by decide) : S := expand d hd f
abbrev q : S := PowerSeries.X

lemma vpw (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    V d (f ^ n) hd = V d f hd ^ n := map_pow (expand d hd) f n

lemma va2 (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f + g) hd = V d f hd + V d g hd := map_add (expand d hd) f g

lemma vpr (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f * g) hd = V d f hd * V d g hd := map_mul (expand d hd) f g

lemma vs (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f - g) hd = V d f hd - V d g hd := map_sub (expand d hd) f g

lemma vn (d : ℕ) (hd : d ≠ 0) (f : S) :
    V d (-f) hd = -V d f hd := map_neg (expand d hd) f

lemma vo (d : ℕ) (hd : d ≠ 0) :
    V d (1 : S) hd = 1 := map_one (expand d hd)

lemma V_nat (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    V d (n : S) hd = (n : S) := map_natCast (expand d hd) n

lemma V_ofNat (d n : ℕ) (hd : d ≠ 0) [n.AtLeastTwo] :
    V d (OfNat.ofNat n : S) hd = OfNat.ofNat n := map_ofNat (expand d hd) n

lemma V_int (d : ℕ) (hd : d ≠ 0) (z : ℤ) :
    V d (z : S) hd = (z : S) := map_intCast (expand d hd) z

lemma C_intCast (z : ℤ) : (z : S) = C z := (map_intCast (C (R := ℤ)) z).symm
lemma C_natCast (n : ℕ) : (n : S) = C (n : ℤ) := (map_natCast (C (R := ℤ)) n).symm
lemma C_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : S) = C (OfNat.ofNat n : ℤ) :=
  (map_ofNat (C (R := ℤ)) n).symm

lemma vc2 (d : ℕ) (hd : d ≠ 0) (f : S) :
    (V d f hd).constantCoeff = f.constantCoeff := constantCoeff_expand d hd f

lemma cv (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    coeff n (V d f hd) = if d ∣ n then coeff (n / d) f else 0 :=
  PowerSeries.coeff_expand d hd f

lemma vm (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) (f : S) :
    V d (V e f he) hd = V (d * e) f (Nat.mul_ne_zero hd he) :=
  (PowerSeries.expand_mul d hd e he f).symm

def U (d : ℕ) (f : S) : S := PowerSeries.mk (fun n => coeff (d * n) f)

lemma cu (d : ℕ) (f : S) (n : ℕ) : coeff n (U d f) = coeff (d * n) f :=
  coeff_mk _ _

lemma U_zero (d : ℕ) : U d 0 = 0 := by ext n; simp [cu]

lemma U_one (d : ℕ) (hd : d ≠ 0 := by decide) : U d 1 = 1 := by
  ext n
  rw [cu, coeff_one, coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · have hdn : d * n ≠ 0 := Nat.mul_ne_zero hd hn
    simp [hn, hdn]

lemma U_add (d : ℕ) (f g : S) : U d (f + g) = U d f + U d g := by
  ext n; simp [cu]

lemma U_sub (d : ℕ) (f g : S) : U d (f - g) = U d f - U d g := by
  ext n; simp [cu]

lemma U_neg (d : ℕ) (f : S) : U d (-f) = -U d f := by
  ext n; simp [cu]

lemma U_C_mul (d : ℕ) (c : ℤ) (f : S) : U d (C c * f) = C c * U d f := by
  ext n; rw [cu, coeff_C_mul, coeff_C_mul, cu]

lemma U_int_mul (d : ℕ) (c : ℤ) (f : S) : U d ((c : S) * f) = (c : S) * U d f := by
  rw [C_intCast]; exact U_C_mul d c f

lemma U_nat_mul (d : ℕ) (c : ℕ) (f : S) : U d ((c : S) * f) = (c : S) * U d f := by
  rw [C_natCast]; exact U_C_mul d (c : ℤ) f

lemma U_ofNat_mul (d c : ℕ) [c.AtLeastTwo] (f : S) :
    U d (OfNat.ofNat c * f) = OfNat.ofNat c * U d f := by
  rw [C_ofNat]; exact U_C_mul d (OfNat.ofNat c : ℤ) f

lemma U_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → S) :
    U d (∑ i ∈ s, f i) = ∑ i ∈ s, U d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [U_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, U_add, ih]

lemma U_V (d : ℕ) (hd : d ≠ 0) (f : S) : U d (V d f hd) = f := by
  ext n
  rw [cu, cv, if_pos (dvd_mul_right d n), Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hd)]

lemma U_U (d e : ℕ) (f : S) : U d (U e f) = U (e * d) f := by
  ext n; simp [cu, Nat.mul_assoc]

lemma umv (d : ℕ) (hd : d ≠ 0 := by decide) (f g : S) :
    U d (f * V d g hd) = U d f * g := by
  ext n
  simp only [cu, coeff_mul]
  classical
  let t := (HasAntidiagonal.antidiagonal n).image (fun p : ℕ × ℕ => (d * p.1, d * p.2))
  have ht : t ⊆ HasAntidiagonal.antidiagonal (d * n) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    simp only [HasAntidiagonal.mem_antidiagonal] at ha ⊢
    rw [← Nat.mul_add, ha]
  have hzero (p : ℕ × ℕ) (hp : p ∈ HasAntidiagonal.antidiagonal (d * n)) (hnp : p ∉ t) :
      coeff p.1 f * coeff p.2 (V d g hd) = 0 := by
    suffices ¬ d ∣ p.2 by simp [cv, this]
    intro h
    obtain ⟨j, hj⟩ := h
    have hi : d ∣ p.1 := by
      apply (Nat.dvd_add_iff_left ⟨j, hj⟩).mpr
      rw [HasAntidiagonal.mem_antidiagonal.mp hp]
      exact dvd_mul_right d n
    obtain ⟨i, hi⟩ := hi
    apply hnp
    refine Finset.mem_image.mpr ⟨(i, j), HasAntidiagonal.mem_antidiagonal.mpr ?_,
      Prod.ext hi.symm hj.symm⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
    rw [Nat.mul_add, ← hi, ← hj, HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [← Finset.sum_subset ht hzero]
  unfold t
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst, Prod.snd, cu, cv, if_pos (dvd_mul_right d p.2),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
  · intro a _ b _ hh
    exact Prod.ext
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (congrArg Prod.fst hh))
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (congrArg Prod.snd hh))

def fl : S →+* S where
  toFun f := PowerSeries.mk (fun n => (-1 : ℤ) ^ n * coeff n f)
  map_zero' := by ext n; simp
  map_one' := by ext n; by_cases hn : n = 0 <;> simp [coeff_one, hn]
  map_add' f g := by ext n; simp [mul_add]
  map_mul' f g := by
    ext n
    change coeff n (PowerSeries.mk (fun k => (-1 : ℤ) ^ k * coeff k (f * g))) = _
    simp only [coeff_mk, coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring

lemma cf (n : ℕ) (f : S) : coeff n (fl f) = (-1 : ℤ) ^ n * coeff n f := by
  change coeff n (PowerSeries.mk (fun i => (-1 : ℤ) ^ i * coeff i f)) = _
  rw [coeff_mk]

lemma flip_flip (f : S) : fl (fl f) = f := by
  ext n
  simp only [cf, ← mul_assoc, ← mul_pow]
  simp

lemma flip_V2 (f : S) : fl (V 2 f) = V 2 f := by
  ext n
  simp only [cf, cv]
  by_cases h : 2 ∣ n
  · obtain ⟨j, rfl⟩ := h
    simp [pow_mul]
  · simp [h]

lemma te (f : S) : 2 * V 2 (U 2 f) = f + fl f := by
  ext n
  simp only [map_add, cf]
  rw [show (2 : S) = C (2 : ℤ) from (map_ofNat C 2).symm, coeff_C_mul, cv]
  by_cases hn : 2 ∣ n
  · obtain ⟨j, rfl⟩ := hn
    rw [if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left _ (by decide), cu, pow_mul]
    norm_num [two_mul]
  · have hodd : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg hn, hodd, pow_add, pow_mul]
    simp

lemma int_cancel {c : ℤ} (hc : c ≠ 0) {a b : S} (h : (c : S) * a = (c : S) * b) : a = b := by
  ext n
  have hn := congrArg (coeff n) h
  rw [C_intCast, coeff_C_mul, coeff_C_mul] at hn
  exact mul_left_cancel₀ hc hn

lemma nat_cancel {c : ℕ} (hc : c ≠ 0) {a b : S} (h : (c : S) * a = (c : S) * b) : a = b := by
  have hc' : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  exact int_cancel hc' (by simpa using h)

lemma two_cancel {a b : S} (h : 2 * a = 2 * b) : a = b :=
  nat_cancel (by decide : (2 : ℕ) ≠ 0) (by simpa using h)

lemma fix_expand2 (f : S) (h : f = V 2 f) : f = C f.constantCoeff := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coeff_zero_eq_constantCoeff]
    · have hc := congrArg (coeff n) h
      rw [cv] at hc
      rw [coeff_C, if_neg hn.ne']
      by_cases hd : 2 ∣ n
      · rw [hc, if_pos hd, ih (n / 2) (by omega), coeff_C]
        have hh : n / 2 ≠ 0 := by
          obtain ⟨i, hi⟩ := hd
          omega
        simp [hh]
      · simpa [hd] using hc

open PowerSeries.WithPiTopology

lemma cont_U (d : ℕ) : Continuous (U d) := by
  exact continuous_pi fun i => by
    change Continuous (fun f : S => coeff (d * i ()) f)
    exact continuous_coeff ℤ _

lemma cont_V (d : ℕ) (hd : d ≠ 0 := by decide) : Continuous (V d · hd) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (V d f hd))
  by_cases h : d ∣ n
  · simp only [cv, if_pos h]
    exact continuous_coeff ℤ _
  · simp only [cv, if_neg h]
    exact continuous_const

lemma cfl : Continuous (fl : S → S) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (fl f))
  simp only [cf]
  exact (continuous_of_discreteTopology (f := fun a : ℤ => (-1 : ℤ) ^ n * a)).comp
    (continuous_coeff ℤ n)

def UAdd (d : ℕ) : S →+ S where
  toFun := U d
  map_zero' := U_zero d
  map_add' := U_add d

lemma U_tsum {ι : Type*} {f : ι → S} (hf : Summable f) (d : ℕ) :
    U d (∑' a, f a) = ∑' a, U d (f a) :=
  hf.map_tsum (UAdd d) (cont_U d)

def mo (n : ℕ) (w : ℤ := 1) : S := PowerSeries.monomial n w

lemma cmo (n m : ℕ) (w : ℤ) :
    coeff n (mo m w) = if n = m then w else 0 := by
  simp [mo, coeff_monomial, eq_comm]

lemma mono_one (n : ℕ) : mo n = q ^ n := by
  simp [mo, monomial_eq_C_mul_X_pow]

lemma mmo (n m : ℕ) (w z : ℤ) : mo n w * mo m z = mo (n + m) (w * z) := by
  simp only [mo, monomial_eq_C_mul_X_pow, map_mul, pow_add]
  ring

lemma umo (d n : ℕ) (hd : d ≠ 0) (w : ℤ) :
    U d (mo n w) = if d ∣ n then mo (n / d) w else 0 := by
  ext j
  simp only [cu, cmo]
  by_cases h : d ∣ n
  · obtain ⟨a, rfl⟩ := h
    rw [if_pos (dvd_mul_right d a), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), cmo]
    simp [Nat.mul_left_cancel_iff, hd]
  · rw [if_neg h, map_zero, if_neg]
    exact fun he => h ⟨j, he.symm⟩

lemma vmo (d n : ℕ) (hd : d ≠ 0) (w : ℤ) :
    V d (mo n w) hd = mo (d * n) w := by
  ext j
  rw [cv, cmo, cmo]
  by_cases h : d ∣ j
  · obtain ⟨a, rfl⟩ := h
    rw [if_pos (dvd_mul_right d a), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    simp [Nat.mul_left_cancel_iff, hd]
  · rw [if_neg h, if_neg]
    rintro rfl
    exact h (dvd_mul_right d n)

lemma fmo (n : ℕ) (w : ℤ) : fl (mo n w) = mo n ((-1) ^ n * w) := by
  ext j
  by_cases h : j = n <;> simp [cf, cmo, h]

lemma summable_mono {ι : Type*} (n : ι → ℕ) (w : ι → ℤ)
    (hf : ∀ a, Set.Finite {i | n i ≤ a}) : Summable (fun i => mo (n i) (w i)) := by
  rw [summable_iff_summable_coeff]
  intro a
  apply summable_of_hasFiniteSupport
  refine (hf a).subset ?_
  intro i hi
  have h : a = n i := by
    by_contra hn
    exact hi (by simp [cmo, hn])
  simp [← h]

/-! Section 2: Theta functions A = phi(q) and B = phi(-q) -/

def sq (j : ℤ) : ℕ := j.natAbs ^ 2

lemma csq (j : ℤ) : (sq j : ℤ) = j ^ 2 := by simp [sq, Int.natAbs_sq]

lemma sm2 (j : ℤ) : (sq j : ℤ) % 2 = j % 2 := by
  rw [csq, pow_two, Int.mul_emod]
  have : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

lemma als (j : ℤ) : j.natAbs ≤ sq j := by
  unfold sq
  cases Nat.eq_zero_or_pos j.natAbs with
  | inl h => simp [h]
  | inr h => nlinarith

lemma fsl (n : ℕ) : Set.Finite {j : ℤ | sq j ≤ n} := by
  refine (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset ?_
  intro j hj
  have h := (als j).trans hj
  change -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ)
  omega

def A : S := ∑' j : ℤ, mo (sq j)
def B : S := fl A

lemma sa : Summable (fun j : ℤ => mo (sq j)) :=
  summable_mono sq (fun _ => 1) fsl

lemma B_sum : B = ∑' j : ℤ, mo (sq j) ((-1) ^ sq j) := by
  rw [B, A, sa.map_tsum fl cfl]
  simp_rw [fmo, mul_one]

lemma sb : Summable (fun j : ℤ => mo (sq j) ((-1) ^ sq j)) :=
  summable_mono sq (fun _ => _) fsl

lemma cth (n : ℕ) (w : ℤ → ℤ) :
    coeff n (∑' j : ℤ, mo (sq j) (w j)) = ∑' j : ℤ, if n = sq j then w j else 0 := by
  rw [(summable_mono sq w fsl).map_tsum _ (continuous_coeff ℤ n)]
  simp_rw [cmo]

lemma ca0 : coeff 0 A = 1 := by
  rw [A, cth, tsum_eq_single 0]
  · simp [sq]
  · intro j hj
    have hh : sq j ≠ 0 := by simpa [sq] using hj
    simp [hh.symm]

lemma cA : A.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ca0]

lemma cB : B.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B, cf, ca0]
  simp

lemma uA : IsUnit A := isUnit_iff_constantCoeff.mpr (by simp [cA])
lemma uB : IsUnit B := isUnit_iff_constantCoeff.mpr (by simp [cB])

lemma coeff_A_even_pos {n : ℕ} (hn : n ≠ 0) : 2 ∣ coeff n A := by
  rw [A, cth]
  have hfin : Set.Finite {j : ℤ | n = sq j} :=
    (fsl n).subset (fun j hj => by change sq j ≤ n; change n = sq j at hj; omega)
  have hsupp : (Function.support fun j : ℤ => if n = sq j then (1 : ℤ) else 0) ⊆ hfin.toFinset := by
    intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hj
    exact hfin.mem_toFinset.mpr hj
  rw [tsum_eq_sum (s := hfin.toFinset) (fun j hj => by
    by_contra h
    exact hj (hsupp (by simpa using h)))]
  have hcard : (∑ j ∈ hfin.toFinset, if n = sq j then (1 : ℤ) else 0) =
      ((hfin.toFinset.filter (fun j => 0 < j)).card : ℤ) * 2 := by
    have hsplit : hfin.toFinset =
        hfin.toFinset.filter (fun j => 0 < j) ∪
        (hfin.toFinset.filter (fun j => 0 < j)).image (fun j => -j) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, hfin.mem_toFinset,
        Set.mem_setOf_eq]
      constructor
      · intro hj
        have hj0 : j ≠ 0 := by
          rintro rfl
          simp [sq] at hj
          exact hn hj
        by_cases hp : 0 < j
        · exact Or.inl ⟨hj, hp⟩
        · refine Or.inr ⟨-j, ⟨?_, by omega⟩, neg_neg j⟩
          simpa [sq, Int.natAbs_neg] using hj
      · rintro (⟨hj, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩)
        · exact hj
        · simpa [sq, Int.natAbs_neg] using hk
    have hdisj : Disjoint (hfin.toFinset.filter (fun j => 0 < j))
        ((hfin.toFinset.filter (fun j => 0 < j)).image (fun j => -j)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_image] at hj1 hj2
      rcases hj2 with ⟨k, ⟨_, hk⟩, rfl⟩
      omega
    have heq1 : ∑ j ∈ hfin.toFinset, (if n = sq j then (1 : ℤ) else 0) = (hfin.toFinset.card : ℤ) := by
      have hcongr : ∑ j ∈ hfin.toFinset, (if n = sq j then (1 : ℤ) else 0) =
          ∑ _j ∈ hfin.toFinset, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hmem : n = sq j := hfin.mem_toFinset.mp hj
        rw [if_pos hmem]
      rw [hcongr]
      simp
    rw [heq1]
    conv_lhs => rw [hsplit]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective]
    push_cast
    ring
  rw [hcard]
  exact dvd_mul_left 2 _

lemma np2 (n : ℕ) : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega, pow_add, pow_mul]
  simp

lemma scg {n m : ℕ} (h : n % 2 = m % 2) : (-1 : ℤ) ^ n = (-1 : ℤ) ^ m := by
  rw [np2 n, np2 m, h]

lemma scg_int (j : ℤ) : (-1 : ℤ) ^ sq j = (-1 : ℤ) ^ j.natAbs := by
  apply scg
  have h1 := sm2 j
  have h2 : (j.natAbs : ℤ) % 2 = j % 2 := by omega
  omega

def epw (p : ℤ × ℤ) : ℕ := sq p.1 + sq p.2

lemma fpl (n : ℕ) : Set.Finite {p : ℤ × ℤ | epw p ≤ n} := by
  refine ((fsl n).prod (fsl n)).subset ?_
  intro p hp
  change sq p.1 ≤ n ∧ sq p.2 ≤ n
  change sq p.1 + sq p.2 ≤ n at hp
  omega

lemma psu (w : ℤ × ℤ → ℤ) : Summable (fun p => mo (epw p) (w p)) :=
  summable_mono epw w fpl

lemma ume {α : Type*} (w : α → ℕ) (s : α → ℤ)
    (hs : Summable (fun j => mo (w j) (s j))) :
    U 2 (∑' j, mo (w j) (s j)) =
      ∑' j : {j // 2 ∣ w j}, mo (w j.val / 2) (s j.val) := by
  rw [U_tsum hs]
  simp_rw [umo 2 _ (by decide)]
  trans (∑' j, Set.indicator {j | 2 ∣ w j} (fun j => mo (w j / 2) (s j)) j)
  · refine tsum_congr fun j => ?_
    by_cases h : 2 ∣ w j <;> simp [Set.indicator, h]
  · exact (_root_.tsum_subtype {j | 2 ∣ w j} (fun j => mo (w j / 2) (s j))).symm

def rot : (ℤ × ℤ) ≃ {p : ℤ × ℤ // 2 ∣ epw p} where
  toFun p := ⟨(p.1 + p.2, p.1 - p.2), by
    have hn : (epw (p.1 + p.2, p.1 - p.2) : ℤ) = 2 * (epw p : ℤ) := by
      simp only [epw, Prod.fst, Prod.snd, Nat.cast_add, csq]
      ring
    exact ⟨epw p, by exact_mod_cast hn⟩⟩
  invFun p := ((p.val.1 + p.val.2) / 2, (p.val.1 - p.val.2) / 2)
  left_inv p := by apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    have hh := p.prop
    have h1 := sm2 p.val.1
    have h2 := sm2 p.val.2
    rw [epw, Nat.dvd_iff_mod_eq_zero] at hh
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

lemma rot_weight (p : ℤ × ℤ) : epw (rot p).val / 2 = epw p := by
  have hn : (epw (rot p).val : ℤ) = 2 * (epw p : ℤ) := by
    change ((sq (p.1 + p.2) + sq (p.1 - p.2) : ℕ) : ℤ) = _
    simp only [epw, Nat.cast_add, csq]
    ring
  omega

lemma A_mul_A : A * A = ∑' p : ℤ × ℤ, mo (epw p) := by
  unfold A
  rw [Summable.tsum_mul_tsum sa sa]
  · simp [mmo, epw]
  · simpa [mmo, epw] using psu (fun _ => 1)

lemma A_mul_B : A * B = ∑' p : ℤ × ℤ, mo (epw p) ((-1) ^ sq p.2) := by
  rw [B_sum]
  unfold A
  rw [Summable.tsum_mul_tsum sa sb]
  · simp [mmo, epw]
  · simpa [mmo, epw] using psu (fun p => (-1) ^ sq p.2)

lemma B_mul_B : B * B = ∑' p : ℤ × ℤ, mo (epw p) ((-1) ^ epw p) := by
  rw [B_sum, Summable.tsum_mul_tsum sb sb]
  · simp [mmo, epw, pow_add]
  · simpa [mmo, epw, pow_add] using psu (fun p => (-1) ^ epw p)

lemma U_AA : U 2 (A * A) = A * A := by
  rw [A_mul_A, ume _ _ (psu (fun _ => 1)), ← rot.tsum_eq]
  simp only [rot_weight]

lemma U_AB : U 2 (A * B) = B * B := by
  rw [A_mul_B, ume _ _ (psu (fun p => (-1) ^ sq p.2)), ← rot.tsum_eq, B_mul_B]
  refine tsum_congr fun p => ?_
  rw [rot_weight]
  apply congrArg (fun a => mo (epw p) a)
  apply scg
  change sq (p.1 - p.2) % 2 = epw p % 2
  have h1 := sm2 p.1
  have h2 := sm2 p.2
  have h3 := sm2 (p.1 - p.2)
  unfold epw
  omega

lemma dup_add : A ^ 2 + B ^ 2 = 2 * V 2 (A ^ 2) := by
  have h := te (A * A)
  rw [U_AA, map_mul, ← pow_two, ← pow_two] at h
  exact h.symm

lemma dup_mul : A * B = V 2 (B ^ 2) := by
  have h := te (A * B)
  rw [U_AB, map_mul, show fl A = B from rfl, show fl B = A from flip_flip A, mul_comm B A,
    ← two_mul, ← pow_two] at h
  exact two_cancel h.symm

/-! Section 2b: The 3-theta identity U 2 (A * V 3 B) = V 2 (B * V 3 B) -/

def w3 (p : ℤ × ℤ) : ℕ := sq p.1 + 3 * sq p.2

lemma fw3 (n : ℕ) : Set.Finite {p : ℤ × ℤ | w3 p ≤ n} := by
  refine ((fsl n).prod (fsl n)).subset ?_
  intro p hp
  change sq p.1 ≤ n ∧ sq p.2 ≤ n
  change sq p.1 + 3 * sq p.2 ≤ n at hp
  omega

lemma sw3 (f : ℤ × ℤ → ℤ) : Summable (fun p => mo (w3 p) (f p)) :=
  summable_mono w3 f fw3

lemma V3_B_sum : V 3 B = ∑' j : ℤ, mo (3 * sq j) ((-1) ^ sq j) := by
  unfold V
  rw [B_sum, sb.map_tsum (expand 3 (by decide)) (cont_V 3)]
  refine tsum_congr fun j => ?_
  exact vmo 3 (sq j) (by decide) ((-1) ^ sq j)

lemma s3b : Summable (fun j : ℤ => mo (3 * sq j) ((-1) ^ sq j)) := by
  refine summable_mono (fun j => 3 * sq j) _ fun n => ?_
  refine (fsl n).subset fun j hj => ?_
  change sq j ≤ n
  change 3 * sq j ≤ n at hj
  omega

lemma A_mul_V3B : A * V 3 B = ∑' p : ℤ × ℤ, mo (w3 p) ((-1) ^ sq p.2) := by
  rw [V3_B_sum]
  unfold A
  rw [Summable.tsum_mul_tsum sa s3b]
  · simp [mmo, w3]
  · simpa [mmo, w3] using sw3 (fun p => (-1) ^ sq p.2)

lemma B_mul_V3B : B * V 3 B = ∑' p : ℤ × ℤ, mo (w3 p) ((-1) ^ (sq p.1 + sq p.2)) := by
  rw [V3_B_sum, B_sum, Summable.tsum_mul_tsum sb s3b]
  · simp [mmo, w3, pow_add]
  · simpa [mmo, w3, pow_add] using sw3 (fun p => (-1) ^ (sq p.1 + sq p.2))

lemma U2_A_V3B : U 2 (A * V 3 B) = V 2 (B * V 3 B) := by
  rw [A_mul_V3B, ume _ _ (sw3 (fun p => (-1) ^ sq p.2))]
  rw [B_mul_V3B]
  unfold V
  rw [(sw3 _).map_tsum (expand 2 (by decide)) (cont_V 2)]
  simp_rw [show ∀ a b, expand 2 (by decide) (mo a b) = mo (2 * a) b from fun a b => vmo 2 a (by decide) b]
  -- Split {p : ℤ × ℤ // 2 ∣ w3 p} into even (2 ∣ p.2) and odd (¬ 2 ∣ p.2)
  have hsub_summable : Summable (fun p : {p : ℤ × ℤ // 2 ∣ w3 p} =>
      mo (w3 p.val / 2) ((-1) ^ sq p.val.2)) := by
    refine summable_mono (fun p : {p : ℤ × ℤ // 2 ∣ w3 p} => w3 p.val / 2) _ fun n => ?_
    refine ((fw3 (2 * n + 1)).preimage Subtype.val_injective.injOn).subset fun p hp => ?_
    change w3 p.val ≤ 2 * n + 1
    change w3 p.val / 2 ≤ n at hp
    omega
  -- Equivalence for even pairs: ℤ × ℤ ≃ {p : {p // 2 ∣ w3 p} // 2 ∣ p.val.2}
  let eEven : (ℤ × ℤ) ≃ {p : {p : ℤ × ℤ // 2 ∣ w3 p} // (2 : ℤ) ∣ p.val.2} :=
    { toFun := fun xy => ⟨⟨(2 * xy.1, 2 * xy.2), by
        have h : (w3 (2 * xy.1, 2 * xy.2) : ℤ) = 4 * (w3 xy : ℤ) := by
          simp only [w3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, csq]; ring
        exact ⟨2 * w3 xy, by omega⟩⟩, dvd_mul_right 2 xy.2⟩
      invFun := fun p => (p.val.val.1 / 2, p.val.val.2 / 2)
      left_inv := fun xy => by apply Prod.ext <;> dsimp <;> omega
      right_inv := fun p => by
        have h2 := p.val.prop
        have hb := p.prop
        have h1 := sm2 p.val.val.1
        have h3 := sm2 p.val.val.2
        rw [w3, Nat.dvd_iff_mod_eq_zero] at h2
        rw [Int.dvd_iff_emod_eq_zero] at hb
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega }
  -- Equivalence for odd pairs: Bool × {xy : ℤ × ℤ // ¬ (2 : ℤ) ∣ (xy.1 + xy.2)} ≃ {p : {p // 2 ∣ w3 p} // ¬ 2 ∣ p.val.2}
  let eOdd : (Bool × {xy : ℤ × ℤ // ¬ (2 : ℤ) ∣ (xy.1 + xy.2)}) ≃
      {p : {p : ℤ × ℤ // 2 ∣ w3 p} // ¬ (2 : ℤ) ∣ p.val.2} :=
    { toFun := fun ⟨b, ⟨xy, hodd⟩⟩ =>
        let a : ℤ := xy.1 + 3 * xy.2
        let c : ℤ := if b then xy.2 - xy.1 else xy.1 - xy.2
        ⟨⟨(a, c), by
          have hw : (w3 (a, c) : ℤ) = 4 * (w3 xy : ℤ) := by
            cases b <;> dsimp [a, c] <;> simp only [w3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, csq] <;> ring
          exact ⟨2 * w3 xy, by omega⟩⟩, by
            rw [Int.dvd_iff_emod_eq_zero] at hodd ⊢
            cases b <;> dsimp [c] <;> omega⟩
      invFun := fun ⟨⟨⟨a, c⟩, h2⟩, hno⟩ =>
        let flag : Bool := decide ((4 : ℤ) ∣ (a + c))
        let x : ℤ := if flag then (a - 3 * c) / 4 else (a + 3 * c) / 4
        let y : ℤ := if flag then (a + c) / 4 else (a - c) / 4
        ⟨flag, ⟨(x, y), by
          have h1 := sm2 a
          have h3 := sm2 c
          rw [w3, Nat.dvd_iff_mod_eq_zero] at h2
          dsimp only at h2 hno
          have h2z : ((sq a : ℤ) + 3 * (sq c : ℤ)) % 2 = 0 := by exact_mod_cast h2
          rw [Int.add_emod, Int.mul_emod, h1, h3] at h2z
          rw [Int.dvd_iff_emod_eq_zero] at hno ⊢
          have hc_odd : c % 2 = 1 := by omega
          have ha_odd : a % 2 = 1 := by omega
          by_cases hf : (4 : ℤ) ∣ (a + c)
          · have hf' : (a + c) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hf
            simp only [flag, decide_eq_true_iff, x, y, if_pos hf]
            omega
          · have hf' : (a + c) % 4 ≠ 0 := fun h => hf (Int.dvd_iff_emod_eq_zero.mpr h)
            simp only [flag, decide_eq_true_iff, x, y, if_neg hf]
            omega⟩⟩
      left_inv := fun ⟨b, ⟨⟨x, y⟩, hodd⟩⟩ => by
        rw [Int.dvd_iff_emod_eq_zero] at hodd
        cases b
        · have hf : ¬ (4 : ℤ) ∣ ((x + 3 * y) + (x - y)) := by
            rw [Int.dvd_iff_emod_eq_zero]; omega
          apply Prod.ext
          · simp [hf]
          · apply Subtype.ext; apply Prod.ext <;> simp [hf] <;> omega
        · have hf : (4 : ℤ) ∣ ((x + 3 * y) + (y - x)) := by
            rw [Int.dvd_iff_emod_eq_zero]; omega
          apply Prod.ext
          · simp [hf]
          · apply Subtype.ext; apply Prod.ext <;> simp [hf] <;> omega
      right_inv := fun ⟨⟨⟨a, c⟩, h2⟩, hno⟩ => by
        have h1 := sm2 a
        have h3 := sm2 c
        rw [w3, Nat.dvd_iff_mod_eq_zero] at h2
        dsimp only at h2 hno
        have h2z : ((sq a : ℤ) + 3 * (sq c : ℤ)) % 2 = 0 := by exact_mod_cast h2
        rw [Int.add_emod, Int.mul_emod, h1, h3] at h2z
        rw [Int.dvd_iff_emod_eq_zero] at hno
        have hc_odd : c % 2 = 1 := by omega
        have ha_odd : a % 2 = 1 := by omega
        apply Subtype.ext; apply Subtype.ext
        by_cases hf : (4 : ℤ) ∣ (a + c)
        · have hf' : (a + c) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hf
          simp only [decide_eq_true_iff, if_pos hf]
          apply Prod.ext <;> dsimp <;> omega
        · have hf' : (a + c) % 4 ≠ 0 := fun h => hf (Int.dvd_iff_emod_eq_zero.mpr h)
          simp only [decide_eq_true_iff, if_neg hf]
          apply Prod.ext <;> dsimp <;> omega }
  -- Split the LHS tsum into even and odd p.val.2
  have hsplit_lhs :
      (∑' p : {p : ℤ × ℤ // 2 ∣ w3 p}, mo (w3 p.val / 2) ((-1) ^ sq p.val.2)) =
      (∑' p : {p : {p : ℤ × ℤ // 2 ∣ w3 p} // (2 : ℤ) ∣ p.val.2},
          mo (w3 p.val.val / 2) ((-1) ^ sq p.val.val.2)) +
      (∑' p : {p : {p : ℤ × ℤ // 2 ∣ w3 p} // ¬ (2 : ℤ) ∣ p.val.2},
          mo (w3 p.val.val / 2) ((-1) ^ sq p.val.val.2)) := by
    exact (Summable.tsum_subtype_add_tsum_subtype_compl hsub_summable
      {p : {p : ℤ × ℤ // 2 ∣ w3 p} | (2 : ℤ) ∣ p.val.2}).symm
  rw [hsplit_lhs, ← eEven.tsum_eq, ← eOdd.tsum_eq]
  -- Simplify even sum: equals ∑' xy, mo (2 * w3 xy) 1
  have hEven : (∑' xy : ℤ × ℤ, mo (w3 (eEven xy).val.val / 2) ((-1) ^ sq (eEven xy).val.val.2)) =
      ∑' xy : ℤ × ℤ, mo (2 * w3 xy) 1 := by
    refine tsum_congr fun xy => ?_
    have hw : (w3 (2 * xy.1, 2 * xy.2) : ℤ) = 4 * (w3 xy : ℤ) := by
      simp only [w3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, csq]; ring
    have hw' : w3 (2 * xy.1, 2 * xy.2) / 2 = 2 * w3 xy := by omega
    have hsq : sq (2 * xy.2) % 2 = 0 := by
      have := sm2 (2 * xy.2); omega
    change mo (w3 (2 * xy.1, 2 * xy.2) / 2) ((-1) ^ sq (2 * xy.2)) = _
    rw [hw', np2 (sq (2 * xy.2)), hsq, pow_zero]
  -- Simplify odd sum: equals ∑' xy : {xy // ¬ 2 ∣ (xy.1 + xy.2)}, mo (2 * w3 xy) (-2)
  have hOdd : (∑' u : Bool × {xy : ℤ × ℤ // ¬ (2 : ℤ) ∣ (xy.1 + xy.2)},
      mo (w3 (eOdd u).val.val / 2) ((-1) ^ sq (eOdd u).val.val.2)) =
      ∑' xy : {xy : ℤ × ℤ // ¬ (2 : ℤ) ∣ (xy.1 + xy.2)}, mo (2 * w3 xy.val) (-2) := by
    have hsOdd : Summable (fun u : Bool × {xy : ℤ × ℤ // ¬ (2 : ℤ) ∣ (xy.1 + xy.2)} =>
        mo (w3 (eOdd u).val.val / 2) ((-1) ^ sq (eOdd u).val.val.2)) :=
      (hsub_summable.subtype _).comp_injective eOdd.injective
    have hsTerm : ∀ b : Bool, Summable (fun xy : {xy : ℤ × ℤ // ¬ (2 : ℤ) ∣ (xy.1 + xy.2)} =>
        mo (w3 (eOdd (b, xy)).val.val / 2) ((-1) ^ sq (eOdd (b, xy)).val.val.2)) := fun b =>
      hsOdd.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
    rw [hsOdd.tsum_prod' hsTerm, tsum_bool]
    rw [← (hsTerm false).tsum_add (hsTerm true)]
    refine tsum_congr fun ⟨xy, hodd⟩ => ?_
    have hval : ∀ b : Bool,
        mo (w3 (eOdd (b, ⟨xy, hodd⟩)).val.val / 2) ((-1) ^ sq (eOdd (b, ⟨xy, hodd⟩)).val.val.2) =
        mo (2 * w3 xy) (-1) := by
      intro b
      have hw : (w3 (eOdd (b, ⟨xy, hodd⟩)).val.val : ℤ) = 4 * (w3 xy : ℤ) := by
        cases b <;> dsimp [eOdd] <;> simp only [w3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, csq] <;> ring
      have hw' : w3 (eOdd (b, ⟨xy, hodd⟩)).val.val / 2 = 2 * w3 xy := by omega
      have hno := (eOdd (b, ⟨xy, hodd⟩)).prop
      rw [Int.dvd_iff_emod_eq_zero] at hno
      have hs2 := sm2 (eOdd (b, ⟨xy, hodd⟩)).val.val.2
      have hsq : sq (eOdd (b, ⟨xy, hodd⟩)).val.val.2 % 2 = 1 := by omega
      rw [hw', np2, hsq, pow_one]
    rw [hval false, hval true]
    ext n; simp [cmo]; split_ifs <;> ring
  rw [hEven, hOdd]
  -- Now combine on ℤ × ℤ by splitting RHS into even and odd (xy.1 + xy.2)
  have hs2 : ∀ f : ℤ × ℤ → ℤ, Summable (fun xy : ℤ × ℤ => mo (2 * w3 xy) (f xy)) := fun f =>
    summable_mono (fun xy => 2 * w3 xy) f fun n =>
      (fw3 n).subset (fun xy h => by change w3 xy ≤ n; change 2 * w3 xy ≤ n at h; omega)
  let evSet : Set (ℤ × ℤ) := {xy : ℤ × ℤ | (2 : ℤ) ∣ (xy.1 + xy.2)}
  have hEvenSplit := (Summable.tsum_subtype_add_tsum_subtype_compl (hs2 (fun _ => 1)) evSet).symm
  have hRhsSplit := (Summable.tsum_subtype_add_tsum_subtype_compl
      (hs2 (fun xy => (-1) ^ (sq xy.1 + sq xy.2))) evSet).symm
  rw [hEvenSplit, hRhsSplit, add_assoc]
  congr 1
  · refine tsum_congr fun ⟨xy, hev⟩ => ?_
    have h1 := sm2 xy.1; have h2 := sm2 xy.2
    have hev' : (2 : ℤ) ∣ (xy.1 + xy.2) := hev
    rw [Int.dvd_iff_emod_eq_zero] at hev'
    have hm : (sq xy.1 + sq xy.2) % 2 = 0 := by omega
    rw [np2 (sq xy.1 + sq xy.2), hm, pow_zero]
  · have hsA : Summable (fun xy : (evSetᶜ : Set (ℤ × ℤ)) => mo (2 * w3 xy.val) 1) :=
      (hs2 (fun _ => 1)).subtype _
    have hsB : Summable (fun xy : (evSetᶜ : Set (ℤ × ℤ)) => mo (2 * w3 xy.val) (-2)) :=
      (hs2 (fun _ => -2)).subtype _
    have hOdd' : (∑' xy : {xy : ℤ × ℤ // ¬ (2 : ℤ) ∣ (xy.1 + xy.2)}, mo (2 * w3 xy.val) (-2)) =
        ∑' xy : (evSetᶜ : Set (ℤ × ℤ)), mo (2 * w3 xy.val) (-2) := rfl
    rw [hOdd', ← hsA.tsum_add hsB]
    refine tsum_congr fun ⟨xy, hodd⟩ => ?_
    have h1 := sm2 xy.1; have h2 := sm2 xy.2
    have hodd' : ¬ (2 : ℤ) ∣ (xy.1 + xy.2) := hodd
    rw [Int.dvd_iff_emod_eq_zero] at hodd'
    have hm : (sq xy.1 + sq xy.2) % 2 = 1 := by omega
    rw [np2 (sq xy.1 + sq xy.2), hm, pow_one]
    ext n; simp [cmo]; split_ifs <;> ring

/-! Section 3: Gauss's Identity over Z and the generating function of overpartitionCount -/

abbrev OddPair := Finset ℕ × Finset ℕ

def popOdd (s : Finset ℕ) : Finset ℕ :=
  s.preimage Nat.succ Nat.succ_injective.injOn

def pushOdd (addZero : Bool) (s : Finset ℕ) : Finset ℕ :=
  if addZero then insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩)
  else s.map ⟨Nat.succ, Nat.succ_injective⟩

lemma mem_popOdd (s : Finset ℕ) (x : ℕ) :
    x ∈ popOdd s ↔ x + 1 ∈ s := by
  simp [popOdd, Nat.succ_eq_add_one]

lemma mem_pushOdd_zero (b : Bool) (s : Finset ℕ) :
    0 ∈ pushOdd b s ↔ b = true := by
  cases b <;> simp [pushOdd, Finset.mem_map]

lemma mem_pushOdd_succ (b : Bool) (s : Finset ℕ) (x : ℕ) :
    x + 1 ∈ pushOdd b s ↔ x ∈ s := by
  cases b <;> simp [pushOdd, Finset.mem_map, Nat.succ_eq_add_one]

lemma pop_pushOdd (b : Bool) (s : Finset ℕ) : popOdd (pushOdd b s) = s := by
  ext x; simp [mem_popOdd, mem_pushOdd_succ]

lemma push_popOdd (s : Finset ℕ) : pushOdd (decide (0 ∈ s)) (popOdd s) = s := by
  ext x
  cases x with
  | zero => simp [mem_pushOdd_zero]
  | succ x => simp [mem_pushOdd_succ, mem_popOdd]

def oddShift : OddPair ≃ OddPair where
  toFun p := (pushOdd (decide (0 ∉ p.2)) p.1, popOdd p.2)
  invFun p := (popOdd p.1, pushOdd (decide (0 ∉ p.1)) p.2)
  left_inv := by
    rintro ⟨u, v⟩
    have h := push_popOdd v
    simp only [pop_pushOdd]
    by_cases hz : 0 ∈ v <;> simpa [hz, mem_pushOdd_zero] using congrArg (fun s => (u, s)) h
  right_inv := by
    rintro ⟨u, v⟩
    have h := push_popOdd u
    simp only [pop_pushOdd]
    by_cases hz : 0 ∈ u <;> simpa [hz, mem_pushOdd_zero] using congrArg (fun s => (s, v)) h

def oddWeight (s : Finset ℕ) : ℕ := ∑ i ∈ s, (2 * i + 1)
def energy (p : OddPair) : ℕ := oddWeight p.1 + oddWeight p.2
def charge (p : OddPair) : ℤ := (p.1.card : ℤ) - p.2.card

lemma card_pushOdd (b : Bool) (s : Finset ℕ) :
    (pushOdd b s).card = s.card + (if b then 1 else 0) := by
  cases b <;> simp [pushOdd, Finset.card_insert_of_notMem, Finset.mem_map]

lemma weight_pushOdd (b : Bool) (s : Finset ℕ) :
    oddWeight (pushOdd b s) = oddWeight s + 2 * s.card + (if b then 1 else 0) := by
  have hmap : ∑ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, (2 * i + 1) =
      oddWeight s + 2 * s.card := by
    rw [Finset.sum_map, oddWeight]
    simp only [Function.Embedding.coeFn_mk]
    rw [show (fun i : ℕ => 2 * i.succ + 1) = fun i => (2 * i + 1) + 2 by ext i; omega,
      Finset.sum_add_distrib]
    simp [Nat.mul_comm]
  cases b
  · simpa [pushOdd, oddWeight] using hmap
  · have hh : (0 : ℕ) ∉ s.map ⟨Nat.succ, Nat.succ_injective⟩ := by simp [Finset.mem_map]
    simp [pushOdd, oddWeight, Finset.sum_insert hh, hmap, Nat.add_comm 1]

lemma shift_charge (p : OddPair) : charge (oddShift p) = charge p + 1 := by
  rcases p with ⟨u, v⟩
  have h := congrArg Finset.card (push_popOdd v)
  rw [card_pushOdd] at h
  change ((pushOdd (decide (0 ∉ v)) u).card : ℤ) - (popOdd v).card = (u.card : ℤ) - v.card + 1
  rw [card_pushOdd]
  by_cases hz : 0 ∈ v <;> simp [hz] at h ⊢ <;> omega

lemma shift_energy (p : OddPair) :
    (energy (oddShift p) : ℤ) = energy p + 2 * charge p + 1 := by
  rcases p with ⟨u, v⟩
  have hc := congrArg Finset.card (push_popOdd v)
  have hw := congrArg oddWeight (push_popOdd v)
  rw [card_pushOdd] at hc
  rw [weight_pushOdd] at hw
  change (↑(oddWeight (pushOdd (decide (0 ∉ v)) u) + oddWeight (popOdd v)) : ℤ) =
    ↑(oddWeight u + oddWeight v) + 2 * ((u.card : ℤ) - v.card) + 1
  rw [weight_pushOdd]
  by_cases hz : 0 ∈ v <;> simp [hz] at hc hw ⊢ <;> omega

lemma finite_oddWeight_le (n : ℕ) : Set.Finite {s : Finset ℕ | oddWeight s ≤ n} := by
  refine ((range (n + 1)).powerset.finite_toSet).subset ?_
  intro s hs
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro i hi
  have hz : 2 * i + 1 ≤ oddWeight s :=
    Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
  simp only [Set.mem_setOf_eq] at hs
  rw [mem_range]
  omega

lemma finite_energy_le (n : ℕ) : Set.Finite {p : OddPair | energy p ≤ n} := by
  refine ((finite_oddWeight_le n).prod (finite_oddWeight_le n)).subset ?_
  intro p hp
  change oddWeight p.1 ≤ n ∧ oddWeight p.2 ≤ n
  change oddWeight p.1 + oddWeight p.2 ≤ n at hp
  omega

lemma energy_summable : Summable (fun p : OddPair => q ^ energy p) := by
  simpa only [mono_one] using summable_mono energy (fun _ => 1) finite_energy_le

def chargeSeries (j : ℤ) : S := ∑' p : {p : OddPair // charge p = j}, q ^ energy p.val

lemma charge_summable (j : ℤ) :
    Summable (fun p : {p : OddPair // charge p = j} => q ^ energy p.val) := by
  simp_rw [← mono_one]
  apply summable_mono
  intro n
  exact (finite_energy_le n).preimage Subtype.val_injective.injOn

lemma charge_rec (n : ℕ) : chargeSeries (↑(n + 1)) = q ^ (2 * n + 1) * chargeSeries n := by
  have hshift (p : OddPair) : charge p = (n : ℤ) ↔ charge (oddShift p) = (↑(n + 1) : ℤ) := by
    rw [shift_charge]; omega
  let e : {p : OddPair // charge p = (n : ℤ)} ≃ {p : OddPair // charge p = (↑(n + 1) : ℤ)} :=
    Equiv.subtypeEquiv oddShift hshift
  conv_lhs => rw [chargeSeries, ← e.tsum_eq]
  rw [chargeSeries, ← (charge_summable n).tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hp := p.prop
  have h := shift_energy p.val
  change q ^ energy (oddShift p.val) = q ^ (2 * n + 1) * q ^ energy p.val
  rw [← pow_add]
  congr 1
  omega

lemma charge_neg (j : ℤ) : chargeSeries (-j) = chargeSeries j := by
  let e : {p : OddPair // charge p = j} ≃ {p : OddPair // charge p = -j} :=
    Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun p => by
      change charge p = j ↔ (p.2.card : ℤ) - p.1.card = -j
      unfold charge; omega)
  conv_lhs => rw [chargeSeries, ← e.tsum_eq]
  unfold chargeSeries
  refine tsum_congr fun p => ?_
  change q ^ (oddWeight p.val.2 + oddWeight p.val.1) = _
  rw [Nat.add_comm]; rfl

lemma charge_closed (j : ℤ) : chargeSeries j = q ^ sq j * chargeSeries 0 := by
  have h (n : ℕ) : chargeSeries n = q ^ (n ^ 2) * chargeSeries 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [charge_rec, ih, ← mul_assoc, ← pow_add]
      congr 2; ring
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    simpa [sq] using h j
  · have hj' : 0 ≤ -j := by omega
    have hh : (-j : ℤ) = j.natAbs := by
      rw [← Int.natAbs_neg j, Int.natAbs_of_nonneg hj']
    rw [← charge_neg j, hh, h]; rfl

lemma even_energy_at_zero (p : {p : OddPair // charge p = 0}) : 2 ∣ energy p.val := by
  have h (s : Finset ℕ) : oddWeight s = 2 * (∑ i ∈ s, i) + s.card := by
    simp [oddWeight, Finset.sum_add_distrib, Finset.mul_sum]
  rcases p with ⟨⟨u, v⟩, hp⟩
  unfold charge at hp
  dsimp only at hp
  have hcard : u.card = v.card := by omega
  change 2 ∣ (oddWeight u + oddWeight v)
  rw [h, h, hcard, Nat.dvd_iff_mod_eq_zero]
  omega

lemma charge_zero_even : fl (chargeSeries 0) = chargeSeries 0 := by
  rw [chargeSeries, (charge_summable 0).map_tsum fl cfl]
  refine tsum_congr fun p => ?_
  obtain ⟨m, hm⟩ := even_energy_at_zero p
  rw [← mono_one, fmo, hm, pow_mul]
  norm_num

lemma energy_eq_zero (p : OddPair) : energy p = 0 ↔ p = (∅, ∅) := by
  have hw (s : Finset ℕ) (hs : oddWeight s = 0) : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h : 2 * i + 1 ≤ oddWeight s :=
      Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  constructor
  · intro h
    exact Prod.ext (hw _ (by simpa [energy] using (Nat.add_eq_zero_iff.mp h).1))
      (hw _ ((Nat.add_eq_zero_iff.mp h).2))
  · rintro rfl; simp [energy, oddWeight]

lemma charge_zero_const : (chargeSeries 0).constantCoeff = 1 := by
  let p : {p : OddPair // charge p = 0} := ⟨(∅, ∅), by simp [charge]⟩
  rw [← coeff_zero_eq_constantCoeff_apply, chargeSeries,
    (charge_summable 0).map_tsum _ (continuous_coeff ℤ 0), tsum_eq_single p]
  · simp [p, energy, oddWeight]
  · intro j hj
    have h : energy j.val ≠ 0 := fun h => hj (Subtype.ext ((energy_eq_zero _).mp h))
    simp [coeff_X_pow, h, h.symm]

lemma sum_energy : (∑' p : OddPair, q ^ energy p) = A * chargeSeries 0 := by
  let e := Equiv.sigmaFiberEquiv charge
  rw [← e.tsum_eq]
  have hs : Summable (fun p : (j : ℤ) × {p : OddPair // charge p = j} => q ^ energy (e p)) := by
    simp_rw [← mono_one]
    apply summable_mono
    intro n
    exact (finite_energy_le n).preimage e.injective.injOn
  have he : (∑' p : (j : ℤ) × {p : OddPair // charge p = j}, q ^ energy (e p)) =
      ∑' j : ℤ, chargeSeries j :=
    Summable.tsum_sigma'
      (f := fun p : (j : ℤ) × {p : OddPair // charge p = j} => q ^ energy p.2.val)
      charge_summable hs
  rw [he, show (∑' j : ℤ, chargeSeries j) = (∑' j : ℤ, q ^ sq j * chargeSeries 0) from
    tsum_congr charge_closed]
  have ha : Summable (fun j : ℤ => q ^ sq j) := by simpa only [mono_one] using sa
  simpa only [A, mono_one] using ha.tsum_mul_right (chargeSeries 0)

def pfactor (a : ℤ) (d e i : ℕ) : S := 1 + mo (d * i + e) a
def pprod (a : ℤ) (d e : ℕ) : S := ∏' i : ℕ, pfactor a d e i

lemma prod_terms_summable (a : ℤ) (d e : ℕ) (hd : 0 < d := by decide) :
    Summable (fun s : Finset ℕ => ∏ i ∈ s, mo (d * i + e) a) := by
  apply WithPiTopology.summable_prod_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, fun i hi => ?_⟩
  have h : (↑(d * i + e) : ℕ∞) ≤ (mo (d * i + e) a).order := by
    rw [mo, monomial_eq_C_mul_X_pow]
    have := le_order_mul (C a) (q ^ (d * i + e))
    rw [order_X_pow] at this
    exact le_add_self.trans this
  refine lt_of_lt_of_le ?_ h
  exact_mod_cast (show n < d * i + e by
    have := Nat.le_mul_of_pos_left i hd
    omega)

lemma pprod_has (a : ℤ) (d e : ℕ) (hd : 0 < d := by decide) :
    HasProd (pfactor a d e) (pprod a d e) :=
  (multipliable_one_add_of_summable_prod (prod_terms_summable a d e hd)).hasProd

lemma pprod_const (a : ℤ) (d e : ℕ) (hd : 0 < d := by decide) (he : 0 < e := by decide) :
    (pprod a d e).constantCoeff = 1 := by
  unfold pprod
  rw [(pprod_has a d e hd).multipliable.map_tprod (constantCoeff (R := ℤ))
    (continuous_constantCoeff ℤ)]
  have hh (i : ℕ) : (pfactor a d e i).constantCoeff = 1 := by
    have hp : 0 ≠ d * i + e := by omega
    rw [pfactor, map_add, map_one, ← coeff_zero_eq_constantCoeff_apply, cmo, if_neg hp, add_zero]
  simp [hh]

lemma pprod_V (a : ℤ) (d e k : ℕ) (hd : 0 < d := by decide) (hk : k ≠ 0 := by decide) :
    V k (pprod a d e) hk = pprod a (k * d) (k * e) := by
  unfold pprod V
  rw [(pprod_has a d e hd).multipliable.map_tprod (expand k hk) (cont_V k hk)]
  refine tprod_congr fun i => ?_
  change V k (1 + mo (d * i + e) a) hk = 1 + mo (k * d * i + k * e) a
  rw [va2, vo, vmo, Nat.mul_add, Nat.mul_assoc]

lemma odd_prod_flip : fl (pprod 1 2 1) = pprod (-1) 2 1 := by
  unfold pprod
  rw [(pprod_has 1 2 1).multipliable.map_tprod fl cfl]
  refine tprod_congr fun i => ?_
  change fl (1 + mo (2 * i + 1) 1) = 1 + mo (2 * i + 1) (-1)
  rw [map_add, map_one, fmo, pow_add, pow_mul]
  norm_num

lemma pprod_pm (d e : ℕ) (hd : 0 < d := by decide) :
    pprod 1 d e * pprod (-1) d e = V 2 (pprod (-1) d e) := by
  rw [pprod_V (-1) d e 2 hd]
  symm
  apply HasProd.tprod_eq
  refine ((pprod_has 1 d e hd).mul (pprod_has (-1) d e hd)).congr_fun ?_
  intro i
  have hneg : mo (d * i + e) (-1) = -q ^ (d * i + e) := by
    simp [mo, monomial_eq_C_mul_X_pow]
  have hneg' : mo ((2 * d) * i + 2 * e) (-1) = -q ^ ((2 * d) * i + 2 * e) := by
    simp [mo, monomial_eq_C_mul_X_pow]
  rw [pfactor, pfactor, pfactor, mono_one, hneg, hneg',
    show 2 * d * i + 2 * e = (d * i + e) + (d * i + e) by ring, pow_add]
  ring

lemma pprod_split :
    pprod (-1) 1 1 = pprod (-1) 2 1 * V 2 (pprod (-1) 1 1) := by
  rw [pprod_V (-1) 1 1 2]
  apply HasProd.tprod_eq
  have h1 : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2 * k)) (pprod (-1) 2 1) :=
    (pprod_has (-1) 2 1).congr_fun (fun i => by simp [pfactor])
  have h2 : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2 * k + 1)) (pprod (-1) (2 * 1) (2 * 1)) :=
    (pprod_has (-1) 2 2).congr_fun (fun i => by simp [pfactor, Nat.add_assoc])
  exact h1.even_mul_odd h2

lemma odd_plus_sq :
    pprod 1 2 1 ^ 2 = ∑' p : OddPair, q ^ energy p := by
  have hs : Summable (fun s : Finset ℕ => ∏ i ∈ s, mo (2 * i + 1)) :=
    prod_terms_summable 1 2 1
  have hterm (s : Finset ℕ) : (∏ i ∈ s, mo (2 * i + 1)) = q ^ (oddWeight s) := by
    simp [mono_one, oddWeight, Finset.prod_pow_eq_pow_sum]
  rw [pow_two, pprod, show pfactor 1 2 1 = (fun i => 1 + mo (2 * i + 1)) from rfl, tprod_one_add hs]
  rw [Summable.tsum_mul_tsum hs hs]
  · refine tsum_congr fun p => ?_
    rw [hterm, hterm, energy, pow_add]
  · simpa only [hterm, ← pow_add, energy] using energy_summable

abbrev evProd : S := V 2 (pprod (-1) 1 1)
def plusProd : S := evProd * pprod 1 2 1 ^ 2
def minusProd : S := evProd * pprod (-1) 2 1 ^ 2

lemma prod_dup : plusProd * minusProd = (V 2 minusProd) ^ 2 := by
  have h1 := pprod_pm 2 1
  have h2 := congrArg (expand (R := ℤ) 2 (by decide)) pprod_split
  change evProd = V 2 (pprod (-1) 2 1 * evProd) at h2
  rw [vpr] at h2
  unfold plusProd minusProd
  simp only [vpr, vpw]
  calc
    _ = evProd ^ 2 * (pprod 1 2 1 * pprod (-1) 2 1) ^ 2 := by ring
    _ = (V 2 (pprod (-1) 2 1) * V 2 evProd) ^ 2 * (V 2 (pprod (-1) 2 1)) ^ 2 := by
      rw [h1]
      conv_lhs => rw [h2]
    _ = _ := by ring

lemma gauss_identity : minusProd = B := by
  let t := evProd * chargeSeries 0
  have h1 : plusProd = A * t := by
    rw [plusProd, odd_plus_sq, sum_energy]
    unfold t; ring
  have h2 : minusProd = B * t := by
    have h := congrArg fl h1
    simpa only [plusProd, minusProd, map_mul, map_pow, flip_V2, odd_prod_flip, B, t,
      charge_zero_even] using h
  have ht : t.constantCoeff = 1 := by
    simp [t, charge_zero_const, pprod_const (-1) 1 1]
  have h := prod_dup
  rw [h1, h2, vpr, mul_mul_mul_comm, dup_mul] at h
  have hfix : t ^ 2 = V 2 (t ^ 2) := by
    rw [vpw]
    have hn : V 2 B ^ 2 ≠ 0 := by
      apply pow_ne_zero
      exact (isUnit_iff_constantCoeff.mpr (by simp [cB])).ne_zero
    apply mul_left_cancel₀ hn
    rw [vpw] at h
    rw [pow_two t]
    simpa only [mul_pow, ← pow_two] using h
  have hs : t ^ 2 = 1 := by
    simpa [ht] using fix_expand2 _ hfix
  have ht1 : t = 1 := by
    have he : (t - 1) * (t + 1) = 0 := by linear_combination hs
    have hn : t + 1 ≠ 0 := by
      intro hzero
      have hh := congrArg (constantCoeff (R := ℤ)) hzero
      simp only [map_add, map_one, map_zero, ht] at hh
      omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  simp [h2, ht1]

def overG : S := Nat.Partition.genFun (fun _ _ => (2 : ℤ))
def localOver (i : ℕ) : S := 1 + ∑' j : ℕ, (2 : ℤ) • q ^ ((i + 1) * (j + 1))

lemma localOver_mul (i : ℕ) : localOver i * pfactor (-1) 1 1 i = pfactor 1 1 1 i := by
  let f : S := q ^ (i + 1)
  have hc : f.constantCoeff = 0 := by
    simp [f, ← coeff_zero_eq_constantCoeff_apply, coeff_X_pow]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
  have hg := WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
  rw [hs.tsum_eq_zero_add, pow_zero] at hg
  have hf (j : ℕ) : q ^ ((i + 1) * (j + 1)) = f ^ (j + 1) := by rw [pow_mul]
  have hsm : ∑' j : ℕ, (2 : ℤ) • q ^ ((i + 1) * (j + 1)) = 2 * ∑' j : ℕ, f ^ (j + 1) := by
    simp_rw [hf, zsmul_eq_mul, Int.cast_ofNat]
    have hs' : Summable (fun j : ℕ => f ^ (j + 1)) := hs.comp_injective Nat.succ_injective
    exact hs'.tsum_mul_left (2 : S)
  unfold localOver pfactor
  rw [hsm]
  simp only [one_mul, mo, monomial_eq_C_mul_X_pow, map_neg, map_one]
  change (1 + 2 * ∑' j : ℕ, f ^ (j + 1)) * (1 + -f) = 1 + f
  linear_combination 2 * hg

lemma overG_mul_B : overG * B = 1 := by
  have hov : HasProd localOver overG := Nat.Partition.hasProd_genFun (fun _ _ => (2 : ℤ))
  have hp := (hov.mul (pprod_has (-1) 1 1)).congr_fun (fun i => (localOver_mul i).symm)
  have hprod : overG * pprod (-1) 1 1 = pprod 1 1 1 := hp.tprod_eq.symm
  have he : overG * (pprod (-1) 1 1) ^ 2 = evProd := by
    rw [pow_two, ← mul_assoc, hprod]
    exact pprod_pm 1 1
  have hn : evProd ≠ 0 := (isUnit_iff_constantCoeff.mpr (by
    simp [pprod_const (-1) 1 1])).ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_one, ← mul_assoc, mul_comm evProd overG, mul_assoc, ← gauss_identity, minusProd]
  have hsq : (pprod (-1) 1 1) ^ 2 = pprod (-1) 2 1 ^ 2 * evProd ^ 2 := by
    conv_lhs => rw [pprod_split]
    ring
  calc
    overG * (evProd * (evProd * pprod (-1) 2 1 ^ 2))
      = overG * (pprod (-1) 2 1 ^ 2 * evProd ^ 2) := by ring
    _ = overG * (pprod (-1) 1 1) ^ 2 := by rw [hsq]
    _ = evProd := he

lemma coeff_localOver (i k : ℕ) :
    coeff k (localOver i) = if k = 0 then 1 else if (i + 1) ∣ k then 2 else 0 := by
  unfold localOver
  have hs : Summable (fun j : ℕ => (2 : ℤ) • q ^ ((i + 1) * (j + 1))) :=
    Nat.Partition.summable_genFun_term (R := ℤ) (fun _ _ => (2 : ℤ)) i
  rw [map_add, coeff_one, hs.map_tsum _ (continuous_coeff ℤ k)]
  have hterm : ∀ k r : ℕ, coeff k ((2 : ℤ) • q ^ r) = if k = r then 2 else 0 := by
    intro k r
    rw [zsmul_eq_mul, Int.cast_ofNat, C_ofNat 2, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl, if_pos rfl]
    have h0 : (∑' j : ℕ, coeff 0 ((2 : ℤ) • q ^ ((i + 1) * (j + 1)))) = 0 := by
      have hz : (fun j : ℕ => coeff 0 ((2 : ℤ) • q ^ ((i + 1) * (j + 1)))) = fun _ => 0 := by
        ext j
        have hne : (i + 1) * (j + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero i) (Nat.succ_ne_zero j)
        rw [hterm, if_neg hne.symm]
      rw [hz, tsum_zero]
    omega
  · rw [if_neg hk, if_neg hk, zero_add]
    by_cases hd : (i + 1) ∣ k
    · rw [if_pos hd]
      obtain ⟨m, rfl⟩ := hd
      have hm : m ≠ 0 := by rintro rfl; exact hk (by simp)
      rw [tsum_eq_single (m - 1)]
      · have hm1 : m - 1 + 1 = m := by omega
        rw [hterm, hm1, if_pos rfl]
      · intro j hj
        have hne' : (i + 1) * m ≠ (i + 1) * (j + 1) := by
          intro heq
          exact hj (by
            have : m = j + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) heq
            omega)
        rw [hterm, if_neg hne']
    · rw [if_neg hd]
      have hz : (fun j : ℕ => coeff k ((2 : ℤ) • q ^ ((i + 1) * (j + 1)))) = fun _ => 0 := by
        ext j
        have hne : k ≠ (i + 1) * (j + 1) := by
          rintro rfl
          exact hd (dvd_mul_right (i + 1) (j + 1))
        rw [hterm, if_neg hne]
      rw [hz, tsum_zero]

lemma V_localOver (d : ℕ) (hd : d ≠ 0) (i : ℕ) :
    V d (localOver i) hd = localOver (d * (i + 1) - 1) := by
  ext k
  rw [cv, coeff_localOver, coeff_localOver]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  have hsub : d * (i + 1) - 1 + 1 = d * (i + 1) := by
    have : 1 ≤ d * (i + 1) := Nat.mul_pos hdpos (Nat.succ_pos i)
    omega
  rw [hsub]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    by_cases hdk : d ∣ k
    · rw [if_pos hdk]
      obtain ⟨m, rfl⟩ := hdk
      have hm : m ≠ 0 := by rintro rfl; exact hk (by simp)
      rw [Nat.mul_div_cancel_left m hdpos, if_neg hm]
      by_cases hi : (i + 1) ∣ m
      · rw [if_pos hi, if_pos (Nat.mul_dvd_mul_left d hi)]
      · rw [if_neg hi, if_neg]
        intro hmul
        exact hi ((Nat.mul_dvd_mul_iff_left hdpos).mp hmul)
    · rw [if_neg hdk, if_neg]
      intro hmul
      exact hdk (dvd_trans (dvd_mul_right d (i + 1)) hmul)

def AgreeUpTo (n : ℕ) (f g : S) : Prop := ∀ k ≤ n, coeff k f = coeff k g

lemma AgreeUpTo.refl (n : ℕ) (f : S) : AgreeUpTo n f f := fun _ _ => rfl
lemma AgreeUpTo.symm {n : ℕ} {f g : S} (h : AgreeUpTo n f g) : AgreeUpTo n g f :=
  fun k hk => (h k hk).symm
lemma AgreeUpTo.trans {n : ℕ} {f g h : S} (h1 : AgreeUpTo n f g) (h2 : AgreeUpTo n g h) :
    AgreeUpTo n f h := fun k hk => (h1 k hk).trans (h2 k hk)

lemma AgreeUpTo.mul {n : ℕ} {f1 g1 f2 g2 : S}
    (h1 : AgreeUpTo n f1 g1) (h2 : AgreeUpTo n f2 g2) :
    AgreeUpTo n (f1 * f2) (g1 * g2) := by
  intro k hk
  simp only [coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = k := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

lemma AgreeUpTo.V {n : ℕ} (d : ℕ) (hd : d ≠ 0) {f g : S} (h : AgreeUpTo n f g) :
    AgreeUpTo n (V d f hd) (V d g hd) := by
  intro k hk
  rw [cv, cv]
  split_ifs with hdk
  · exact h (k / d) (le_trans (Nat.div_le_self k d) hk)
  · rfl

lemma agree_localOver_one {n i : ℕ} (hi : n ≤ i) : AgreeUpTo n (localOver i) 1 := by
  intro k hk
  rw [coeff_localOver, coeff_one]
  by_cases hk0 : k = 0
  · simp [hk0]
  · rw [if_neg hk0, if_neg hk0, if_neg]
    intro hd
    have hle : i + 1 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd
    omega

lemma agree_overG_finprod (n N : ℕ) (hN : n ≤ N) :
    AgreeUpTo n overG (∏ i ∈ range N, localOver i) := by
  intro k hk
  have hov : HasProd localOver overG := Nat.Partition.hasProd_genFun (fun _ _ => (2 : ℤ))
  have htend : Tendsto (fun s : Finset ℕ => coeff k (∏ i ∈ s, localOver i)) atTop
      (nhds (coeff k overG)) :=
    (continuous_coeff ℤ k).continuousAt.tendsto.comp hov
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      coeff k (∏ i ∈ s, localOver i) = coeff k (∏ i ∈ range N, localOver i) := by
    rw [Filter.eventually_atTop]
    refine ⟨range N, fun s hs => ?_⟩
    have hsplit : ∏ i ∈ s, localOver i =
        (∏ i ∈ range N, localOver i) * (∏ i ∈ s \ range N, localOver i) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs]
    rw [hsplit]
    have htail : AgreeUpTo k (∏ i ∈ s \ range N, localOver i) 1 := by
      classical
      have : ∀ t : Finset ℕ, (∀ i ∈ t, k ≤ i) → AgreeUpTo k (∏ i ∈ t, localOver i) 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simpa using AgreeUpTo.refl k 1
        | insert a t ha ih =>
          intro hle
          rw [Finset.prod_insert ha]
          have h1 := agree_localOver_one (hle a (Finset.mem_insert_self a t))
          have h2 := ih (fun i hi => hle i (Finset.mem_insert_of_mem hi))
          simpa using h1.mul h2
      apply this
      intro i hi
      have hnot : i ∉ range N := (Finset.mem_sdiff.mp hi).2
      rw [Finset.mem_range] at hnot
      omega
    have := (AgreeUpTo.refl k (∏ i ∈ range N, localOver i)).mul htail
    simpa using this k le_rfl
  exact (tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)))

def F (m : ℕ) : S := PowerSeries.mk (countUpTo m)

lemma F_zero : F 0 = 1 := by
  ext n; simp [F, countUpTo, coeff_one]

lemma F_succ (m : ℕ) :
    F (m + 1) = if (m + 1) % 4 ≠ 0 ∧ (m + 1) % 3 ≠ 0 then F m * localOver m else F m := by
  ext n
  by_cases hcond : (m + 1) % 4 ≠ 0 ∧ (m + 1) % 3 ≠ 0
  · rw [if_pos hcond]
    simp only [F, coeff_mk, countUpTo, if_pos hcond, coeff_mul]
    classical
    have h0mem : (n, 0) ∈ HasAntidiagonal.antidiagonal n := by
      simp [HasAntidiagonal.mem_antidiagonal]
    rw [← Finset.add_sum_erase _ _ h0mem]
    dsimp only
    rw [coeff_localOver, if_pos rfl, mul_one]
    congr 1
    let g : ℕ → ℕ × ℕ := fun i => (n - (i + 1) * (m + 1), (i + 1) * (m + 1))
    have hsub : (range (n / (m + 1))).image g ⊆ (HasAntidiagonal.antidiagonal n).erase (n, 0) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_range] at hi
      have hle : (i + 1) * (m + 1) ≤ n := by
        have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hi)
        exact this.trans (Nat.div_mul_le_self n (m + 1))
      rw [Finset.mem_erase, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, Nat.sub_add_cancel hle⟩
      intro heq
      have h2 : (i + 1) * (m + 1) = 0 := congrArg Prod.snd heq
      exact Nat.mul_ne_zero (Nat.succ_ne_zero i) (Nat.succ_ne_zero m) h2
    have hzero : ∀ p ∈ (HasAntidiagonal.antidiagonal n).erase (n, 0),
        p ∉ (range (n / (m + 1))).image g →
        countUpTo m p.1 * coeff p.2 (localOver m) = 0 := by
      intro p hp hnp
      rw [Finset.mem_erase, HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 0 := by
        intro hz
        apply hp.1
        exact Prod.ext (by omega) hz
      rw [coeff_localOver, if_neg hp2]
      split_ifs with hd
      · exfalso
        obtain ⟨q, hq⟩ := hd
        have hqpos : 0 < q := by
          cases q with
          | zero => simp at hq; exact False.elim (hp2 hq)
          | succ _ => exact Nat.succ_pos _
        apply hnp
        rw [Finset.mem_image]
        refine ⟨q - 1, ?_, ?_⟩
        · rw [Finset.mem_range]
          have : q * (m + 1) ≤ n := by rw [mul_comm, ← hq]; omega
          have hqle : q ≤ n / (m + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr this
          omega
        · have hqm : (q - 1 + 1) * (m + 1) = p.2 := by
            rw [Nat.sub_add_cancel hqpos, mul_comm, hq]
          exact Prod.ext (by dsimp [g]; omega) hqm
      · ring
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp [g]
      rw [coeff_localOver]
      have hne : (i + 1) * (m + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero i) (Nat.succ_ne_zero m)
      rw [if_neg hne, if_pos (dvd_mul_left (m + 1) (i + 1))]
      ring
    · intro a _ b _ hab
      have h2 : (a + 1) * (m + 1) = (b + 1) * (m + 1) := congrArg Prod.snd hab
      have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h2
      omega
  · rw [if_neg hcond]
    simp [F, countUpTo, hcond]

lemma F_eq_prod (N : ℕ) :
    F N = ∏ d ∈ (Icc 1 N).filter (fun d => d % 4 ≠ 0 ∧ d % 3 ≠ 0), localOver (d - 1) := by
  induction N with
  | zero => simp [F_zero]
  | succ m ih =>
    rw [F_succ, ih]
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, Finset.filter_insert]
    split_ifs with hcond
    · rw [Finset.prod_insert (by simp [hnot]), mul_comm]
      simp
    · rfl

lemma countUpTo_eq_of_le {m n : ℕ} (h : n ≤ m) : countUpTo m n = overpartitionCount n := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : n ≤ m := Nat.lt_succ_iff.mp hlt
      have hdiv : n / (m + 1) = 0 := Nat.div_eq_of_lt hlt
      simp only [countUpTo, hdiv, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
        ite_self]
      exact ih hle

def genB43 : S := PowerSeries.mk overpartitionCount

lemma agree_genB43_F (n N : ℕ) (hN : n ≤ N) : AgreeUpTo n genB43 (F N) := by
  intro k hk
  simp only [genB43, F, coeff_mk]
  exact (countUpTo_eq_of_le (le_trans hk hN)).symm

lemma finprod_range_eq_Icc (N : ℕ) :
    ∏ i ∈ range N, localOver i = ∏ d ∈ Icc 1 N, localOver (d - 1) := by
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro a _ b _ h; omega
  · intro d hd; rw [Finset.mem_Icc] at hd; exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; simp

lemma finprod_V_eq_filter (d M : ℕ) (hd : d ≠ 0) :
    V d (∏ i ∈ range M, localOver i) hd =
      ∏ r ∈ (Icc 1 (d * M)).filter (fun r => r % d = 0), localOver (r - 1) := by
  unfold V
  rw [map_prod (expand d hd)]
  refine Finset.prod_bij (fun i _ => d * (i + 1)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    refine ⟨⟨Nat.mul_pos hdpos (Nat.succ_pos i), Nat.mul_le_mul_left d hi⟩, ?_⟩
    exact Nat.mul_mod_right d (i + 1)
  · intro a _ b _ h
    have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h
    omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero hr.2
    obtain ⟨q, rfl⟩ := hdvd
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hqpos : 0 < q := by
      cases q with
      | zero => simp at hr
      | succ _ => exact Nat.succ_pos _
    have hqle : q ≤ M := Nat.le_of_mul_le_mul_left hr.1.2 hdpos
    refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hqpos]
  · intro i _
    exact V_localOver d hd i

lemma genB43_rel_overG :
    genB43 * V 3 overG * V 4 overG = overG * V 12 overG := by
  ext n
  let N : ℕ := 12 * (n + 1)
  have h1 : AgreeUpTo n genB43 (∏ d ∈ (Icc 1 N).filter (fun d => d % 4 ≠ 0 ∧ d % 3 ≠ 0),
      localOver (d - 1)) := by
    rw [← F_eq_prod N]
    exact agree_genB43_F n N (by omega)
  have h2 : AgreeUpTo n (V 3 overG)
      (∏ r ∈ (Icc 1 N).filter (fun r => r % 3 = 0), localOver (r - 1)) := by
    have h := (agree_overG_finprod n (4 * (n + 1)) (by omega)).V 3 (by decide)
    simpa only [finprod_V_eq_filter 3 (4 * (n + 1)) (by decide),
      show 3 * (4 * (n + 1)) = N by omega] using h
  have h3 : AgreeUpTo n (V 4 overG)
      (∏ r ∈ (Icc 1 N).filter (fun r => r % 4 = 0), localOver (r - 1)) := by
    have h := (agree_overG_finprod n (3 * (n + 1)) (by omega)).V 4 (by decide)
    simpa only [finprod_V_eq_filter 4 (3 * (n + 1)) (by decide),
      show 4 * (3 * (n + 1)) = N by omega] using h
  have h4 : AgreeUpTo n overG (∏ d ∈ Icc 1 N, localOver (d - 1)) := by
    rw [← finprod_range_eq_Icc N]
    exact agree_overG_finprod n N (by omega)
  have h5 : AgreeUpTo n (V 12 overG)
      (∏ r ∈ (Icc 1 N).filter (fun r => r % 12 = 0), localOver (r - 1)) := by
    have h := (agree_overG_finprod n (n + 1) (by omega)).V 12 (by decide)
    simpa only [finprod_V_eq_filter 12 (n + 1) (by decide),
      show 12 * (n + 1) = N by omega] using h
  have hlhs := (h1.mul h2).mul h3
  have hrhs := h4.mul h5
  rw [hlhs n le_rfl, hrhs n le_rfl]
  congr 1
  -- Finite product inclusion-exclusion on Icc 1 N
  let T := Icc 1 N
  let g : ℕ → S := fun d => localOver (d - 1)
  have hS1 : (∏ d ∈ T.filter (fun d => d % 3 = 0), g d) *
      (∏ d ∈ T.filter (fun d => ¬ d % 3 = 0), g d) = ∏ d ∈ T, g d :=
    Finset.prod_filter_mul_prod_filter_not T (fun d => d % 3 = 0) g
  have hS2 : (∏ d ∈ (T.filter (fun d => ¬ d % 3 = 0)).filter (fun d => d % 4 = 0), g d) *
      (∏ d ∈ (T.filter (fun d => ¬ d % 3 = 0)).filter (fun d => ¬ d % 4 = 0), g d) =
      ∏ d ∈ T.filter (fun d => ¬ d % 3 = 0), g d :=
    Finset.prod_filter_mul_prod_filter_not _ (fun d => d % 4 = 0) g
  have hS3 : (∏ d ∈ (T.filter (fun d => d % 4 = 0)).filter (fun d => d % 3 = 0), g d) *
      (∏ d ∈ (T.filter (fun d => d % 4 = 0)).filter (fun d => ¬ d % 3 = 0), g d) =
      ∏ d ∈ T.filter (fun d => d % 4 = 0), g d :=
    Finset.prod_filter_mul_prod_filter_not _ (fun d => d % 3 = 0) g
  have hf1 : (T.filter (fun d => ¬ d % 3 = 0)).filter (fun d => ¬ d % 4 = 0) =
      T.filter (fun d => d % 4 ≠ 0 ∧ d % 3 ≠ 0) := by
    ext d; simp only [Finset.mem_filter]; tauto
  have hf2 : (T.filter (fun d => d % 4 = 0)).filter (fun d => d % 3 = 0) =
      T.filter (fun d => d % 12 = 0) := by
    ext d
    simp only [Finset.mem_filter, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨hT, h4⟩, h3⟩
      exact ⟨hT, (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3⟩
    · rintro ⟨hT, h12⟩
      exact ⟨⟨hT, dvd_trans (by decide : 4 ∣ 12) h12⟩, dvd_trans (by decide : 3 ∣ 12) h12⟩
  have hf3 : (T.filter (fun d => d % 4 = 0)).filter (fun d => ¬ d % 3 = 0) =
      (T.filter (fun d => ¬ d % 3 = 0)).filter (fun d => d % 4 = 0) := by
    ext d; simp only [Finset.mem_filter]; tauto
  rw [hf1] at hS2
  rw [hf2, hf3] at hS3
  calc
    (∏ d ∈ T.filter (fun d => d % 4 ≠ 0 ∧ d % 3 ≠ 0), g d) *
        (∏ d ∈ T.filter (fun d => d % 3 = 0), g d) *
        (∏ d ∈ T.filter (fun d => d % 4 = 0), g d)
      = (∏ d ∈ T.filter (fun d => d % 4 ≠ 0 ∧ d % 3 ≠ 0), g d) *
        (∏ d ∈ T.filter (fun d => d % 3 = 0), g d) *
        ((∏ d ∈ T.filter (fun d => d % 12 = 0), g d) *
         (∏ d ∈ (T.filter (fun d => ¬ d % 3 = 0)).filter (fun d => d % 4 = 0), g d)) := by
        rw [hS3]
    _ = ((∏ d ∈ T.filter (fun d => d % 3 = 0), g d) *
         ((∏ d ∈ (T.filter (fun d => ¬ d % 3 = 0)).filter (fun d => d % 4 = 0), g d) *
          (∏ d ∈ T.filter (fun d => d % 4 ≠ 0 ∧ d % 3 ≠ 0), g d))) *
        (∏ d ∈ T.filter (fun d => d % 12 = 0), g d) := by ring
    _ = (∏ d ∈ T, g d) * (∏ d ∈ T.filter (fun d => d % 12 = 0), g d) := by
        rw [hS2, hS1]

lemma genB43_mul_B : genB43 * B * V 12 B = V 3 B * V 4 B := by
  have hV (d : ℕ) (hd : d ≠ 0) : V d overG hd * V d B hd = 1 := by
    rw [← vpr, overG_mul_B, vo]
  have h := congrArg (fun x => x * (B * V 3 B * V 4 B * V 12 B)) genB43_rel_overG
  calc
    genB43 * B * V 12 B
      = genB43 * (V 3 overG * V 3 B) * (V 4 overG * V 4 B) * B * V 12 B := by
        rw [hV 3 (by decide), hV 4 (by decide)]; ring
    _ = (genB43 * V 3 overG * V 4 overG) * (B * V 3 B * V 4 B * V 12 B) := by ring
    _ = (overG * V 12 overG) * (B * V 3 B * V 4 B * V 12 B) := h
    _ = (overG * B) * (V 12 overG * V 12 B) * (V 3 B * V 4 B) := by ring
    _ = V 3 B * V 4 B := by rw [overG_mul_B, hV 12 (by decide)]; ring

/-! Section 4: Generating functions for B(4n), B(8n), B(16n) and U(eta^j) -/

lemma U2_genB43 : U 2 genB43 * B ^ 2 * V 6 B = V 2 (B ^ 2 * V 3 B) := by
  have h1 : genB43 * V 2 (B ^ 2 * V 6 B) = (A * V 3 B) * V 2 (V 2 B) := by
    have h := congrArg (fun x => A * x) genB43_mul_B
    rw [vpr, ← dup_mul, vm 2 6 (by decide) (by decide), vm 2 2 (by decide) (by decide)]
    linear_combination h
  have h2 := congrArg (U 2) h1
  rw [umv 2 (by decide), umv 2 (by decide), U2_A_V3B, vpr] at h2
  rw [vpr, vpw]
  linear_combination h2

lemma U4_genB43 : U 4 genB43 * B ^ 2 = A ^ 2 := by
  have h1 : U 2 genB43 * V 2 (B ^ 4 * V 3 B) = A ^ 2 * V 2 (B ^ 2 * V 3 B) := by
    have h := congrArg (fun x => A ^ 2 * x) U2_genB43
    rw [vpr, vm 2 3 (by decide) (by decide)]
    have hab : A ^ 2 * B ^ 2 = V 2 (B ^ 4) := by
      have := congrArg (fun x => x ^ 2) dup_mul
      rw [← vpw, ← pow_mul] at this
      linear_combination this
    linear_combination h - U 2 genB43 * V 6 B * hab
  have h2 := congrArg (U 2) h1
  rw [umv 2 (by decide), umv 2 (by decide), U_U, pow_two A, U_AA] at h2
  have hu : IsUnit (B ^ 2 * V 3 B) :=
    (uB.pow 2).mul (isUnit_iff_constantCoeff.mpr (by simp [cB]))
  apply hu.mul_right_cancel
  linear_combination h2

lemma U2_A4 : U 2 (A ^ 4) = 2 * A ^ 4 - B ^ 4 := by
  have h1 : 2 * V 2 (U 2 (A ^ 4)) = 2 * V 2 (2 * A ^ 4 - B ^ 4) := by
    rw [te (A ^ 4), map_pow, show fl A = B from rfl]
    have hsq : (A ^ 2 + B ^ 2) ^ 2 = 4 * V 2 (A ^ 4) := by
      rw [dup_add, mul_pow, ← vpw, ← pow_mul]
      norm_num
    have hmul : (A * B) ^ 2 = V 2 (B ^ 4) := by
      rw [dup_mul, ← vpw, ← pow_mul]
    rw [vs, vpr, V_ofNat]
    linear_combination hsq - 2 * hmul
  have h2 := congrArg (U 2) (two_cancel h1)
  simpa only [U_V] using h2

lemma U8_genB43 : U 8 genB43 * B ^ 4 = 2 * A ^ 4 - B ^ 4 := by
  have h1 : U 4 genB43 * V 2 (B ^ 4) = A ^ 4 := by
    have h := congrArg (fun x => A ^ 2 * x) U4_genB43
    have hab : A ^ 2 * B ^ 2 = V 2 (B ^ 4) := by
      have := congrArg (fun x => x ^ 2) dup_mul
      rw [← vpw, ← pow_mul] at this
      linear_combination this
    linear_combination h - U 4 genB43 * hab
  have h2 := congrArg (U 2) h1
  rw [umv 2 (by decide), U_U, U2_A4] at h2
  exact h2

def d1 : S := PowerSeries.mk (fun n => coeff n (A - B) / 4)
def d2 : S := PowerSeries.mk (fun n => coeff n (A + B) / 2)

lemma A_sub_B_eq : A - B = 4 * d1 := by
  ext n
  rw [show (4 : S) = C (4 : ℤ) from (map_ofNat C 4).symm, coeff_C_mul, d1, coeff_mk]
  have hdvd : (4 : ℤ) ∣ coeff n (A - B) := by
    rw [map_sub, B, cf]
    by_cases h2 : 2 ∣ n
    · obtain ⟨j, rfl⟩ := h2
      rw [pow_mul]; norm_num
    · have hn0 : n ≠ 0 := by rintro rfl; exact h2 (dvd_zero 2)
      obtain ⟨c, hc⟩ := coeff_A_even_pos hn0
      have hodd : n = 2 * (n / 2) + 1 := by omega
      rw [hc, hodd, pow_add, pow_mul]
      norm_num
      exact ⟨c, by ring⟩
  exact (Int.mul_ediv_cancel' hdvd).symm

lemma A_add_B_eq : A + B = 2 * d2 := by
  ext n
  rw [show (2 : S) = C (2 : ℤ) from (map_ofNat C 2).symm, coeff_C_mul, d2, coeff_mk]
  have hdvd : (2 : ℤ) ∣ coeff n (A + B) := by
    rw [map_add, B, cf]
    by_cases h2 : 2 ∣ n
    · obtain ⟨j, rfl⟩ := h2
      rw [pow_mul]; norm_num
      exact ⟨coeff (2 * j) A, by ring⟩
    · have hodd : n = 2 * (n / 2) + 1 := by omega
      rw [hodd, pow_add, pow_mul]
      norm_num
  exact (Int.mul_ediv_cancel' hdvd).symm

def invB : S := ((uB.unit⁻¹ : Sˣ) : S)
def invA : S := ((uA.unit⁻¹ : Sˣ) : S)

lemma invB_mul : invB * B = 1 := uB.val_inv_mul
lemma B_mul_invB : B * invB = 1 := uB.mul_val_inv
lemma invA_mul : invA * A = 1 := uA.val_inv_mul

def zeta : S := (d1 * d2 * V 2 (A ^ 2)) * invB ^ 4
def xi : S := zeta * (16 * zeta + 1)
def eta : S := 256 * xi
def Rser : S := A ^ 4 * invB ^ 4

lemma Rser_eq : Rser = 1 + 16 * zeta := by
  have h1 : A ^ 4 - B ^ 4 = 16 * (d1 * d2 * V 2 (A ^ 2)) := by
    have hfac : A ^ 4 - B ^ 4 = (A - B) * (A + B) * (A ^ 2 + B ^ 2) := by ring
    rw [hfac, A_sub_B_eq, A_add_B_eq, dup_add]
    ring
  have h2 := congrArg (fun x => x * invB ^ 4) h1
  have hB4 : B ^ 4 * invB ^ 4 = 1 := by rw [← mul_pow, B_mul_invB, one_pow]
  unfold Rser zeta
  linear_combination h2 + hB4

lemma U8_eq_zeta : U 8 genB43 = 1 + 32 * zeta := by
  have h := congrArg (fun x => x * invB ^ 4) U8_genB43
  have hB4 : B ^ 4 * invB ^ 4 = 1 := by rw [← mul_pow, B_mul_invB, one_pow]
  have hR : A ^ 4 * invB ^ 4 = 1 + 16 * zeta := Rser_eq
  linear_combination h - U 8 genB43 * hB4 + 2 * hR - hB4

lemma fl_invB : fl invB = invA := by
  have h : fl invB * A = 1 := by
    have := congrArg fl invB_mul
    rw [map_mul, map_one, show fl B = A from flip_flip A] at this
    exact this
  calc
    fl invB = fl invB * (A * invA) := by rw [mul_comm A invA, invA_mul, mul_one]
    _ = (fl invB * A) * invA := by ring
    _ = invA := by rw [h, one_mul]

lemma Rser_mul_fl : Rser * fl Rser = 1 := by
  rw [Rser, map_mul, map_pow, map_pow, show fl A = B from rfl, fl_invB]
  calc
    A ^ 4 * invB ^ 4 * (B ^ 4 * invA ^ 4)
      = (invA * A) ^ 4 * (invB * B) ^ 4 := by ring
    _ = 1 := by rw [invA_mul, invB_mul]; ring

lemma Rser_add_fl : Rser + fl Rser = 2 + 256 * V 2 xi := by
  have hAB4 : A ^ 4 * B ^ 4 = V 2 (B ^ 8) := by
    have := congrArg (fun x => x ^ 4) dup_mul
    rw [← vpw, ← pow_mul, mul_pow] at this
    exact this
  have hA4B4 : A ^ 4 + B ^ 4 = 4 * V 2 (A ^ 4) - 2 * V 2 (B ^ 4) := by
    have hsq : (A ^ 2 + B ^ 2) ^ 2 = 4 * V 2 (A ^ 4) := by
      rw [dup_add, mul_pow, ← vpw, ← pow_mul]; norm_num
    have hmul : (A * B) ^ 2 = V 2 (B ^ 4) := by
      rw [dup_mul, ← vpw, ← pow_mul]
    linear_combination hsq - 2 * hmul
  have hnum : A ^ 8 + B ^ 8 = 16 * V 2 (A ^ 8) - 16 * V 2 (A ^ 4 * B ^ 4) + 2 * V 2 (B ^ 8) := by
    have h1 : A ^ 8 + B ^ 8 = (A ^ 4 + B ^ 4) ^ 2 - 2 * (A ^ 4 * B ^ 4) := by ring
    conv_lhs => rw [h1, hA4B4, hAB4]
    have hv1 : V 2 (A ^ 4) ^ 2 = V 2 (A ^ 8) := by rw [← vpw, ← pow_mul]
    have hv2 : V 2 (B ^ 4) ^ 2 = V 2 (B ^ 8) := by rw [← vpw, ← pow_mul]
    have hv3 : V 2 (A ^ 4) * V 2 (B ^ 4) = V 2 (A ^ 4 * B ^ 4) := (vpr 2 (by decide) _ _).symm
    linear_combination 16 * hv1 - 16 * hv3 + 4 * hv2
  have hLHS : (Rser + fl Rser) * V 2 (B ^ 8) = A ^ 8 + B ^ 8 := by
    rw [← hAB4, Rser, map_mul, map_pow, map_pow, show fl A = B from rfl, fl_invB]
    have hA : invA ^ 4 * A ^ 4 = 1 := by rw [← mul_pow, invA_mul, one_pow]
    have hB : invB ^ 4 * B ^ 4 = 1 := by rw [← mul_pow, invB_mul, one_pow]
    linear_combination A ^ 8 * hB + B ^ 8 * hA
  have hRHS : (2 + 256 * V 2 xi) * V 2 (B ^ 8) =
      16 * V 2 (A ^ 8) - 16 * V 2 (A ^ 4 * B ^ 4) + 2 * V 2 (B ^ 8) := by
    have hxi : 16 * xi = Rser * (Rser - 1) := by
      rw [xi, Rser_eq]; ring
    have hxiB : 16 * xi * B ^ 8 = A ^ 8 - A ^ 4 * B ^ 4 := by
      rw [hxi, Rser]
      have hB4 : invB ^ 4 * B ^ 4 = 1 := by rw [← mul_pow, invB_mul, one_pow]
      have hB8 : (invB ^ 4) ^ 2 * B ^ 8 = 1 := by
        calc
          (invB ^ 4) ^ 2 * B ^ 8 = (invB * B) ^ 8 := by ring
          _ = 1 := by rw [invB_mul, one_pow]
      linear_combination A ^ 8 * hB8 - A ^ 4 * B ^ 4 * hB4
    have hV := congrArg (V 2) hxiB
    rw [vpr, vpr, V_ofNat, vs] at hV
    linear_combination 16 * hV
  have hu : IsUnit (V 2 (B ^ 8)) := isUnit_iff_constantCoeff.mpr (by simp [cB])
  apply hu.mul_right_cancel
  rw [hLHS, hRHS, hnum]

lemma zeta_add_fl : zeta + fl zeta = 16 * V 2 xi := by
  have h := Rser_add_fl
  rw [Rser_eq, map_add, map_one, map_mul, map_ofNat] at h
  apply nat_cancel (by decide : (16 : ℕ) ≠ 0)
  linear_combination h

lemma zeta_mul_fl : zeta * fl zeta = -V 2 xi := by
  have h1 : (Rser - 1) * (fl Rser - 1) = 2 - (Rser + fl Rser) := by
    linear_combination Rser_mul_fl
  rw [Rser_add_fl, Rser_eq, map_add, map_one, map_mul, map_ofNat] at h1
  apply nat_cancel (by decide : (256 : ℕ) ≠ 0)
  linear_combination h1

lemma U2_zeta : U 2 zeta = 8 * xi := by
  have h := te zeta
  rw [zeta_add_fl] at h
  have h2 := two_cancel (show 2 * V 2 (U 2 zeta) = 2 * (8 * V 2 xi) by linear_combination h)
  have h3 := congrArg (U 2) h2
  rw [U_V, U_ofNat_mul, U_V] at h3
  exact h3

lemma U16_genB43 : U 16 genB43 = 1 + eta := by
  have h := congrArg (U 2) U8_eq_zeta
  rw [U_U, U_add, U_one 2 (by decide), U_ofNat_mul, U2_zeta] at h
  rw [eta]
  linear_combination h

lemma xi_add_fl : xi + fl xi = 48 * V 2 xi + 4096 * V 2 xi ^ 2 := by
  have h : xi + fl xi = 16 * ((zeta + fl zeta) ^ 2 - 2 * (zeta * fl zeta)) + (zeta + fl zeta) := by
    rw [xi, map_mul, map_add, map_mul, map_ofNat, map_one]; ring
  rw [h, zeta_add_fl, zeta_mul_fl]
  ring

lemma xi_mul_fl : xi * fl xi = -V 2 xi := by
  have h : xi * fl xi = (zeta * fl zeta) * (256 * (zeta * fl zeta) + 16 * (zeta + fl zeta) + 1) := by
    rw [xi, map_mul, map_add, map_mul, map_ofNat, map_one]; ring
  rw [h, zeta_add_fl, zeta_mul_fl]
  ring

lemma eta_add_fl : eta + fl eta = 48 * V 2 eta + 16 * V 2 eta ^ 2 := by
  have hv : V 2 eta = 256 * V 2 xi := by rw [eta, vpr, V_ofNat]
  have hf : fl eta = 256 * fl xi := by rw [eta, map_mul, map_ofNat]
  rw [hf, hv, eta]
  linear_combination 256 * xi_add_fl

lemma eta_mul_fl : eta * fl eta = -256 * V 2 eta := by
  have hv : V 2 eta = 256 * V 2 xi := by rw [eta, vpr, V_ofNat]
  have hf : fl eta = 256 * fl xi := by rw [eta, map_mul, map_ofNat]
  rw [hf, hv, eta]
  linear_combination 65536 * xi_mul_fl

lemma U2_eta : U 2 eta = 24 * eta + 8 * eta ^ 2 := by
  have h := te eta
  rw [eta_add_fl] at h
  have h2 := two_cancel (show 2 * V 2 (U 2 eta) = 2 * V 2 (24 * eta + 8 * eta ^ 2) by
    rw [va2, vpr, vpr, vpw, V_ofNat, V_ofNat]; linear_combination h)
  have h3 := congrArg (U 2) h2
  simpa only [U_V] using h3

lemma U2_eta_pow_succ_succ (j : ℕ) :
    U 2 (eta ^ (j + 2)) =
      (48 * eta + 16 * eta ^ 2) * U 2 (eta ^ (j + 1)) + 256 * eta * U 2 (eta ^ j) := by
  have hid : eta ^ (j + 2) + fl (eta ^ (j + 2)) =
      (eta + fl eta) * (eta ^ (j + 1) + fl (eta ^ (j + 1))) -
      (eta * fl eta) * (eta ^ j + fl (eta ^ j)) := by
    simp only [map_pow]; ring
  rw [eta_add_fl, eta_mul_fl, ← te, ← te, ← te] at hid
  have h2 : 2 * V 2 (U 2 (eta ^ (j + 2))) =
      2 * V 2 ((48 * eta + 16 * eta ^ 2) * U 2 (eta ^ (j + 1)) + 256 * eta * U 2 (eta ^ j)) := by
    rw [va2, vpr, va2, vpr, vpr, vpw, vpr, vpr, V_ofNat 2 48, V_ofNat 2 16, V_ofNat 2 256]
    linear_combination hid
  have h3 := congrArg (U 2) (two_cancel h2)
  simpa only [U_V] using h3

/-! Section 5: Polynomial operator and 2-adic contraction -/

abbrev PZ := Polynomial ℤ
abbrev PX : PZ := Polynomial.X

def Q : ℕ → PZ
  | 0 => PX * (2 + PX * (3 + PX) ^ 2)
  | 1 => 16 * PX * (3 + PX) * (PX * (2 + PX * (3 + PX) ^ 2)) + 16 * PX * (3 * PX + PX ^ 2)
  | j + 2 => 16 * PX * (3 + PX) * Q (j + 1) + 256 * PX * Q j

lemma Q_coeff_zero (j : ℕ) : (Q j).coeff 0 = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      simp [Q, Polynomial.mul_coeff_zero]
    | 1 =>
      simp [Q, Polynomial.mul_coeff_zero]
    | j + 2 =>
      simp only [Q, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
        mul_zero, zero_mul, add_zero]

lemma aeval_C_eq (z : ℤ) : Polynomial.aeval eta (Polynomial.C z) = C z := by
  rw [Polynomial.aeval_C]
  exact PowerSeries.algebraMap_apply

lemma U2_eta_pow_ge2 (j : ℕ) :
    U 2 (eta ^ (j + 2)) = 128 * Polynomial.aeval eta (Q j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      rw [U2_eta_pow_succ_succ 0, pow_zero, pow_one, U_one 2 (by decide), U2_eta]
      simp only [Q, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
      ring
    | 1 =>
      rw [U2_eta_pow_succ_succ 1, ih 0 (by omega), pow_one, U2_eta]
      simp only [Q, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
      ring
    | j + 2 =>
      rw [U2_eta_pow_succ_succ (j + 2), ih (j + 1) (by omega), ih j (by omega)]
      simp only [Q, map_add, map_mul, map_ofNat, Polynomial.aeval_X]
      ring

def Rop (h : PZ) : PZ := ∑ j ∈ h.support, Polynomial.C (h.coeff j) * Q j

lemma Rop_eq_sum_range (h : PZ) (N : ℕ) (hN : h.natDegree < N) :
    Rop h = ∑ j ∈ range N, Polynomial.C (h.coeff j) * Q j := by
  unfold Rop
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj) hN
  · intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_mul]

lemma Rop_add (h1 h2 : PZ) : Rop (h1 + h2) = Rop h1 + Rop h2 := by
  let N := max h1.natDegree h2.natDegree + 1
  have h1N : h1.natDegree < N := by omega
  have h2N : h2.natDegree < N := by omega
  have h12N : (h1 + h2).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_add_le h1 h2) (by omega)
  rw [Rop_eq_sum_range _ N h12N, Rop_eq_sum_range _ N h1N, Rop_eq_sum_range _ N h2N,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_add, map_add, add_mul]

lemma Rop_sub (h1 h2 : PZ) : Rop (h1 - h2) = Rop h1 - Rop h2 := by
  have h := Rop_add (h1 - h2) h2
  rw [sub_add_cancel] at h
  linear_combination -h

lemma Rop_C_mul (c : ℤ) (h : PZ) : Rop (Polynomial.C c * h) = Polynomial.C c * Rop h := by
  let N := h.natDegree + 1
  have hN : h.natDegree < N := by omega
  have hcN : (Polynomial.C c * h).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le c h) hN
  rw [Rop_eq_sum_range _ N hcN, Rop_eq_sum_range _ N hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul, mul_assoc]

lemma Rop_coeff_zero (h : PZ) : (Rop h).coeff 0 = 0 := by
  unfold Rop
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Q_coeff_zero, mul_zero]

lemma U2_eta2_aeval (h : PZ) :
    U 2 (eta ^ 2 * Polynomial.aeval eta h) = 128 * Polynomial.aeval eta (Rop h) := by
  have haeval : Polynomial.aeval eta h = ∑ j ∈ h.support, C (h.coeff j) * eta ^ j := by
    conv_lhs => rw [h.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aeval_C_eq, Polynomial.aeval_X]
  rw [haeval, Finset.mul_sum, U_sum]
  unfold Rop
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : eta ^ 2 * (C (h.coeff j) * eta ^ j) = C (h.coeff j) * eta ^ (j + 2) := by
    rw [pow_add]; ring
  rw [hterm, U_C_mul, U2_eta_pow_ge2, map_mul, aeval_C_eq]
  ring

def alpha (h : PZ) : ℤ := (Rop h).coeff 1
def beta (h : PZ) : PZ := (Rop h).divX.divX

lemma Rop_decomp (h : PZ) : Rop h = Polynomial.C (alpha h) * PX + PX ^ 2 * beta h := by
  ext n
  match n with
  | 0 =>
    simp [Rop_coeff_zero, Polynomial.mul_coeff_zero]
  | 1 =>
    simp [alpha, pow_two, mul_assoc, Polynomial.coeff_X_mul]
  | n + 2 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_divX, beta]
    simp

lemma alpha_add (h1 h2 : PZ) : alpha (h1 + h2) = alpha h1 + alpha h2 := by
  simp only [alpha, Rop_add, Polynomial.coeff_add]

lemma alpha_sub (h1 h2 : PZ) : alpha (h1 - h2) = alpha h1 - alpha h2 := by
  simp only [alpha, Rop_sub, Polynomial.coeff_sub]

lemma alpha_C_mul (c : ℤ) (h : PZ) : alpha (Polynomial.C c * h) = c * alpha h := by
  simp only [alpha, Rop_C_mul, Polynomial.coeff_C_mul]

lemma beta_add (h1 h2 : PZ) : beta (h1 + h2) = beta h1 + beta h2 := by
  ext n; simp only [beta, Rop_add, Polynomial.coeff_add, Polynomial.coeff_divX]

lemma beta_sub (h1 h2 : PZ) : beta (h1 - h2) = beta h1 - beta h2 := by
  ext n; simp only [beta, Rop_sub, Polynomial.coeff_sub, Polynomial.coeff_divX]

lemma beta_C_mul (c : ℤ) (h : PZ) : beta (Polynomial.C c * h) = Polynomial.C c * beta h := by
  ext n; simp only [beta, Rop_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_divX]

def ph : ℕ → ℤ × PZ
  | 0 => (1, 0)
  | m + 1 => (3 * (ph m).1 + 16 * alpha (ph m).2, Polynomial.C (ph m).1 + 16 * beta (ph m).2)

abbrev pval (m : ℕ) : ℤ := (ph m).1
abbrev hval (m : ℕ) : PZ := (ph m).2

lemma pval_zero : pval 0 = 1 := rfl
lemma hval_zero : hval 0 = 0 := rfl
lemma pval_succ (m : ℕ) : pval (m + 1) = 3 * pval m + 16 * alpha (hval m) := rfl
lemma hval_succ (m : ℕ) : hval (m + 1) = Polynomial.C (pval m) + 16 * beta (hval m) := rfl

lemma pval_odd (m : ℕ) : pval m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pval_succ]; omega

lemma U_pow_genB43 (m : ℕ) :
    U (2 ^ (m + 4)) genB43 =
      1 + (8 : S) ^ m * (C (pval m) * eta + eta ^ 2 * Polynomial.aeval eta (hval m)) := by
  induction m with
  | zero =>
    simpa [pval_zero, hval_zero] using U16_genB43
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 4) = 2 ^ (m + 4) * 2 := by ring
    rw [hpow, ← U_U, ih, U_add, U_one 2 (by decide),
      show (8 : S) ^ m = ((8 ^ m : ℕ) : S) by push_cast; rfl,
      U_nat_mul, U_add, U_C_mul, U2_eta, U2_eta2_aeval, Rop_decomp (hval m)]
    simp only [map_add, map_mul, map_pow, aeval_C_eq, Polynomial.aeval_X,
      pval_succ, hval_succ, map_ofNat]
    push_cast
    ring

def Dpoly (m : ℕ) : PZ := Polynomial.C (pval m) * hval (m + 1) - Polynomial.C (pval (m + 1)) * hval m

lemma pval_mul_Dpoly_succ (m : ℕ) :
    Polynomial.C (pval m) * Dpoly (m + 1) =
      16 * (Polynomial.C (pval (m + 1)) * beta (Dpoly m) -
            Polynomial.C (alpha (Dpoly m)) * hval (m + 1)) := by
  have halpha : alpha (Dpoly m) = pval m * alpha (hval (m + 1)) - pval (m + 1) * alpha (hval m) := by
    rw [Dpoly, alpha_sub, alpha_C_mul, alpha_C_mul]
  have hbeta : beta (Dpoly m) =
      Polynomial.C (pval m) * beta (hval (m + 1)) - Polynomial.C (pval (m + 1)) * beta (hval m) := by
    rw [Dpoly, beta_sub, beta_C_mul, beta_C_mul]
  have hp1 : Polynomial.C (pval (m + 1)) = 3 * Polynomial.C (pval m) + 16 * Polynomial.C (alpha (hval m)) := by
    rw [pval_succ, map_add, map_mul, map_mul, map_ofNat, map_ofNat]
  have hp2 : Polynomial.C (pval (m + 2)) =
      3 * Polynomial.C (pval (m + 1)) + 16 * Polynomial.C (alpha (hval (m + 1))) := by
    rw [pval_succ, map_add, map_mul, map_mul, map_ofNat, map_ofNat]
  have hh1 : hval (m + 1) = Polynomial.C (pval m) + 16 * beta (hval m) := hval_succ m
  have hh2 : hval (m + 2) = Polynomial.C (pval (m + 1)) + 16 * beta (hval (m + 1)) := hval_succ (m + 1)
  have hCalpha : Polynomial.C (alpha (Dpoly m)) =
      Polynomial.C (pval m) * Polynomial.C (alpha (hval (m + 1))) -
      Polynomial.C (pval (m + 1)) * Polynomial.C (alpha (hval m)) := by
    rw [halpha, map_sub, map_mul, map_mul]
  rw [Dpoly, hbeta, hCalpha]
  linear_combination
    Polynomial.C (pval m) * Polynomial.C (pval (m + 1)) * hh2
    - Polynomial.C (pval (m + 1)) * Polynomial.C (pval (m + 1)) * hh1
    - Polynomial.C (pval m) * hval (m + 1) * hp2
    + Polynomial.C (pval (m + 1)) * hval (m + 1) * hp1

lemma Dpoly_dvd (m : ℕ) : ∃ E : PZ, Dpoly m = Polynomial.C ((16 : ℤ) ^ m) * E := by
  induction m with
  | zero =>
    refine ⟨Dpoly 0, by simp⟩
  | succ m ih =>
    obtain ⟨E, hE⟩ := ih
    have hstep := pval_mul_Dpoly_succ m
    rw [hE, alpha_C_mul, beta_C_mul] at hstep
    let W : PZ := Polynomial.C (pval (m + 1)) * beta E - Polynomial.C (alpha E) * hval (m + 1)
    have hmul : Polynomial.C (pval m) * Dpoly (m + 1) = Polynomial.C ((16 : ℤ) ^ (m + 1)) * W := by
      have h16 : Polynomial.C ((16 : ℤ) ^ (m + 1)) = 16 * Polynomial.C ((16 : ℤ) ^ m) := by
        rw [pow_succ', map_mul, map_ofNat]
      rw [h16]
      dsimp [W]
      rw [map_mul] at hstep
      linear_combination hstep
    have hcoeff : ∀ d : ℕ, (16 : ℤ) ^ (m + 1) ∣ (Dpoly (m + 1)).coeff d := by
      intro d
      have hc := congrArg (fun P : PZ => P.coeff d) hmul
      simp only [Polynomial.coeff_C_mul] at hc
      have hdvd : (16 : ℤ) ^ (m + 1) ∣ pval m * (Dpoly (m + 1)).coeff d := ⟨W.coeff d, hc⟩
      have hcop : IsCoprime ((16 : ℤ) ^ (m + 1)) (pval m) := by
        have h2 : IsCoprime (2 : ℤ) (pval m) := by
          have hodd := pval_odd m
          refine ⟨-(pval m / 2), 1, ?_⟩
          omega
        have h16 : IsCoprime (16 : ℤ) (pval m) := by
          rw [show (16 : ℤ) = 2 ^ 4 by norm_num]
          exact h2.pow_left
        exact h16.pow_left
      exact hcop.dvd_of_dvd_mul_left hdvd
    -- Build E' from dividing each coefficient by 16^(m+1)
    let E' : PZ := ∑ d ∈ (Dpoly (m + 1)).support,
      Polynomial.C ((Dpoly (m + 1)).coeff d / (16 : ℤ) ^ (m + 1)) * PX ^ d
    refine ⟨E', ?_⟩
    ext d
    rw [Polynomial.coeff_C_mul]
    have hEd : E'.coeff d = (Dpoly (m + 1)).coeff d / (16 : ℤ) ^ (m + 1) := by
      dsimp [E']
      rw [Polynomial.finsetSum_coeff]
      by_cases hmem : d ∈ (Dpoly (m + 1)).support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd
          simp [Ne.symm hbd]
        · intro h; exact absurd hmem h
      · rw [Polynomial.notMem_support_iff.mp hmem, Int.zero_ediv]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbd : b ≠ d := fun h => hmem (h ▸ hb)
        simp [Ne.symm hbd]
    rw [hEd, Int.mul_ediv_cancel' (hcoeff d)]

/-! Section 6: Main theorem -/

theorem main_proof :
    ∀ k : ℕ, 1 ≤ k → ∃ c : ℤ, 0 < c ∧ Int.ModEq 8 c 0 ∧
      ∀ n : ℕ, 1 ≤ n → Int.ModEq (2 ^ (7 * k + 12))
        (overpartitionCount (2 ^ (k + 4) * n) -
          c * overpartitionCount (2 ^ (k + 3) * n)) 0 := by
  intro k hk
  let m : ℕ := k - 1
  have hkm : k = m + 1 := by omega
  have h2odd : IsCoprime (pval m) ((2 : ℤ) ^ (7 * m + 19)) := by
    have h2 : IsCoprime (pval m) (2 : ℤ) := by
      have hodd := pval_odd m
      refine ⟨1, -(pval m / 2), ?_⟩
      omega
    exact h2.pow_right
  obtain ⟨u, v, huv⟩ := h2odd
  let Msmall : ℤ := (2 : ℤ) ^ (7 * m + 16)
  have hMsmall_pos : 0 < Msmall := by positivity
  let r : ℤ := (pval (m + 1) * u) % Msmall + Msmall
  have hr_pos : 0 < r := by
    have hmod : 0 ≤ (pval (m + 1) * u) % Msmall := Int.emod_nonneg _ hMsmall_pos.ne'
    omega
  let c : ℤ := 8 * r
  refine ⟨c, by omega, ?_, ?_⟩
  · change c % 8 = 0 % 8
    dsimp [c]; omega
  · intro n hn
    have hfk := U_pow_genB43 m
    have hfk1 := U_pow_genB43 (m + 1)
    obtain ⟨E, hE⟩ := Dpoly_dvd m
    let fk : S := U (2 ^ (m + 4)) genB43 - 1
    let fk1 : S := U (2 ^ (m + 5)) genB43 - 1
    have hfk_eq : fk = (8 : S) ^ m * (C (pval m) * eta + eta ^ 2 * Polynomial.aeval eta (hval m)) := by
      dsimp [fk]; linear_combination hfk
    have hfk1_eq : fk1 = (8 : S) ^ (m + 1) * (C (pval (m + 1)) * eta + eta ^ 2 * Polynomial.aeval eta (hval (m + 1))) := by
      dsimp [fk1]; linear_combination hfk1
    have hcomb : C (pval m) * fk1 - C (8 * pval (m + 1)) * fk =
        C ((2 : ℤ) ^ (7 * m + 19)) * (xi ^ 2 * Polynomial.aeval eta E) := by
      rw [hfk_eq, hfk1_eq]
      have hD : C (pval m) * Polynomial.aeval eta (hval (m + 1)) -
          C (pval (m + 1)) * Polynomial.aeval eta (hval m) =
          C ((16 : ℤ) ^ m) * Polynomial.aeval eta E := by
        have := congrArg (Polynomial.aeval eta) hE
        simpa only [Dpoly, map_sub, map_mul, aeval_C_eq] using this
      have heta2 : eta ^ 2 = C ((2 : ℤ) ^ 16) * xi ^ 2 := by
        rw [eta, mul_pow, show (256 : S) = C ((2 : ℤ) ^ 8) by
          rw [show ((2 : ℤ) ^ 8) = 256 by norm_num, map_ofNat], ← map_pow, ← pow_mul]
      have hpow : (8 : S) ^ (m + 1) * C ((2 : ℤ) ^ 16) * C ((16 : ℤ) ^ m) =
          C ((2 : ℤ) ^ (7 * m + 19)) := by
        rw [C_ofNat 8, ← map_pow, ← map_mul, ← map_mul]
        apply congrArg (C (R := ℤ))
        have h1 : (8 : ℤ) ^ (m + 1) = (2 : ℤ) ^ (3 * m + 3) := by
          rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul, show 3 * (m + 1) = 3 * m + 3 by ring]
        have h3 : (16 : ℤ) ^ m = (2 : ℤ) ^ (4 * m) := by
          rw [show (16 : ℤ) = 2 ^ 4 by norm_num, ← pow_mul]
        rw [h1, h3, ← pow_add, ← pow_add, show 3 * m + 3 + 16 + 4 * m = 7 * m + 19 by ring]
      rw [map_mul, map_ofNat]
      calc
        C (pval m) * ((8 : S) ^ (m + 1) * (C (pval (m + 1)) * eta + eta ^ 2 * Polynomial.aeval eta (hval (m + 1)))) -
            8 * C (pval (m + 1)) * ((8 : S) ^ m * (C (pval m) * eta + eta ^ 2 * Polynomial.aeval eta (hval m)))
          = (8 : S) ^ (m + 1) * eta ^ 2 *
              (C (pval m) * Polynomial.aeval eta (hval (m + 1)) -
               C (pval (m + 1)) * Polynomial.aeval eta (hval m)) := by
            rw [pow_succ]; ring
        _ = (8 : S) ^ (m + 1) * (C ((2 : ℤ) ^ 16) * xi ^ 2) *
              (C ((16 : ℤ) ^ m) * Polynomial.aeval eta E) := by
            rw [heta2, hD]
        _ = ((8 : S) ^ (m + 1) * C ((2 : ℤ) ^ 16) * C ((16 : ℤ) ^ m)) *
              (xi ^ 2 * Polynomial.aeval eta E) := by ring
        _ = C ((2 : ℤ) ^ (7 * m + 19)) * (xi ^ 2 * Polynomial.aeval eta E) := by
            rw [hpow]
    have hcoeff := congrArg (coeff n) hcomb
    have hn0 : n ≠ 0 := by omega
    have hcfk : coeff n fk = overpartitionCount (2 ^ (k + 3) * n) := by
      dsimp [fk]
      rw [map_sub, cu, coeff_one, if_neg hn0, sub_zero, genB43, coeff_mk,
        show m + 4 = k + 3 by omega]
    have hcfk1 : coeff n fk1 = overpartitionCount (2 ^ (k + 4) * n) := by
      dsimp [fk1]
      rw [map_sub, cu, coeff_one, if_neg hn0, sub_zero, genB43, coeff_mk,
        show m + 5 = k + 4 by omega]
    simp only [map_sub, coeff_C_mul] at hcoeff
    rw [hcfk, hcfk1] at hcoeff
    have hdvd1 : (2 : ℤ) ^ (7 * m + 19) ∣
        pval m * overpartitionCount (2 ^ (k + 4) * n) -
        8 * pval (m + 1) * overpartitionCount (2 ^ (k + 3) * n) :=
      ⟨coeff n (xi ^ 2 * Polynomial.aeval eta E), hcoeff⟩
    have hdvd2 : (2 : ℤ) ^ (7 * m + 19) ∣ (pval m * c - 8 * pval (m + 1)) := by
      have hM : (2 : ℤ) ^ (7 * m + 19) = 8 * Msmall := by
        dsimp [Msmall]
        rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]
        congr 1; omega
      have hrmod : Msmall ∣ (r - pval (m + 1) * u) := by
        dsimp [r]
        have hdiv : Msmall * ((pval (m + 1) * u) / Msmall) + (pval (m + 1) * u) % Msmall =
            pval (m + 1) * u := Int.mul_ediv_add_emod _ _
        exact ⟨1 - (pval (m + 1) * u) / Msmall, by linear_combination hdiv⟩
      have h8r : (2 : ℤ) ^ (7 * m + 19) ∣ (c - 8 * pval (m + 1) * u) := by
        obtain ⟨t, ht⟩ := hrmod
        refine ⟨t, ?_⟩
        rw [hM]; dsimp [c]; linear_combination 8 * ht
      obtain ⟨t, ht⟩ := h8r
      refine ⟨pval m * t - 8 * pval (m + 1) * v, ?_⟩
      linear_combination pval m * ht + 8 * pval (m + 1) * huv
    have hdvd3 : (2 : ℤ) ^ (7 * m + 19) ∣
        pval m * (overpartitionCount (2 ^ (k + 4) * n) - c * overpartitionCount (2 ^ (k + 3) * n)) := by
      obtain ⟨a, ha⟩ := hdvd1
      obtain ⟨b, hb⟩ := hdvd2
      refine ⟨a - b * overpartitionCount (2 ^ (k + 3) * n), ?_⟩
      linear_combination ha - overpartitionCount (2 ^ (k + 3) * n) * hb
    have hcop' : IsCoprime ((2 : ℤ) ^ (7 * m + 19)) (pval m) := ⟨v, u, by linear_combination huv⟩
    have hfinal := hcop'.dvd_of_dvd_mul_left hdvd3
    rw [show 7 * m + 19 = 7 * k + 12 by omega] at hfinal
    exact Int.modEq_zero_iff_dvd.mpr hfinal

end
end OMA.P_arxiv_2503_18574_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18574_c2.main :=
  OMA.P_arxiv_2503_18574_c2.main_proof
