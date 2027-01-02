import OMAStatements.S_mo_445969_c3

namespace OMA.P_mo_445969_c3

/-! Module 1: ZMod 2 helpers and Lucas mod 2 for gammaCoeff -/

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc x = x + (x + y) := by rw [h, add_zero]
    _ = (x + x) + y := by rw [add_assoc]
    _ = y := by rw [zmod2_add_self, zero_add]

lemma finsupp_add_self {α : Type*} (v : α →₀ ZMod 2) : v + v = 0 := by
  ext x; simp [zmod2_add_self]

lemma finsupp_add_cancel_left {α : Type*} (v w : α →₀ ZMod 2) : v + (v + w) = w := by
  rw [← add_assoc, finsupp_add_self, zero_add]

lemma finsupp_add_cancel_right {α : Type*} (v w : α →₀ ZMod 2) : v + w + w = v := by
  rw [add_assoc, finsupp_add_self, add_zero]

lemma support_single_add_eq {α : Type*} [DecidableEq α] {x : α} {c : ZMod 2} {w : α →₀ ZMod 2}
    (hxw : x ∉ w.support) (hc : c ≠ 0) :
    (Finsupp.single x c + w).support = insert x w.support := by
  rw [Finsupp.support_single_add hxw hc, Finset.cons_eq_insert]

noncomputable def liftLin {α β : Type*} (f : α → (β →₀ ZMod 2)) :
    (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) (fun a => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2).smulRight (f a))

lemma liftLin_single {α β : Type*} (f : α → (β →₀ ZMod 2)) (a : α) (c : ZMod 2) :
    liftLin f (Finsupp.single a c) = c • f a := by
  simp [liftLin]

lemma liftLin_single_one {α β : Type*} (f : α → (β →₀ ZMod 2)) (a : α) :
    liftLin f (Finsupp.single a 1) = f a := by
  simp [liftLin]

lemma liftLin_mapDomain {α β γ : Type*} (f : β → (γ →₀ ZMod 2)) (g : α → β) (v : α →₀ ZMod 2) :
    liftLin f (v.mapDomain g) = liftLin (f ∘ g) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single a c => rw [Finsupp.mapDomain_single, liftLin_single, liftLin_single]; rfl

lemma mapDomain_liftLin {α β γ : Type*} (g : β → γ) (f : α → (β →₀ ZMod 2)) (v : α →₀ ZMod 2) :
    (liftLin f v).mapDomain g = liftLin (fun a => (f a).mapDomain g) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.mapDomain_add, map_add, hx, hy]
  | single a c => rw [liftLin_single, liftLin_single, Finsupp.mapDomain_smul]

lemma liftLin_ext_on {α β : Type*} {f g : α → (β →₀ ZMod 2)} {v : α →₀ ZMod 2}
    (h : ∀ a ∈ v.support, f a = g a) : liftLin f v = liftLin g v := by
  classical
  induction v using Finsupp.induction with
  | zero => simp
  | single_add a c w haw hc ih =>
    have hsupp := support_single_add_eq haw hc
    rw [map_add, map_add, liftLin_single, liftLin_single,
      h a (by rw [hsupp]; exact Finset.mem_insert_self _ _),
      ih (fun x hx => h x (by rw [hsupp]; exact Finset.mem_insert_of_mem hx))]

lemma liftLin_zero_fn {α β : Type*} (v : α →₀ ZMod 2) :
    liftLin (fun _ : α => (0 : β →₀ ZMod 2)) v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single a c => rw [liftLin_single, smul_zero]

lemma liftLin_eq_zero_on {α β : Type*} {f : α → (β →₀ ZMod 2)} {v : α →₀ ZMod 2}
    (h : ∀ a ∈ v.support, f a = 0) : liftLin f v = 0 := by
  rw [liftLin_ext_on (g := fun _ => 0) h, liftLin_zero_fn]

lemma liftLin_eq_mapDomain {α β : Type*} {f : α → (β →₀ ZMod 2)} {g : α → β}
    (h : ∀ a, f a = Finsupp.single (g a) 1) (v : α →₀ ZMod 2) :
    liftLin f v = v.mapDomain g := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.mapDomain_add, hx, hy]
  | single a c => rw [liftLin_single, h, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma liftLin_eq_smul_mapDomain {α β : Type*} {f : α → (β →₀ ZMod 2)} {g : α → β} {r : ZMod 2}
    (h : ∀ a, f a = Finsupp.single (g a) r) (v : α →₀ ZMod 2) :
    liftLin f v = r • v.mapDomain g := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.mapDomain_add, smul_add, hx, hy]
  | single a c =>
    rw [liftLin_single, h, Finsupp.mapDomain_single, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, mul_comm]

lemma liftLin_id_of_single {α : Type*} {f : α → (α →₀ ZMod 2)}
    (h : ∀ a, f a = Finsupp.single a 1) (v : α →₀ ZMod 2) :
    liftLin f v = v := by
  rw [liftLin_eq_mapDomain (g := id) h v, Finsupp.mapDomain_id]

lemma support_liftLin_subset {α β : Type*} {f : α → (β →₀ ZMod 2)} {v : α →₀ ZMod 2}
    {P : β → Prop} (h : ∀ a ∈ v.support, ∀ b ∈ (f a).support, P b) :
    ∀ b ∈ (liftLin f v).support, P b := by
  intro b hb
  by_contra hP
  have h0 : (liftLin f v) b = 0 := by
    simp only [liftLin, Finsupp.lsum_apply, Finsupp.sum_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro a ha
    have hfab : (f a) b = 0 := by
      by_contra hne
      exact hP (h a ha b (Finsupp.mem_support_iff.mpr hne))
    dsimp only
    rw [hfab, mul_zero]
  exact (Finsupp.mem_support_iff.mp hb) h0

/-- Divided-power structure constant over ZMod 2: C(a + b, a) mod 2. -/
def gammaCoeff (a b : ℕ) : ZMod 2 :=
  ((a + b).choose a : ZMod 2)

lemma gammaCoeff_zero_left (b : ℕ) : gammaCoeff 0 b = 1 := by simp [gammaCoeff]
lemma gammaCoeff_zero_right (a : ℕ) : gammaCoeff a 0 = 1 := by simp [gammaCoeff]

lemma gammaCoeff_comm (a b : ℕ) : gammaCoeff a b = gammaCoeff b a := by
  simp only [gammaCoeff, add_comm a b, Nat.choose_symm_add]

lemma gammaCoeff_assoc (a b c : ℕ) :
    gammaCoeff a b * gammaCoeff (a + b) c = gammaCoeff b c * gammaCoeff a (b + c) := by
  simp only [gammaCoeff]
  norm_cast
  have h := Nat.choose_mul (n := a + b + c) (k := a + b) (s := a) (by omega)
  have hsub1 : a + b + c - a = b + c := by omega
  have hsub2 : a + b - a = b := by omega
  rw [hsub1, hsub2] at h
  rw [← add_assoc a b c, mul_comm ((a + b).choose a), h, mul_comm ((a + b + c).choose a)]

lemma gammaCoeff_one_one : gammaCoeff 1 1 = 0 := by decide

lemma choose_add_succ_eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a + b).choose a : ZMod 2) = (((a - 1) + b).choose (a - 1) : ZMod 2) +
      ((a + (b - 1)).choose a : ZMod 2) := by
  have heq1 : a + b = (a + b - 1) + 1 := by omega
  have heq2 : a = (a - 1) + 1 := by omega
  have heq3 : a - 1 + b = a + b - 1 := by omega
  have heq4 : a + (b - 1) = a + b - 1 := by omega
  rw [heq3, heq4]
  conv_lhs => rw [heq1, heq2, Nat.choose_succ_succ]
  rw [Nat.succ_eq_add_one, ← heq2]
  push_cast; rfl

lemma gammaCoeff_lucas_aux : ∀ n a b : ℕ, a + b = n →
    gammaCoeff a b = gammaCoeff (a % 2) (b % 2) * gammaCoeff (a / 2) (b / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp [gammaCoeff]
    by_cases hb : b = 0
    · subst hb; simp [gammaCoeff]
    have hpas : gammaCoeff a b = gammaCoeff (a - 1) b + gammaCoeff a (b - 1) :=
      choose_add_succ_eq a b (by omega) (by omega)
    rw [hpas]
    have ih1 := ih ((a - 1) + b) (by omega) (a - 1) b rfl
    have ih2 := ih (a + (b - 1)) (by omega) a (b - 1) rfl
    rw [ih1, ih2]
    rcases Nat.even_or_odd' a with ⟨u, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨v, rfl | rfl⟩
    · have hm1 : (2 * u - 1) % 2 = 1 := by omega
      have hd1 : (2 * u - 1) / 2 = u - 1 := by omega
      have hm2 : (2 * v - 1) % 2 = 1 := by omega
      have hd2 : (2 * v - 1) / 2 = v - 1 := by omega
      have hm3 : (2 * u) % 2 = 0 := by omega
      have hd3 : (2 * u) / 2 = u := by omega
      have hm4 : (2 * v) % 2 = 0 := by omega
      have hd4 : (2 * v) / 2 = v := by omega
      rw [hm1, hd1, hm2, hd2, hm3, hd3, hm4, hd4]
      simp only [gammaCoeff_zero_left, gammaCoeff_zero_right, one_mul]
      exact (choose_add_succ_eq u v (by omega) (by omega)).symm
    · have hm1 : (2 * u - 1) % 2 = 1 := by omega
      have hm2 : (2 * v + 1) % 2 = 1 := by omega
      have hm3 : (2 * u) % 2 = 0 := by omega
      have hm4 : (2 * v + 1 - 1) % 2 = 0 := by omega
      have hd3 : (2 * u) / 2 = u := by omega
      have hd4 : (2 * v + 1 - 1) / 2 = v := by omega
      have hd2 : (2 * v + 1) / 2 = v := by omega
      rw [hm1, hm2, hm3, hm4, hd3, hd4, hd2]
      simp [gammaCoeff_one_one, gammaCoeff_zero_left]
    · have hm1 : (2 * u + 1) % 2 = 1 := by omega
      have hm2 : (2 * v - 1) % 2 = 1 := by omega
      have hm3 : (2 * u + 1 - 1) % 2 = 0 := by omega
      have hm4 : (2 * v) % 2 = 0 := by omega
      have hd1 : (2 * u + 1) / 2 = u := by omega
      have hd3 : (2 * u + 1 - 1) / 2 = u := by omega
      have hd4 : (2 * v) / 2 = v := by omega
      rw [hm1, hm2, hm3, hm4, hd1, hd3, hd4]
      simp [gammaCoeff_one_one, gammaCoeff_zero_left, gammaCoeff_zero_right]
    · have hm1 : (2 * u + 1) % 2 = 1 := by omega
      have hm2 : (2 * v + 1) % 2 = 1 := by omega
      have hm3 : (2 * u + 1 - 1) % 2 = 0 := by omega
      have hm4 : (2 * v + 1 - 1) % 2 = 0 := by omega
      have hd1 : (2 * u + 1) / 2 = u := by omega
      have hd2 : (2 * v + 1) / 2 = v := by omega
      have hd3 : (2 * u + 1 - 1) / 2 = u := by omega
      have hd4 : (2 * v + 1 - 1) / 2 = v := by omega
      rw [hm1, hm2, hm3, hm4, hd1, hd2, hd3, hd4]
      simp [gammaCoeff_one_one, gammaCoeff_zero_left, gammaCoeff_zero_right, zmod2_add_self]

lemma gammaCoeff_lucas (a b : ℕ) :
    gammaCoeff a b = gammaCoeff (a % 2) (b % 2) * gammaCoeff (a / 2) (b / 2) :=
  gammaCoeff_lucas_aux (a + b) a b rfl

lemma gammaCoeff_odd_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) : gammaCoeff a b = 0 := by
  rw [gammaCoeff_lucas, ha, hb, gammaCoeff_one_one, zero_mul]

lemma gammaCoeff_even_left {a b : ℕ} (ha : a % 2 = 0) :
    gammaCoeff a b = gammaCoeff (a / 2) (b / 2) := by
  rw [gammaCoeff_lucas, ha, gammaCoeff_zero_left, one_mul]

lemma gammaCoeff_even_right {a b : ℕ} (hb : b % 2 = 0) :
    gammaCoeff a b = gammaCoeff (a / 2) (b / 2) := by
  rw [gammaCoeff_lucas, hb, gammaCoeff_zero_right, one_mul]

lemma gammaCoeff_two_mul (a b : ℕ) : gammaCoeff (2 * a) (2 * b) = gammaCoeff a b := by
  rw [gammaCoeff_even_left (by omega)]; simp

lemma gammaCoeff_one_of_even {b : ℕ} (hb : b % 2 = 0) : gammaCoeff 1 b = 1 := by
  rw [gammaCoeff_even_right hb]; simp [gammaCoeff_zero_left]

lemma gammaCoeff_of_even_one {a : ℕ} (ha : a % 2 = 0) : gammaCoeff a 1 = 1 := by
  rw [gammaCoeff_comm]; exact gammaCoeff_one_of_even ha

lemma gammaCoeff_pow2_eq_zero {r a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2 ^ r) :
    gammaCoeff a b = 0 := by
  induction r generalizing a b with
  | zero => omega
  | succ r ih =>
    by_cases ha1 : a % 2 = 1
    · have hb1 : b % 2 = 1 := by
        have : (a + b) % 2 = 0 := by rw [hab, pow_succ]; omega
        omega
      exact gammaCoeff_odd_odd ha1 hb1
    · have ha0 : a % 2 = 0 := by omega
      have hb0 : b % 2 = 0 := by
        have : (a + b) % 2 = 0 := by rw [hab, pow_succ]; omega
        omega
      rw [gammaCoeff_even_left ha0]
      exact ih (by omega) (by omega) (by rw [pow_succ] at hab; omega)

/-! Module 3: Bar complex, Acyclic Resolution E(R), Split complex, and Homotopy -/

abbrev BarVec := List ℕ →₀ ZMod 2
abbrev ResVec := (ℕ × List ℕ) →₀ ZMod 2
abbrev SplitBasis := Bool × ℕ × ℕ × List ℕ
abbrev SplitVec := SplitBasis →₀ ZMod 2
abbrev InnerBasis := ℕ × ℕ × List ℕ
abbrev InnerVec := InnerBasis →₀ ZMod 2
abbrev SplitBarBasis := ℕ × List ℕ
abbrev SplitBarVec := SplitBarBasis →₀ ZMod 2

def IsPosList (l : List ℕ) : Prop := ∀ x ∈ l, 0 < x

lemma isPosList_nil : IsPosList [] := fun _ h => by cases h
lemma isPosList_cons {a : ℕ} {t : List ℕ} : IsPosList (a :: t) ↔ 0 < a ∧ IsPosList t := by
  simp [IsPosList]

lemma isPosList_replicate_one (p : ℕ) : IsPosList (List.replicate p 1) := by
  intro x hx; rw [List.mem_replicate] at hx; omega

lemma isPosList_map_two_mul {r : List ℕ} (hr : IsPosList r) : IsPosList (r.map (2 * ·)) := by
  intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hr y hy; omega

lemma sum_map_two_mul (r : List ℕ) : (r.map (2 * ·)).sum = 2 * r.sum := by
  induction r with
  | nil => simp
  | cons c t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

lemma map_div_two_two_mul (r : List ℕ) : (r.map (2 * ·)).map (· / 2) = r := by
  induction r with
  | nil => rfl
  | cons c t ih => simp [ih]

lemma map_two_mul_div_two {l : List ℕ} (hl : ∀ x ∈ l, x % 2 = 0) :
    (l.map (· / 2)).map (2 * ·) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hl a (by simp)
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih (fun x hx => hl x (by simp [hx]))⟩

noncomputable def dBarList : List ℕ → BarVec
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
    Finsupp.single ((a + b) :: t) (gammaCoeff a b) +
    (dBarList (b :: t)).mapDomain (a :: ·)

noncomputable def dBar : BarVec →ₗ[ZMod 2] BarVec := liftLin dBarList

lemma dBar_single (l : List ℕ) (c : ZMod 2) : dBar (Finsupp.single l c) = c • dBarList l :=
  liftLin_single _ _ _
lemma dBar_single_one (l : List ℕ) : dBar (Finsupp.single l 1) = dBarList l :=
  liftLin_single_one _ _

noncomputable def mergeHead (a : ℕ) : BarVec →ₗ[ZMod 2] BarVec :=
  liftLin fun l => match l with
    | [] => 0
    | b :: t => Finsupp.single ((a + b) :: t) (gammaCoeff a b)

lemma mergeHead_single (a : ℕ) (l : List ℕ) (c : ZMod 2) :
    mergeHead a (Finsupp.single l c) = c • match l with
      | [] => 0
      | b :: t => Finsupp.single ((a + b) :: t) (gammaCoeff a b) :=
  liftLin_single _ _ _

lemma dBar_mapDomain_cons (a : ℕ) (v : BarVec) :
    dBar (v.mapDomain (a :: ·)) = mergeHead a v + (dBar v).mapDomain (a :: ·) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapDomain_add, map_add, map_add, map_add, Finsupp.mapDomain_add, hx, hy]; abel
  | single l c =>
    rw [Finsupp.mapDomain_single, dBar_single, mergeHead_single, dBar_single, Finsupp.mapDomain_smul]
    cases l with
    | nil => simp [dBarList]
    | cons b t => simp [dBarList, smul_add]

lemma mergeHead_mapDomain_cons (a b : ℕ) (v : BarVec) :
    mergeHead a (v.mapDomain (b :: ·)) = gammaCoeff a b • v.mapDomain ((a + b) :: ·) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_add, smul_add, hx, hy]
  | single l c =>
    rw [Finsupp.mapDomain_single, mergeHead_single, Finsupp.mapDomain_single]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_comm]

lemma dBar_dBarList (l : List ℕ) : dBar (dBarList l) = 0 := by
  induction l with
  | nil => simp [dBarList]
  | cons a t ih =>
    cases t with
    | nil => simp [dBarList]
    | cons b t' =>
      rw [dBarList, map_add, dBar_mapDomain_cons, ih, Finsupp.mapDomain_zero, add_zero, dBar_single]
      cases t' with
      | nil => simp [dBarList]
      | cons c t'' =>
        rw [dBarList, dBarList, map_add, mergeHead_mapDomain_cons, mergeHead_single]
        rw [smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
        rw [gammaCoeff_assoc a b c, add_assoc a b c]
        exact finsupp_add_self _

lemma dBar_comp_dBar (v : BarVec) : dBar (dBar v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single l c => rw [dBar_single, map_smul, dBar_dBarList, smul_zero]

lemma dBarList_support_props {l : List ℕ} (hl : IsPosList l) :
    ∀ l' ∈ (dBarList l).support, IsPosList l' ∧ l'.length + 1 = l.length ∧ l'.sum = l.sum := by
  induction l with
  | nil => intro l' h; simp [dBarList] at h
  | cons a t ih =>
    cases t with
    | nil => intro l' h; simp [dBarList] at h
    | cons b t' =>
      intro l' hl'
      rw [dBarList] at hl'
      rcases Finset.mem_union.mp (Finsupp.support_add hl') with h1 | h2
      · have heq : l' = (a + b) :: t' := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        subst heq
        simp only [isPosList_cons] at hl ⊢
        refine ⟨⟨by omega, hl.2.2⟩, by simp, by simp; omega⟩
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨m, hm, rfl⟩
        have ih' := ih (isPosList_cons.mp hl).2 m hm
        simp only [List.length_cons, List.sum_cons] at ih' ⊢
        exact ⟨isPosList_cons.mpr ⟨(isPosList_cons.mp hl).1, ih'.1⟩, by omega, by omega⟩

lemma dBarList_map_two_mul (r : List ℕ) :
    dBarList (r.map (2 * ·)) = (dBarList r).mapDomain (List.map (2 * ·)) := by
  induction r with
  | nil => simp [dBarList]
  | cons a t ih =>
    cases t with
    | nil => simp [dBarList]
    | cons b t' =>
      simp only [List.map_cons, dBarList, gammaCoeff_two_mul, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single]
      have hcons : (2 * b) :: t'.map (2 * ·) = (b :: t').map (2 * ·) := rfl
      rw [hcons, ih, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      have hsum : 2 * a + 2 * b = 2 * (a + b) := by omega
      rw [hsum]; rfl

/-! Acyclic bar resolution E(R) = R ⊗ B(R) -/

noncomputable def actBasis (r : ℕ) (x : ℕ × List ℕ) : ResVec :=
  Finsupp.single (r + x.1, x.2) (gammaCoeff r x.1)

noncomputable def act (r : ℕ) : ResVec →ₗ[ZMod 2] ResVec := liftLin (actBasis r)

lemma act_single (r : ℕ) (x : ℕ × List ℕ) (c : ZMod 2) :
    act r (Finsupp.single x c) = c • actBasis r x := liftLin_single _ _ _

lemma act_zero (v : ResVec) : act 0 v = v :=
  liftLin_id_of_single (fun x => by simp [actBasis, gammaCoeff_zero_left]) v

lemma act_act (r s : ℕ) (v : ResVec) : act r (act s v) = gammaCoeff r s • act (r + s) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy]
  | single x c =>
    rw [act_single, map_smul, act_single, actBasis, act_single, actBasis, actBasis]
    simp only [Finsupp.smul_single, smul_eq_mul]
    rw [← add_assoc r s x.1]
    congr 1
    have h := gammaCoeff_assoc r s x.1
    calc c * (gammaCoeff s x.1 * gammaCoeff r (s + x.1))
        = c * (gammaCoeff r s * gammaCoeff (r + s) x.1) := by rw [← h]
      _ = gammaCoeff r s * (c * gammaCoeff (r + s) x.1) := by ring

noncomputable def dEBasis : ℕ × List ℕ → ResVec
  | (_, []) => 0
  | (a0, a1 :: t) =>
    Finsupp.single (a0 + a1, t) (gammaCoeff a0 a1) +
    (dBarList (a1 :: t)).mapDomain (a0, ·)

noncomputable def dE : ResVec →ₗ[ZMod 2] ResVec := liftLin dEBasis

lemma dE_single (x : ℕ × List ℕ) (c : ZMod 2) : dE (Finsupp.single x c) = c • dEBasis x :=
  liftLin_single _ _ _
lemma dE_single_one (x : ℕ × List ℕ) : dE (Finsupp.single x 1) = dEBasis x :=
  liftLin_single_one _ _

lemma dE_mapDomain_pair (a0 : ℕ) (v : BarVec) :
    dE (v.mapDomain (a0, ·)) =
      liftLin (fun l => match l with
        | [] => 0
        | a1 :: t => Finsupp.single (a0 + a1, t) (gammaCoeff a0 a1)) v +
      (dBar v).mapDomain (a0, ·) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapDomain_add, map_add, map_add, map_add, Finsupp.mapDomain_add, hx, hy]; abel
  | single l c =>
    rw [Finsupp.mapDomain_single, dE_single, liftLin_single, dBar_single, Finsupp.mapDomain_smul]
    cases l with
    | nil => simp [dEBasis, dBarList]
    | cons a1 t => simp [dEBasis, smul_add]

lemma dE_dEBasis (x : ℕ × List ℕ) : dE (dEBasis x) = 0 := by
  rcases x with ⟨a0, l⟩
  cases l with
  | nil => simp [dEBasis]
  | cons a1 t =>
    rw [dEBasis, map_add, dE_mapDomain_pair, dBar_dBarList, Finsupp.mapDomain_zero, add_zero, dE_single]
    cases t with
    | nil => simp [dEBasis, dBarList]
    | cons a2 t' =>
      rw [dEBasis, dBarList, map_add, liftLin_single, liftLin_mapDomain]
      rw [smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
      rw [gammaCoeff_assoc a0 a1 a2, add_assoc a0 a1 a2]
      have htail : liftLin ((fun l => match l with
          | [] => 0
          | b :: u => Finsupp.single (a0 + b, u) (gammaCoeff a0 b)) ∘ (a1 :: ·))
          (dBarList (a2 :: t')) =
          gammaCoeff a0 a1 • (dBarList (a2 :: t')).mapDomain (a0 + a1, ·) :=
        liftLin_eq_smul_mapDomain (fun _ => rfl) _
      rw [htail]
      exact finsupp_add_self _

lemma dE_comp_dE (v : ResVec) : dE (dE v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single x c => rw [dE_single, map_smul, dE_dEBasis, smul_zero]

lemma dE_act (r : ℕ) (v : ResVec) : dE (act r v) = act r (dE v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single x c =>
    rcases x with ⟨a0, l⟩
    rw [act_single, dE_single, map_smul, map_smul, actBasis, dE_single]
    congr 1
    cases l with
    | nil => simp [dEBasis]
    | cons a1 t =>
      rw [dEBasis, dEBasis, map_add, act_single, actBasis, smul_add,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
      rw [add_assoc r a0 a1, gammaCoeff_assoc r a0 a1]
      congr 1
      rw [act, liftLin_mapDomain]
      exact (liftLin_eq_smul_mapDomain (fun _ => rfl) _).symm

lemma dEBasis_support_props {a0 : ℕ} {l : List ℕ} (hl : IsPosList l) :
    ∀ y ∈ (dEBasis (a0, l)).support,
      IsPosList y.2 ∧ y.2.length + 1 = l.length ∧ y.1 + y.2.sum = a0 + l.sum := by
  cases l with
  | nil => intro y hy; simp [dEBasis] at hy
  | cons a1 t =>
    intro y hy
    rw [dEBasis] at hy
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with h1 | h2
    · have heq : y = (a0 + a1, t) := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      subst heq
      exact ⟨(isPosList_cons.mp hl).2, by simp, by simp; omega⟩
    · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨m, hm, rfl⟩
      have hbar := dBarList_support_props hl m hm
      exact ⟨hbar.1, hbar.2.1, by simp [hbar.2.2]⟩

/-! Contracting homotopy sE on E(R) -/

noncomputable def sEBasis : ℕ × List ℕ → ResVec
  | (0, _) => 0
  | (a0 + 1, l) => Finsupp.single (0, (a0 + 1) :: l) 1

noncomputable def sE : ResVec →ₗ[ZMod 2] ResVec := liftLin sEBasis

lemma sE_single (x : ℕ × List ℕ) (c : ZMod 2) : sE (Finsupp.single x c) = c • sEBasis x :=
  liftLin_single _ _ _

lemma sE_mapDomain_zero (v : BarVec) : sE (v.mapDomain (0, ·)) = 0 := by
  rw [sE, liftLin_mapDomain]
  exact liftLin_eq_zero_on (fun _ _ => rfl)

lemma sE_mapDomain_succ (a0 : ℕ) (v : BarVec) :
    sE (v.mapDomain (a0 + 1, ·)) = v.mapDomain (fun l => (0, (a0 + 1) :: l)) := by
  rw [sE, liftLin_mapDomain]
  exact liftLin_eq_mapDomain (fun _ => rfl) v

lemma dE_sE_add_sE_dE_basis {a0 : ℕ} {l : List ℕ} (hl : IsPosList l) (hne : a0 ≠ 0 ∨ l ≠ []) :
    dE (sEBasis (a0, l)) + sE (dEBasis (a0, l)) = Finsupp.single (a0, l) 1 := by
  cases a0 with
  | zero =>
    cases l with
    | nil => cases hne with | inl h => exact absurd rfl h | inr h => exact absurd rfl h
    | cons a1 t =>
      have ha1 : 0 < a1 := (isPosList_cons.mp hl).1
      obtain ⟨b1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a1 ≠ 0)
      rw [sEBasis, map_zero, zero_add, dEBasis, map_add, sE_mapDomain_zero, add_zero, sE_single]
      simp [sEBasis, gammaCoeff_zero_left]
  | succ a0' =>
    cases l with
    | nil =>
      rw [sEBasis, dEBasis, map_zero, add_zero, dE_single_one, dEBasis, dBarList]
      simp [gammaCoeff_zero_left]
    | cons a1 t =>
      rw [sEBasis, dE_single_one, dEBasis, dEBasis, map_add, sE_single, sE_mapDomain_succ]
      rw [dBarList, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
      have hpos : a0' + 1 + a1 = (a0' + a1) + 1 := by omega
      rw [hpos, sEBasis, Finsupp.smul_single, smul_eq_mul, mul_one, gammaCoeff_zero_left, zero_add]
      have heq1 : Finsupp.single (0, (a0' + a1 + 1) :: t) (gammaCoeff (a0' + 1) a1) =
          Finsupp.single (0, (a0' + 1 + a1) :: t) (gammaCoeff (a0' + 1) a1) := by rw [hpos]
      rw [heq1]
      exact finsupp_add_cancel_right _ _

lemma dE_sE_add_sE_dE {v : ResVec} (hv : ∀ x ∈ v.support, IsPosList x.2 ∧ (x.1 ≠ 0 ∨ x.2 ≠ [])) :
    dE (sE v) + sE (dE v) = v := by
  classical
  induction v using Finsupp.induction with
  | zero => simp
  | single_add x c w hxw hc ih =>
    have hsupp := support_single_add_eq hxw hc
    have hx := hv x (by rw [hsupp]; exact Finset.mem_insert_self _ _)
    have hw : ∀ y ∈ w.support, IsPosList y.2 ∧ (y.1 ≠ 0 ∨ y.2 ≠ []) :=
      fun y hy => hv y (by rw [hsupp]; exact Finset.mem_insert_of_mem hy)
    rw [map_add, map_add, map_add, map_add]
    have h1 : dE (sE (Finsupp.single x c)) + sE (dE (Finsupp.single x c)) = Finsupp.single x c := by
      rcases x with ⟨a0, l⟩
      rw [sE_single, dE_single, map_smul, map_smul, ← smul_add,
        dE_sE_add_sE_dE_basis hx.1 hx.2, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 := ih hw
    calc dE (sE (Finsupp.single x c)) + dE (sE w) + (sE (dE (Finsupp.single x c)) + sE (dE w))
        = (dE (sE (Finsupp.single x c)) + sE (dE (Finsupp.single x c))) + (dE (sE w) + sE (dE w)) := by abel
      _ = Finsupp.single x c + w := by rw [h1, h2]

/-! Shuffle product and the split complex E(R_0) ⊗ E(R') -/

noncomputable def shuf : List ℕ → List ℕ → BarVec
  | [], r => Finsupp.single r 1
  | a :: l, [] => Finsupp.single (a :: l) 1
  | a :: l, b :: r =>
    (shuf l (b :: r)).mapDomain (a :: ·) +
    (shuf (a :: l) r).mapDomain (b :: ·)

noncomputable def shufLeft (L : List ℕ) : BarVec →ₗ[ZMod 2] BarVec :=
  liftLin (shuf L)

lemma shuf_nil_left (r : List ℕ) : shuf [] r = Finsupp.single r 1 := by simp [shuf]
lemma shuf_nil_right (l : List ℕ) : shuf l [] = Finsupp.single l 1 := by cases l <;> simp [shuf]

lemma shuf_cons_cons (a : ℕ) (l : List ℕ) (b : ℕ) (r : List ℕ) :
    shuf (a :: l) (b :: r) =
      (shuf l (b :: r)).mapDomain (a :: ·) + (shuf (a :: l) r).mapDomain (b :: ·) := by
  simp [shuf]

lemma shuf_support_props {L R : List ℕ} :
    ∀ l ∈ (shuf L R).support,
      l.length = L.length + R.length ∧
      l.sum = L.sum + R.sum ∧
      (IsPosList L → IsPosList R → IsPosList l) := by
  induction L generalizing R with
  | nil =>
    intro l hl
    rw [shuf_nil_left] at hl
    have heq : l = R := Finset.mem_singleton.mp (Finsupp.support_single_subset hl)
    subst heq; exact ⟨by simp, by simp, fun _ hR => hR⟩
  | cons a L ihL =>
    induction R with
    | nil =>
      intro l hl
      rw [shuf_nil_right] at hl
      have heq : l = a :: L := Finset.mem_singleton.mp (Finsupp.support_single_subset hl)
      subst heq; exact ⟨by simp, by simp, fun hL _ => hL⟩
    | cons b R ihR =>
      intro l hl
      rw [shuf_cons_cons] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨m, hm, rfl⟩
        have h := ihL m hm
        simp only [List.length_cons, List.sum_cons] at h ⊢
        exact ⟨by omega, by omega,
          fun hL hR => isPosList_cons.mpr ⟨(isPosList_cons.mp hL).1, h.2.2 (isPosList_cons.mp hL).2 hR⟩⟩
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨m, hm, rfl⟩
        have h := ihR m hm
        simp only [List.length_cons, List.sum_cons] at h ⊢
        exact ⟨by omega, by omega,
          fun hL hR => isPosList_cons.mpr ⟨(isPosList_cons.mp hR).1, h.2.2 hL (isPosList_cons.mp hR).2⟩⟩

lemma mem_of_mem_shuf_left {x : ℕ} {L R : List ℕ} (hx : x ∈ L) :
    ∀ l ∈ (shuf L R).support, x ∈ l := by
  induction L generalizing R with
  | nil => cases hx
  | cons a L ihL =>
    induction R with
    | nil =>
      intro l hl
      rw [shuf_nil_right] at hl
      have heq : l = a :: L := Finset.mem_singleton.mp (Finsupp.support_single_subset hl)
      subst heq; exact hx
    | cons b R ihR =>
      intro l hl
      rw [shuf_cons_cons] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨m, hm, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ihL hx' m hm)
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨m, hm, rfl⟩
        exact List.mem_cons_of_mem _ (ihR m hm)

lemma mergeHead_one_shuf_ones (p : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, x % 2 = 0) :
    mergeHead 1 (shuf (List.replicate p 1) R) =
      match R with
      | [] => 0
      | b :: R' => (shuf (List.replicate p 1) R').mapDomain ((1 + b) :: ·) := by
  cases p with
  | zero =>
    cases R with
    | nil => rw [List.replicate_zero, shuf_nil_left, mergeHead_single]; simp
    | cons b R' =>
      have hb : b % 2 = 0 := hR b (by simp)
      rw [List.replicate_zero, shuf_nil_left, mergeHead_single]
      dsimp only
      rw [shuf_nil_left, Finsupp.mapDomain_single, gammaCoeff_one_of_even hb, one_smul]
  | succ p' =>
    cases R with
    | nil =>
      rw [List.replicate_succ, shuf_nil_right, mergeHead_single]
      dsimp only
      rw [gammaCoeff_one_one, Finsupp.single_zero, smul_zero]
    | cons b R' =>
      have hb : b % 2 = 0 := hR b (by simp)
      rw [List.replicate_succ, shuf_cons_cons, map_add, mergeHead_mapDomain_cons,
        mergeHead_mapDomain_cons, gammaCoeff_one_one, zero_smul, zero_add,
        gammaCoeff_one_of_even hb, one_smul]

lemma mergeHead_even_shuf_ones (b : ℕ) (hb : b % 2 = 0) (p : ℕ) (R : List ℕ) :
    mergeHead b (shuf (List.replicate (p + 1) 1) R) =
      (shuf (List.replicate p 1) R).mapDomain ((1 + b) :: ·) +
      match R with
      | [] => 0
      | c :: R' => gammaCoeff b c • (shuf (List.replicate (p + 1) 1) R').mapDomain ((b + c) :: ·) := by
  cases R with
  | nil =>
    rw [List.replicate_succ, shuf_nil_right, mergeHead_single, shuf_nil_right,
      Finsupp.mapDomain_single]
    dsimp only
    rw [gammaCoeff_of_even_one hb, one_smul, add_zero, add_comm b 1]
  | cons c R' =>
    rw [List.replicate_succ, shuf_cons_cons, map_add, mergeHead_mapDomain_cons,
      mergeHead_mapDomain_cons, gammaCoeff_of_even_one hb, one_smul, add_comm b 1]

lemma dBarList_replicate_one (p : ℕ) : dBarList (List.replicate p 1) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    cases p with
    | zero => rfl
    | succ p' =>
      rw [List.replicate_succ, List.replicate_succ, dBarList, gammaCoeff_one_one,
        Finsupp.single_zero, zero_add, ← List.replicate_succ, ih, Finsupp.mapDomain_zero]

lemma dBar_shuf_ones (p : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, x % 2 = 0) :
    dBar (shuf (List.replicate p 1) R) = shufLeft (List.replicate p 1) (dBarList R) := by
  induction p generalizing R with
  | zero =>
    rw [List.replicate_zero, shuf_nil_left, dBar_single_one, shufLeft]
    exact (liftLin_id_of_single shuf_nil_left _).symm
  | succ p ihp =>
    induction R with
    | nil =>
      rw [shuf_nil_right, dBar_single_one, dBarList_replicate_one, dBarList, map_zero]
    | cons b R' ihR =>
      have hb : b % 2 = 0 := hR b (by simp)
      have hR' : ∀ x ∈ R', x % 2 = 0 := fun x hx => hR x (by simp [hx])
      rw [List.replicate_succ, shuf_cons_cons, map_add, dBar_mapDomain_cons, dBar_mapDomain_cons]
      rw [ihp (b :: R') hR, ← List.replicate_succ, ihR hR']
      rw [mergeHead_one_shuf_ones p (b :: R') hR, mergeHead_even_shuf_ones b hb p R']
      cases R' with
      | nil =>
        simp only [dBarList, map_zero, Finsupp.mapDomain_zero, add_zero]
        exact finsupp_add_self _
      | cons c R'' =>
        dsimp only
        have hcancel : ∀ u v w1 w2 : BarVec, u + v + (u + w1 + w2) = v + w1 + w2 := by
          intro u v w1 w2
          calc u + v + (u + w1 + w2) = (u + (u + (w1 + w2))) + v := by abel
            _ = w1 + w2 + v := by rw [finsupp_add_cancel_left]
            _ = v + w1 + w2 := by abel
        rw [hcancel]
        conv_rhs =>
          rw [dBarList, map_add, shufLeft, liftLin_single, liftLin_mapDomain,
            List.replicate_succ, shuf_cons_cons, smul_add, ← List.replicate_succ]
        have hshuf_cons : liftLin (shuf (List.replicate (p + 1) 1) ∘ (b :: ·)) (dBarList (c :: R'')) =
            (shufLeft (List.replicate p 1) ((dBarList (c :: R'')).mapDomain (b :: ·))).mapDomain (1 :: ·) +
            (shufLeft (List.replicate (p + 1) 1) (dBarList (c :: R''))).mapDomain (b :: ·) := by
          generalize dBarList (c :: R'') = w
          induction w using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy =>
            rw [map_add, Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_add, map_add,
              Finsupp.mapDomain_add, hx, hy]; abel
          | single l c' =>
            simp only [Function.comp_apply, liftLin_single, Finsupp.mapDomain_single, shufLeft]
            rw [List.replicate_succ, shuf_cons_cons, smul_add, Finsupp.mapDomain_smul,
              Finsupp.mapDomain_smul, ← List.replicate_succ]
        rw [hshuf_cons]
        have hleft1 : (shufLeft (List.replicate p 1) (dBarList (b :: c :: R''))).mapDomain (1 :: ·) =
            gammaCoeff b c • (shuf (List.replicate p 1) ((b + c) :: R'')).mapDomain (1 :: ·) +
            (shufLeft (List.replicate p 1) ((dBarList (c :: R'')).mapDomain (b :: ·))).mapDomain (1 :: ·) := by
          rw [dBarList, map_add, Finsupp.mapDomain_add, shufLeft, liftLin_single, Finsupp.mapDomain_smul]
        rw [hleft1]
        abel

/-! Split complex differential dSplit, maps gE and fE -/

noncomputable def dSplitBasis : SplitBasis → SplitVec
  | (r0, p, s0, r) =>
    (match r0 with
     | false => match p with | 0 => 0 | p' + 1 => Finsupp.single (true, p', s0, r) 1
     | true => 0) +
    (dEBasis (s0, r)).mapDomain (fun x => (r0, p, x.1, x.2))

noncomputable def dSplit : SplitVec →ₗ[ZMod 2] SplitVec := liftLin dSplitBasis

lemma dSplit_single (x : SplitBasis) (c : ZMod 2) :
    dSplit (Finsupp.single x c) = c • dSplitBasis x := liftLin_single _ _ _

noncomputable def gEBasis : SplitBasis → ResVec
  | (r0, p, s0, r) =>
    (shuf (List.replicate p 1) (r.map (2 * ·))).mapDomain (r0.toNat + 2 * s0, ·)

noncomputable def gE : SplitVec →ₗ[ZMod 2] ResVec := liftLin gEBasis

lemma gE_single (x : SplitBasis) (c : ZMod 2) : gE (Finsupp.single x c) = c • gEBasis x :=
  liftLin_single _ _ _

lemma dE_gEBasis_head (r0 : Bool) (p s0 : ℕ) (r : List ℕ) :
    liftLin (fun l => match l with
      | [] => 0
      | a1 :: t => Finsupp.single (r0.toNat + 2 * s0 + a1, t) (gammaCoeff (r0.toNat + 2 * s0) a1))
      (shuf (List.replicate p 1) (r.map (2 * ·))) =
    (match r0, p with
     | false, p' + 1 => gEBasis (true, p', s0, r)
     | _, _ => 0) +
    (match r with
     | [] => 0
     | b :: r' => gammaCoeff s0 b • gEBasis (r0, p, s0 + b, r')) := by
  have hgc_even : ∀ b : ℕ, gammaCoeff (r0.toNat + 2 * s0) (2 * b) = gammaCoeff s0 b := by
    intro b
    rw [gammaCoeff_even_right (by omega)]
    have hd1 : (r0.toNat + 2 * s0) / 2 = s0 := by cases r0 <;> simp <;> omega
    have hd2 : (2 * b) / 2 = b := by omega
    rw [hd1, hd2]
  cases p with
  | zero =>
    cases r with
    | nil => cases r0 <;> simp [shuf_nil_left, liftLin_single]
    | cons b r' =>
      rw [List.replicate_zero, List.map_cons, shuf_nil_left, liftLin_single, one_smul]
      dsimp only
      rw [hgc_even b, show r0.toNat + 2 * s0 + 2 * b = r0.toNat + 2 * (s0 + b) by omega]
      cases r0 <;> simp [gEBasis, shuf_nil_left]
  | succ p' =>
    cases r with
    | nil =>
      rw [List.map_nil, List.replicate_succ, shuf_nil_right, liftLin_single, one_smul]
      dsimp only
      rw [add_zero]
      cases r0 with
      | false =>
        have hgc1 : gammaCoeff (0 + 2 * s0) 1 = 1 := gammaCoeff_of_even_one (by omega)
        have hadd1 : 0 + 2 * s0 + 1 = 1 + 2 * s0 := by omega
        simp only [Bool.toNat_false, gEBasis, Bool.toNat_true, List.map_nil, shuf_nil_right,
          Finsupp.mapDomain_single, hgc1, hadd1]
      | true =>
        have hgc1 : gammaCoeff (1 + 2 * s0) 1 = 0 := gammaCoeff_odd_odd (by omega) (by decide)
        simp only [Bool.toNat_true, hgc1, Finsupp.single_zero]
    | cons b r' =>
      rw [List.replicate_succ, List.map_cons, shuf_cons_cons, map_add, liftLin_mapDomain,
        liftLin_mapDomain]
      have h1 : liftLin ((fun l => match l with
            | [] => 0
            | a1 :: t => Finsupp.single (r0.toNat + 2 * s0 + a1, t) (gammaCoeff (r0.toNat + 2 * s0) a1)) ∘
            (1 :: ·)) (shuf (List.replicate p' 1) ((2 * b) :: r'.map (2 * ·))) =
          (match r0 with
           | false => gEBasis (true, p', s0, b :: r')
           | true => 0) := by
        cases r0 with
        | false =>
          have hgc1 : gammaCoeff (0 + 2 * s0) 1 = 1 := gammaCoeff_of_even_one (by omega)
          have hadd1 : 0 + 2 * s0 + 1 = 1 + 2 * s0 := by omega
          simp only [Bool.toNat_false, gEBasis, Bool.toNat_true, List.map_cons]
          exact liftLin_eq_mapDomain (fun _ => by dsimp only [Function.comp_apply]; rw [hgc1, hadd1]) _
        | true =>
          have hgc1 : gammaCoeff (1 + 2 * s0) 1 = 0 := gammaCoeff_odd_odd (by omega) (by decide)
          simp only [Bool.toNat_true]
          exact liftLin_eq_zero_on (fun _ _ => by dsimp only [Function.comp_apply]; rw [hgc1, Finsupp.single_zero])
      have h2 : liftLin ((fun l => match l with
            | [] => 0
            | a1 :: t => Finsupp.single (r0.toNat + 2 * s0 + a1, t) (gammaCoeff (r0.toNat + 2 * s0) a1)) ∘
            ((2 * b) :: ·)) (shuf (1 :: List.replicate p' 1) (r'.map (2 * ·))) =
          gammaCoeff s0 b • gEBasis (r0, p' + 1, s0 + b, r') := by
        have hadd : r0.toNat + 2 * s0 + 2 * b = r0.toNat + 2 * (s0 + b) := by omega
        simp only [gEBasis, List.replicate_succ]
        exact liftLin_eq_smul_mapDomain (fun _ => by dsimp only [Function.comp_apply]; rw [hgc_even b, hadd]) _
      rw [h1, h2]
      cases r0 <;> rfl

lemma dE_gEBasis_rhs (r0 : Bool) (p s0 : ℕ) (r : List ℕ) :
    gE ((dEBasis (s0, r)).mapDomain (fun x => (r0, p, x.1, x.2))) =
      (match r with
       | [] => 0
       | b :: r' => gammaCoeff s0 b • gEBasis (r0, p, s0 + b, r')) +
      (shufLeft (List.replicate p 1) ((dBarList r).mapDomain (List.map (2 * ·)))).mapDomain
        (r0.toNat + 2 * s0, ·) := by
  cases r with
  | nil => simp [dEBasis, dBarList]
  | cons b r' =>
    rw [dEBasis, Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, gE_single]
    congr 1
    rw [← Finsupp.mapDomain_comp, gE, liftLin_mapDomain, shufLeft, liftLin_mapDomain, mapDomain_liftLin]
    rfl

lemma dE_gEBasis (x : SplitBasis) : dE (gEBasis x) = gE (dSplitBasis x) := by
  rcases x with ⟨r0, p, s0, r⟩
  simp only [gEBasis, dSplitBasis, map_add]
  rw [dE_mapDomain_pair]
  have heven : ∀ y ∈ r.map (2 * ·), y % 2 = 0 := fun y hy => by
    rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; omega
  rw [dBar_shuf_ones p (r.map (2 * ·)) heven, dBarList_map_two_mul, dE_gEBasis_head, dE_gEBasis_rhs]
  have hrhs1 : gE (match r0 with
      | false => match p with | 0 => 0 | p' + 1 => Finsupp.single (true, p', s0, r) 1
      | true => 0) =
      match r0, p with
      | false, p' + 1 => gEBasis (true, p', s0, r)
      | _, _ => 0 := by
    cases r0 <;> cases p <;> simp [gE_single]
  rw [hrhs1]
  abel

lemma dE_comp_gE (v : SplitVec) : dE (gE v) = gE (dSplit v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single x c => rw [gE_single, dSplit_single, map_smul, map_smul, dE_gEBasis]

/-! Projection fE : ResVec → SplitVec -/

noncomputable def fInner (s0 : ℕ) : List ℕ → InnerVec
  | [] => Finsupp.single (0, s0, []) 1
  | a :: t =>
    if a % 2 = 0 then
      if t.all (fun x => decide (x % 2 = 0)) then
        Finsupp.single (0, s0, (a :: t).map (· / 2)) 1
      else 0
    else
      gammaCoeff s0 (a / 2) •
        (fInner (s0 + a / 2) t).mapDomain (fun (p, s0', r) => (p + 1, s0', r))

noncomputable def fEBasis (x : ℕ × List ℕ) : SplitVec :=
  (fInner (x.1 / 2) x.2).mapDomain (fun (p, s0', r) => (decide (x.1 % 2 = 1), p, s0', r))

noncomputable def fE : ResVec →ₗ[ZMod 2] SplitVec := liftLin fEBasis

lemma fE_single (x : ℕ × List ℕ) (c : ZMod 2) : fE (Finsupp.single x c) = c • fEBasis x :=
  liftLin_single _ _ _
lemma fE_single_one (x : ℕ × List ℕ) : fE (Finsupp.single x 1) = fEBasis x :=
  liftLin_single_one _ _

noncomputable def actInner (u : ℕ) : InnerVec →ₗ[ZMod 2] InnerVec :=
  liftLin fun (p, s0', r) => Finsupp.single (p, u + s0', r) (gammaCoeff u s0')

lemma fInner_add (u s0 : ℕ) (l : List ℕ) :
    gammaCoeff u s0 • fInner (u + s0) l = actInner u (fInner s0 l) := by
  induction l generalizing s0 with
  | nil => simp [fInner, actInner, liftLin_single]
  | cons a t ih =>
    simp only [fInner]
    split_ifs with ha ht
    · simp [actInner, liftLin_single]
    · simp
    · rw [smul_smul, gammaCoeff_assoc u s0 (a / 2), mul_comm (gammaCoeff s0 (a / 2)),
        ← smul_smul, add_assoc u s0 (a / 2), smul_comm, ← Finsupp.mapDomain_smul, ih (s0 + a / 2),
        map_smul, actInner, liftLin_mapDomain, mapDomain_liftLin]
      congr 1
      apply liftLin_ext_on
      rintro ⟨p, s0', r⟩ _
      simp [Function.comp_apply]

lemma gE_fE_act (r : ℕ) (v : ResVec) : gE (fE (act r v)) = act r (gE (fE v)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]
  | single x c =>
    rcases x with ⟨a0, l⟩
    rw [act_single, fE_single, map_smul, map_smul, map_smul, map_smul, actBasis, fE_single]
    congr 1
    rw [fEBasis, fEBasis]
    dsimp only
    rw [gammaCoeff_lucas r a0]
    by_cases hr1 : r % 2 = 1 <;> by_cases ha1 : a0 % 2 = 1
    · have h0 : gammaCoeff (r % 2) (a0 % 2) = 0 := by rw [hr1, ha1]; exact gammaCoeff_one_one
      rw [h0, zero_mul, zero_smul, map_zero]
      symm
      rw [gE, liftLin_mapDomain, show decide (a0 % 2 = 1) = true by simp [ha1]]
      generalize fInner (a0 / 2) l = w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | single y c' =>
        rcases y with ⟨p, s0', rr⟩
        rw [liftLin_single, map_smul, Function.comp_apply, gEBasis, Bool.toNat_true, act, liftLin_mapDomain]
        have hgc0 : gammaCoeff r (1 + 2 * s0') = 0 := gammaCoeff_odd_odd hr1 (by omega)
        rw [liftLin_eq_zero_on (fun _ _ => by dsimp only [Function.comp_apply, actBasis]; rw [hgc0, Finsupp.single_zero]),
          smul_zero]
    · have ha0 : a0 % 2 = 0 := by omega
      have hdiv : (r + a0) / 2 = r / 2 + a0 / 2 := by omega
      have hmod : (r + a0) % 2 = 1 := by omega
      rw [hr1, ha0, gammaCoeff_zero_right, one_mul, hdiv, hmod,
        show decide (1 = 1) = true from rfl, show decide (0 = 1) = false from rfl]
      rw [← Finsupp.mapDomain_smul, fInner_add (r / 2) (a0 / 2) l]
      rw [gE, liftLin_mapDomain, liftLin_mapDomain]
      generalize fInner (a0 / 2) l = w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single y c' =>
        rcases y with ⟨p, s0', rr⟩
        rw [actInner, liftLin_single, map_smul, liftLin_single, liftLin_single, map_smul]
        congr 1
        simp only [Function.comp_apply, gEBasis, Bool.toNat_true, Bool.toNat_false, zero_add,
          act, liftLin_mapDomain]
        exact (liftLin_eq_smul_mapDomain (fun _ => by
          dsimp only [Function.comp_apply, actBasis]
          rw [gammaCoeff_even_right (by omega),
            show (2 * s0') / 2 = s0' by omega,
            show r + 2 * s0' = 1 + 2 * (r / 2 + s0') by omega]) _).symm
    · have hr0 : r % 2 = 0 := by omega
      have hdiv : (r + a0) / 2 = r / 2 + a0 / 2 := by omega
      have hmod : (r + a0) % 2 = 1 := by omega
      rw [hr0, ha1, gammaCoeff_zero_left, one_mul, hdiv, hmod,
        show decide (1 = 1) = true from rfl]
      rw [← Finsupp.mapDomain_smul, fInner_add (r / 2) (a0 / 2) l]
      rw [gE, liftLin_mapDomain, liftLin_mapDomain]
      generalize fInner (a0 / 2) l = w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single y c' =>
        rcases y with ⟨p, s0', rr⟩
        rw [actInner, liftLin_single, map_smul, liftLin_single, liftLin_single, map_smul]
        congr 1
        simp only [Function.comp_apply, gEBasis, Bool.toNat_true, act, liftLin_mapDomain]
        exact (liftLin_eq_smul_mapDomain (fun _ => by
          dsimp only [Function.comp_apply, actBasis]
          rw [gammaCoeff_even_left hr0,
            show (1 + 2 * s0') / 2 = s0' by omega,
            show r + (1 + 2 * s0') = 1 + 2 * (r / 2 + s0') by omega]) _).symm
    · have hr0 : r % 2 = 0 := by omega
      have ha0 : a0 % 2 = 0 := by omega
      have hdiv : (r + a0) / 2 = r / 2 + a0 / 2 := by omega
      have hmod : (r + a0) % 2 = 0 := by omega
      rw [hr0, ha0, gammaCoeff_zero_left, one_mul, hdiv, hmod,
        show decide (0 = 1) = false from rfl]
      rw [← Finsupp.mapDomain_smul, fInner_add (r / 2) (a0 / 2) l]
      rw [gE, liftLin_mapDomain, liftLin_mapDomain]
      generalize fInner (a0 / 2) l = w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single y c' =>
        rcases y with ⟨p, s0', rr⟩
        rw [actInner, liftLin_single, map_smul, liftLin_single, liftLin_single, map_smul]
        congr 1
        simp only [Function.comp_apply, gEBasis, Bool.toNat_false, zero_add, act, liftLin_mapDomain]
        exact (liftLin_eq_smul_mapDomain (fun _ => by
          dsimp only [Function.comp_apply, actBasis]
          rw [gammaCoeff_even_left hr0,
            show (2 * s0') / 2 = s0' by omega,
            show r + 2 * s0' = 2 * (r / 2 + s0') by omega]) _).symm

/-! Proof that fE is a chain map: dSplit ∘ fE = fE ∘ dE -/

noncomputable def dInnerBasis : InnerBasis → InnerVec
  | (p, s0, r) => (dEBasis (s0, r)).mapDomain (fun x => (p, x.1, x.2))

noncomputable def dInner : InnerVec →ₗ[ZMod 2] InnerVec := liftLin dInnerBasis

lemma dInner_single (x : InnerBasis) (c : ZMod 2) :
    dInner (Finsupp.single x c) = c • dInnerBasis x := liftLin_single _ _ _

lemma dSplit_mapDomain_r0 (r0 : Bool) (v : InnerVec) :
    dSplit (v.mapDomain (fun (p, s0, r) => (r0, p, s0, r))) =
      (match r0 with
       | false => liftLin (fun (p, s0, r) => match p with
           | 0 => 0
           | p' + 1 => Finsupp.single (true, p', s0, r) 1) v
       | true => 0) +
      (dInner v).mapDomain (fun (p, s0, r) => (r0, p, s0, r)) := by
  cases r0 with
  | false =>
    dsimp only
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, Finsupp.mapDomain_add, hx, hy]; abel
    | single x c =>
      rcases x with ⟨p, s0, r⟩
      cases p with
      | zero =>
        rw [Finsupp.mapDomain_single, dSplit_single, liftLin_single, dInner_single]
        dsimp only
        rw [dSplitBasis, dInnerBasis, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
        simp [Function.comp_def]
      | succ p' =>
        rw [Finsupp.mapDomain_single, dSplit_single, liftLin_single, dInner_single]
        dsimp only
        rw [dSplitBasis, dInnerBasis, smul_add, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
        rfl
  | true =>
    dsimp only
    rw [zero_add]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, hx, hy]
    | single x c =>
      rcases x with ⟨p, s0, r⟩
      rw [Finsupp.mapDomain_single, dSplit_single, dInner_single]
      dsimp only
      rw [dSplitBasis, dInnerBasis, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
      rw [zero_add]; rfl

lemma dInner_mapDomain_shift (v : InnerVec) :
    dInner (v.mapDomain (fun (p, s0, r) => (p + 1, s0, r))) =
      (dInner v).mapDomain (fun (p, s0, r) => (p + 1, s0, r)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, hx, hy]
  | single x c =>
    rcases x with ⟨p, s0, r⟩
    rw [Finsupp.mapDomain_single, dInner_single, dInner_single, dInnerBasis, dInnerBasis,
      Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
    rfl

lemma exists_odd_of_mem_dBarList {l : List ℕ} (hl : ∃ x ∈ l, x % 2 = 1) :
    ∀ m ∈ (dBarList l).support, ∃ x ∈ m, x % 2 = 1 := by
  induction l with
  | nil => rcases hl with ⟨_, h, _⟩; cases h
  | cons a t ih =>
    cases t with
    | nil => intro m hm; simp [dBarList] at hm
    | cons b t' =>
      intro m hm
      rw [dBarList] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
      · have hne : gammaCoeff a b ≠ 0 := by
          intro hz; rw [hz, Finsupp.single_zero] at h1; simp at h1
        have heq : m = (a + b) :: t' := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        subst heq
        rcases hl with ⟨x, hx, hx1⟩
        rcases List.mem_cons.mp hx with rfl | hx2
        · have hb0 : b % 2 = 0 := by
            by_contra hb; exact hne (gammaCoeff_odd_odd hx1 (by omega))
          exact ⟨x + b, List.mem_cons_self, by omega⟩
        · rcases List.mem_cons.mp hx2 with rfl | hx'
          · have ha0 : a % 2 = 0 := by
              by_contra ha; exact hne (gammaCoeff_odd_odd (by omega) hx1)
            exact ⟨a + x, List.mem_cons_self, by omega⟩
          · exact ⟨x, List.mem_cons_of_mem _ hx', hx1⟩
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨u, hu, rfl⟩
        by_cases ha1 : a % 2 = 1
        · exact ⟨a, List.mem_cons_self, ha1⟩
        · have hbt : ∃ x ∈ b :: t', x % 2 = 1 := by
            rcases hl with ⟨x, hx, hx1⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact ⟨x, hx', hx1⟩
          rcases ih hbt u hu with ⟨y, hy, hy1⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, hy1⟩

lemma all_even_of_mem_dBarList {l : List ℕ} (hl : ∀ x ∈ l, x % 2 = 0) :
    ∀ m ∈ (dBarList l).support, ∀ x ∈ m, x % 2 = 0 := by
  induction l with
  | nil => intro m hm; simp [dBarList] at hm
  | cons a t ih =>
    cases t with
    | nil => intro m hm; simp [dBarList] at hm
    | cons b t' =>
      intro m hm
      rw [dBarList] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
      · have heq : m = (a + b) :: t' := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        subst heq
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have ha := hl a (by simp)
          have hb := hl b (by simp)
          omega
        · exact hl x (by simp [hx'])
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨u, hu, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl x (by simp)
        · exact ih (fun y hy => hl y (by simp [hy])) u hu x hx'

lemma dBarList_map_div_two {l : List ℕ} (hl : ∀ x ∈ l, x % 2 = 0) :
    dBarList (l.map (· / 2)) = (dBarList l).mapDomain (List.map (· / 2)) := by
  have h2 : l = (l.map (· / 2)).map (2 * ·) := (map_two_mul_div_two hl).symm
  conv_rhs => rw [h2, dBarList_map_two_mul, ← Finsupp.mapDomain_comp]
  have hid : (List.map (· / 2) ∘ List.map (2 * ·)) = id := funext map_div_two_two_mul
  rw [hid, Finsupp.mapDomain_id]

lemma fInner_eq_zero_of_even_and_exists_odd (s0 a : ℕ) (ha : a % 2 = 0) {t : List ℕ}
    (ht : ∃ x ∈ t, x % 2 = 1) : fInner s0 (a :: t) = 0 := by
  rw [fInner, if_pos ha]
  have hall : t.all (fun x => decide (x % 2 = 0)) = false := by
    rw [List.all_eq_false]
    rcases ht with ⟨x, hx, hx1⟩
    exact ⟨x, hx, by simp [show x % 2 ≠ 0 by omega]⟩
  rw [hall]; simp

lemma liftLin_fInner_even_eq (s0 : ℕ) {v : BarVec} (hv : ∀ l ∈ v.support, ∀ x ∈ l, x % 2 = 0) :
    liftLin (fInner s0) v = (v.mapDomain (List.map (· / 2))).mapDomain (fun r => (0, s0, r)) := by
  rw [← Finsupp.mapDomain_comp]
  have heq : liftLin (fInner s0) v =
      liftLin (fun l => Finsupp.single (0, s0, l.map (· / 2)) 1) v := by
    apply liftLin_ext_on
    intro l hl
    have hle := hv l hl
    cases l with
    | nil => simp [fInner]
    | cons a t =>
      have ha : a % 2 = 0 := hle a (by simp)
      have hall : t.all (fun x => decide (x % 2 = 0)) = true := by
        rw [List.all_eq_true]; intro x hx; simp [hle x (by simp [hx])]
      simp [fInner, ha, hall]
  rw [heq]
  exact liftLin_eq_mapDomain (fun _ => rfl) v

lemma dInner_fInner (s0 : ℕ) (l : List ℕ) :
    dInner (fInner s0 l) =
      (match l with
       | [] => 0
       | a :: t => if a % 2 = 0 then gammaCoeff s0 (a / 2) • fInner (s0 + a / 2) t else 0) +
      liftLin (fInner s0) (dBarList l) := by
  induction l generalizing s0 with
  | nil => simp [fInner, dBarList, dInner_single, dInnerBasis, dEBasis]
  | cons a t ih =>
    cases t with
    | nil =>
      by_cases ha : a % 2 = 0 <;>
        simp [fInner, ha, dInner_single, dInnerBasis, dEBasis, dBarList]
    | cons b t' =>
      dsimp only
      by_cases ha : a % 2 = 0
      · by_cases hall : (b :: t').all (fun x => decide (x % 2 = 0)) = true
        · have hbt : ∀ x ∈ b :: t', x % 2 = 0 := fun x hx => by
            simpa using List.all_eq_true.mp hall x hx
          have hb : b % 2 = 0 := hbt b (by simp)
          have ht' : t'.all (fun x => decide (x % 2 = 0)) = true := by
            rw [List.all_eq_true]; intro x hx; simp [hbt x (by simp [hx])]
          have hall_abt : ∀ x ∈ a :: b :: t', x % 2 = 0 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hbt x hx'
          rw [fInner, if_pos ha, if_pos hall, if_pos ha, fInner, if_pos hb, if_pos ht']
          rw [dInner_single, one_smul, dInnerBasis]
          simp only [List.map_cons, dEBasis, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
            Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [← Finsupp.mapDomain_comp]
          congr 1
          have hdbar := dBarList_map_div_two hall_abt
          rw [List.map_cons, List.map_cons] at hdbar
          rw [hdbar, liftLin_fInner_even_eq s0 (all_even_of_mem_dBarList hall_abt)]
          rfl
        · have hex : ∃ x ∈ b :: t', x % 2 = 1 := by
            have hfalse : (b :: t').all (fun x => decide (x % 2 = 0)) = false := by
              cases h : (b :: t').all (fun x => decide (x % 2 = 0))
              · rfl
              · exact absurd h hall
            rcases List.all_eq_false.mp hfalse with ⟨x, hx, hxne⟩
            exact ⟨x, hx, by simp at hxne; omega⟩
          rw [fInner, if_pos ha, if_neg hall, map_zero, if_pos ha]
          rw [dBarList, map_add, liftLin_single, liftLin_mapDomain]
          have htail0 : liftLin (fInner s0 ∘ (a :: ·)) (dBarList (b :: t')) = 0 :=
            liftLin_eq_zero_on (fun m hm =>
              fInner_eq_zero_of_even_and_exists_odd s0 a ha (exists_odd_of_mem_dBarList hex m hm))
          rw [htail0, add_zero]
          by_cases hb : b % 2 = 0
          · have hex' : ∃ x ∈ t', x % 2 = 1 := by
              rcases hex with ⟨x, hx, hx1⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · exact ⟨x, hx', hx1⟩
            rw [fInner_eq_zero_of_even_and_exists_odd (s0 + a / 2) b hb hex', smul_zero, zero_add]
            rw [fInner_eq_zero_of_even_and_exists_odd s0 (a + b) (by omega) hex', smul_zero]
          · have hab_odd : ¬ (a + b) % 2 = 0 := by omega
            have hab_div : (a + b) / 2 = a / 2 + b / 2 := by omega
            rw [fInner, if_neg hb, fInner, if_neg hab_odd, hab_div, gammaCoeff_even_left ha]
            rw [smul_smul, smul_smul, gammaCoeff_assoc s0 (a / 2) (b / 2), add_assoc s0 (a / 2) (b / 2)]
            exact (finsupp_add_self _).symm
      · rw [fInner, if_neg ha, if_neg ha, zero_add, map_smul, dInner_mapDomain_shift, ih (s0 + a / 2)]
        dsimp only
        rw [dBarList, map_add, liftLin_single, liftLin_mapDomain, Finsupp.mapDomain_add, smul_add]
        have htail : gammaCoeff s0 (a / 2) •
            (liftLin (fInner (s0 + a / 2)) (dBarList (b :: t'))).mapDomain
              (fun (p, s0', r) => (p + 1, s0', r)) =
            liftLin (fInner s0 ∘ (a :: ·)) (dBarList (b :: t')) := by
          rw [mapDomain_liftLin]
          generalize dBarList (b :: t') = w
          induction w using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
          | single m c =>
            simp only [Function.comp_apply, liftLin_single, fInner, if_neg ha]
            rw [smul_comm]
        rw [htail]
        congr 1
        by_cases hb : b % 2 = 0
        · have hab_odd : ¬ (a + b) % 2 = 0 := by omega
          have hab_div : (a + b) / 2 = a / 2 + b / 2 := by omega
          rw [if_pos hb, fInner, if_neg hab_odd, hab_div, gammaCoeff_even_right hb]
          rw [Finsupp.mapDomain_smul, smul_smul, smul_smul, gammaCoeff_assoc s0 (a / 2) (b / 2),
            add_assoc s0 (a / 2) (b / 2)]
        · rw [if_neg hb, Finsupp.mapDomain_zero, smul_zero,
            gammaCoeff_odd_odd (by omega) (by omega), zero_smul]

lemma dSplit_fEBasis (x : ℕ × List ℕ) : dSplit (fEBasis x) = fE (dEBasis x) := by
  rcases x with ⟨a0, l⟩
  simp only [fEBasis]
  rw [dSplit_mapDomain_r0, dInner_fInner]
  cases l with
  | nil =>
    cases h : decide (a0 % 2 = 1) <;> simp [fInner, dEBasis, dBarList, liftLin_single]
  | cons a t =>
    dsimp only
    rw [dEBasis, map_add, fE_single, fEBasis, Finsupp.mapDomain_add]
    dsimp only
    have htail : (liftLin (fInner (a0 / 2)) (dBarList (a :: t))).mapDomain
          (fun (p, s0, r) => (decide (a0 % 2 = 1), p, s0, r)) =
        fE ((dBarList (a :: t)).mapDomain (a0, ·)) := by
      rw [fE, liftLin_mapDomain, mapDomain_liftLin]; rfl
    rw [htail]
    by_cases ha0 : a0 % 2 = 1 <;> by_cases ha : a % 2 = 0
    · have hd1 : decide (a0 % 2 = 1) = true := by simp [ha0]
      have hd2 : decide ((a0 + a) % 2 = 1) = true := by simp; omega
      have hdiv : (a0 + a) / 2 = a0 / 2 + a / 2 := by omega
      rw [hd1, hd2, if_pos ha, zero_add, hdiv, gammaCoeff_even_right ha, Finsupp.mapDomain_smul]
    · have hd1 : decide (a0 % 2 = 1) = true := by simp [ha0]
      rw [hd1, if_neg ha, zero_add, Finsupp.mapDomain_zero, zero_add,
        gammaCoeff_odd_odd ha0 (by omega), zero_smul, zero_add]
    · have ha0' : a0 % 2 = 0 := by omega
      have hd1 : decide (a0 % 2 = 1) = false := by simp [ha0']
      have hd2 : decide ((a0 + a) % 2 = 1) = false := by simp; omega
      have hdiv : (a0 + a) / 2 = a0 / 2 + a / 2 := by omega
      rw [hd1, hd2, if_pos ha, hdiv, gammaCoeff_even_left ha0', Finsupp.mapDomain_smul]
      have hdr0 : liftLin (fun (p, s0, r) => match p with
            | 0 => 0
            | p' + 1 => Finsupp.single (true, p', s0, r) 1) (fInner (a0 / 2) (a :: t)) = 0 := by
        rw [fInner, if_pos ha]; split_ifs <;> simp [liftLin_single]
      rw [hdr0, zero_add]
    · have ha0' : a0 % 2 = 0 := by omega
      have hd1 : decide (a0 % 2 = 1) = false := by simp [ha0']
      have hd2 : decide ((a0 + a) % 2 = 1) = true := by simp; omega
      have hdiv : (a0 + a) / 2 = a0 / 2 + a / 2 := by omega
      rw [hd1, hd2, if_neg ha, Finsupp.mapDomain_zero, zero_add, hdiv, gammaCoeff_even_left ha0']
      dsimp only
      rw [fInner, if_neg ha, map_smul, liftLin_mapDomain]
      congr 1; congr 1
      exact liftLin_eq_mapDomain (fun _ => rfl) _

lemma dSplit_comp_fE (v : ResVec) : dSplit (fE v) = fE (dE v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single x c => rw [fE_single, dE_single, map_smul, map_smul, dSplit_fEBasis]

/-! Recursive contracting homotopy hE on E(R) -/

noncomputable def hE : ℕ → ResVec →ₗ[ZMod 2] ResVec
  | 0 => 0
  | k + 1 =>
    liftLin fun x =>
      act x.1 (sE (Finsupp.single (0, x.2) 1 + gE (fE (Finsupp.single (0, x.2) 1)) +
        hE k (dE (Finsupp.single (0, x.2) 1))))

lemma hE_act (k r : ℕ) (v : ResVec) : hE k (act r v) = act r (hE k v) := by
  cases k with
  | zero => simp [hE]
  | succ k =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single x c =>
      rw [act_single, map_smul, actBasis, hE, liftLin_single, liftLin_single, map_smul]
      congr 1
      rw [act_act]

lemma fInner_support_props (s0 : ℕ) (m : List ℕ) (hm : IsPosList m) :
    ∀ z ∈ (fInner s0 m).support,
      IsPosList z.2.2 ∧ z.1 + z.2.2.length = m.length ∧
      2 * z.2.1 + z.1 + 2 * z.2.2.sum = 2 * s0 + m.sum := by
  induction m generalizing s0 with
  | nil =>
    intro z hz
    rw [fInner] at hz
    have heq : z = (0, s0, []) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
    subst heq; exact ⟨isPosList_nil, rfl, by simp⟩
  | cons a t ih =>
    intro z hz
    rw [fInner] at hz
    split_ifs at hz with ha ht
    · have heq : z = (0, s0, (a :: t).map (· / 2)) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
      subst heq
      have hall : ∀ x ∈ a :: t, x % 2 = 0 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · simpa using List.all_eq_true.mp ht x hx'
      have hpos : IsPosList ((a :: t).map (· / 2)) := fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hx0 := hm x hx; have hx2 := hall x hx; omega
      have hsum : 2 * ((a :: t).map (· / 2)).sum = (a :: t).sum := by
        have h2 := map_two_mul_div_two hall
        have hs := sum_map_two_mul ((a :: t).map (· / 2))
        rw [h2] at hs; exact hs.symm
      refine ⟨hpos, by simp, ?_⟩
      dsimp only
      omega
    · simp at hz
    · have hz' := Finsupp.support_smul hz
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hz') with ⟨w, hw, rfl⟩
      rcases w with ⟨p, s0', r⟩
      have hih := ih (s0 + a / 2) (isPosList_cons.mp hm).2 (p, s0', r) hw
      dsimp only at hih ⊢
      have ha1 : a % 2 = 1 := by omega
      simp only [List.length_cons, List.sum_cons]
      exact ⟨hih.1, by omega, by omega⟩

lemma gE_fE_support_props {a0 : ℕ} {l : List ℕ} (hl : IsPosList l) :
    ∀ y ∈ (gE (fE (Finsupp.single (a0, l) 1))).support,
      IsPosList y.2 ∧ y.2.length = l.length ∧ y.1 + y.2.sum = a0 + l.sum := by
  intro y hy
  rw [fE_single_one, fEBasis, gE, liftLin_mapDomain] at hy
  exact support_liftLin_subset (P := fun y : ℕ × List ℕ =>
      IsPosList y.2 ∧ y.2.length = l.length ∧ y.1 + y.2.sum = a0 + l.sum)
    (fun z hz => by
      have hz' := fInner_support_props (a0 / 2) l hl z hz
      rcases z with ⟨p, s0', r⟩
      dsimp only at hz'
      intro u hu
      simp only [Function.comp_apply, gEBasis] at hu
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨m, hm, rfl⟩
      have hsh := shuf_support_props m hm
      have hsum_rep : (List.replicate p 1).sum = p := by simp
      have hsum_map := sum_map_two_mul r
      have ha0_eq : (decide (a0 % 2 = 1)).toNat + 2 * (a0 / 2) = a0 := by
        by_cases h1 : a0 % 2 = 1 <;> simp [h1] <;> omega
      refine ⟨hsh.2.2 (isPosList_replicate_one p) (isPosList_map_two_mul hz'.1), ?_, ?_⟩
      · simp [hsh.1, hz'.2.1]
      · dsimp only
        rw [hsh.2.1, hsum_rep, hsum_map]
        omega) y hy

lemma hE_support_props (k : ℕ) :
    ∀ a0 l, IsPosList l → l.length = k →
      ∀ y ∈ (hE k (Finsupp.single (a0, l) 1)).support,
        IsPosList y.2 ∧ y.2.length = k + 1 ∧ y.1 + y.2.sum = a0 + l.sum := by
  induction k with
  | zero => intro _ _ _ _ y hy; simp [hE] at hy
  | succ k ih =>
    intro a0 l hl hlen y hy
    rw [hE, liftLin_single_one] at hy
    set inner := Finsupp.single (0, l) 1 + gE (fE (Finsupp.single (0, l) 1)) +
      hE k (dE (Finsupp.single (0, l) 1))
    have hinner : ∀ z ∈ inner.support,
        IsPosList z.2 ∧ z.2.length = k + 1 ∧ z.1 + z.2.sum = l.sum := by
      intro z hz
      rcases Finset.mem_union.mp (Finsupp.support_add hz) with h12 | h3
      · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
        · have heq : z = (0, l) := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
          subst heq; exact ⟨hl, hlen, by simp⟩
        · have hp := gE_fE_support_props hl z h2
          exact ⟨hp.1, by omega, by omega⟩
      · rw [dE_single_one] at h3
        have hd := dEBasis_support_props (a0 := 0) hl
        have hstep : ∀ v : ResVec,
            (∀ u ∈ v.support, IsPosList u.2 ∧ u.2.length = k ∧ u.1 + u.2.sum = l.sum) →
            ∀ w ∈ (hE k v).support, IsPosList w.2 ∧ w.2.length = k + 1 ∧ w.1 + w.2.sum = l.sum := by
          classical
          intro v hv
          induction v using Finsupp.induction with
          | zero => intro w hw; simp at hw
          | single_add u c z' huz hc ihv =>
            have hsupp := support_single_add_eq huz hc
            have hu := hv u (by rw [hsupp]; exact Finset.mem_insert_self _ _)
            have hz' : ∀ u' ∈ z'.support, IsPosList u'.2 ∧ u'.2.length = k ∧ u'.1 + u'.2.sum = l.sum :=
              fun u' hu' => hv u' (by rw [hsupp]; exact Finset.mem_insert_of_mem hu')
            intro w hw
            rw [map_add] at hw
            rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw1 | hw2
            · have hsc : Finsupp.single u c = c • Finsupp.single u 1 := by simp
              rw [hsc, map_smul] at hw1
              have hres := ih u.1 u.2 hu.1 hu.2.1 w (Finsupp.support_smul hw1)
              exact ⟨hres.1, hres.2.1, by omega⟩
            · exact ihv hz' w hw2
        exact hstep (dEBasis (0, l)) (fun u hu => by
          have := hd u hu; exact ⟨this.1, by omega, by omega⟩) z h3
    have hsE : ∀ w ∈ (sE inner).support,
        IsPosList w.2 ∧ w.2.length = k + 2 ∧ w.1 + w.2.sum = l.sum :=
      support_liftLin_subset (fun z hz => by
        have hzp := hinner z hz
        rcases z with ⟨b0, m⟩
        dsimp only at hzp
        cases b0 with
        | zero => intro w hw; simp [sEBasis] at hw
        | succ b0' =>
          intro w hw
          have heq : w = (0, (b0' + 1) :: m) :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
          subst heq
          exact ⟨isPosList_cons.mpr ⟨by omega, hzp.1⟩, by simp [hzp.2.1], by simp; omega⟩)
    exact support_liftLin_subset (P := fun y : ℕ × List ℕ =>
        IsPosList y.2 ∧ y.2.length = k + 1 + 1 ∧ y.1 + y.2.sum = a0 + l.sum)
      (fun w hw => by
        have hwp := hsE w hw
        intro u hu
        have heq : u = (a0 + w.1, w.2) :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
        subst heq
        exact ⟨hwp.1, hwp.2.1, by dsimp; omega⟩) y hy

lemma dE_hE_vec_of_basis {k : ℕ}
    (ih : ∀ a0 l, IsPosList l → l.length = k →
      dE (hE k (Finsupp.single (a0, l) 1)) +
        (match k with | 0 => 0 | k' + 1 => hE k' (dE (Finsupp.single (a0, l) 1))) =
      Finsupp.single (a0, l) 1 + gE (fE (Finsupp.single (a0, l) 1)))
    {v : ResVec} (hv : ∀ z ∈ v.support, IsPosList z.2 ∧ z.2.length = k) :
    dE (hE k v) + (match k with | 0 => 0 | k' + 1 => hE k' (dE v)) = v + gE (fE v) := by
  classical
  cases k with
  | zero =>
    dsimp only at ih ⊢
    induction v using Finsupp.induction with
    | zero => simp
    | single_add u c z huz hc ihv =>
      have hsupp := support_single_add_eq huz hc
      have hu := hv u (by rw [hsupp]; exact Finset.mem_insert_self _ _)
      have hz : ∀ u' ∈ z.support, IsPosList u'.2 ∧ u'.2.length = 0 :=
        fun u' hu' => hv u' (by rw [hsupp]; exact Finset.mem_insert_of_mem hu')
      have h1 := ih u.1 u.2 hu.1 hu.2
      have h2 := ihv hz
      have hsc : Finsupp.single u c = c • Finsupp.single u 1 := by simp
      simp only [hE, LinearMap.zero_apply, map_zero, add_zero] at h1 h2 ⊢
      rw [map_add, map_add, hsc, map_smul, map_smul]
      have h1c := congrArg (c • ·) h1
      rw [smul_zero, smul_add] at h1c
      calc (0 : ResVec) = 0 + 0 := by simp
        _ = (c • Finsupp.single u 1 + c • gE (fE (Finsupp.single u 1))) + (z + gE (fE z)) := by
            rw [← h1c, ← h2]
        _ = c • Finsupp.single u 1 + z + (c • gE (fE (Finsupp.single u 1)) + gE (fE z)) := by abel
  | succ k' =>
    dsimp only at ih ⊢
    induction v using Finsupp.induction with
    | zero => simp
    | single_add u c z huz hc ihv =>
      have hsupp := support_single_add_eq huz hc
      have hu := hv u (by rw [hsupp]; exact Finset.mem_insert_self _ _)
      have hz : ∀ u' ∈ z.support, IsPosList u'.2 ∧ u'.2.length = k' + 1 :=
        fun u' hu' => hv u' (by rw [hsupp]; exact Finset.mem_insert_of_mem hu')
      have h1 := ih u.1 u.2 hu.1 hu.2
      have h2 := ihv hz
      have hsc : Finsupp.single u c = c • Finsupp.single u 1 := by simp
      have h1c := congrArg (c • ·) h1
      simp only [smul_add] at h1c
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hsc, map_smul, map_smul,
        map_smul, map_smul, map_smul, map_smul]
      calc c • dE (hE (k' + 1) (Finsupp.single u 1)) + dE (hE (k' + 1) z) +
            (c • hE k' (dE (Finsupp.single u 1)) + hE k' (dE z))
          = (c • dE (hE (k' + 1) (Finsupp.single u 1)) + c • hE k' (dE (Finsupp.single u 1))) +
            (dE (hE (k' + 1) z) + hE k' (dE z)) := by abel
        _ = c • Finsupp.single u 1 + c • gE (fE (Finsupp.single u 1)) + (z + gE (fE z)) := by
            rw [h1c, h2]
        _ = c • Finsupp.single u 1 + z + (c • gE (fE (Finsupp.single u 1)) + gE (fE z)) := by abel

lemma hE_support_vec {k : ℕ} {v : ResVec}
    (hv : ∀ u ∈ v.support, IsPosList u.2 ∧ u.2.length = k) :
    ∀ w ∈ (hE k v).support, IsPosList w.2 ∧ w.2.length = k + 1 := by
  classical
  induction v using Finsupp.induction with
  | zero => intro w hw; simp at hw
  | single_add u c z huz hc ihv =>
    have hsupp := support_single_add_eq huz hc
    have hu := hv u (by rw [hsupp]; exact Finset.mem_insert_self _ _)
    have hz : ∀ u' ∈ z.support, IsPosList u'.2 ∧ u'.2.length = k :=
      fun u' hu' => hv u' (by rw [hsupp]; exact Finset.mem_insert_of_mem hu')
    intro w hw
    rw [map_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw1 | hw2
    · have hsc : Finsupp.single u c = c • Finsupp.single u 1 := by simp
      rw [hsc, map_smul] at hw1
      have hp := hE_support_props k u.1 u.2 hu.1 hu.2 w (Finsupp.support_smul hw1)
      exact ⟨hp.1, hp.2.1⟩
    · exact ihv hz w hw2

lemma dE_hE_add_hE_dE (k : ℕ) :
    ∀ a0 l, IsPosList l → l.length = k →
      dE (hE k (Finsupp.single (a0, l) 1)) +
        (match k with | 0 => 0 | k' + 1 => hE k' (dE (Finsupp.single (a0, l) 1))) =
      Finsupp.single (a0, l) 1 + gE (fE (Finsupp.single (a0, l) 1)) := by
  induction k with
  | zero =>
    intro a0 l _ hlen
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl
    simp only [hE, LinearMap.zero_apply, map_zero, add_zero]
    have hgf : gE (fE (Finsupp.single (a0, []) 1)) = Finsupp.single (a0, []) 1 := by
      rw [fE_single_one, fEBasis, fInner, Finsupp.mapDomain_single, gE_single, one_smul, gEBasis,
        List.replicate_zero, List.map_nil, shuf_nil_left, Finsupp.mapDomain_single]
      have ha0 : (decide (a0 % 2 = 1)).toNat + 2 * (a0 / 2) = a0 := by
        by_cases h1 : a0 % 2 = 1 <;> simp [h1] <;> omega
      rw [ha0]
    rw [hgf, finsupp_add_self]
  | succ k ih =>
    have hzero : ∀ l, IsPosList l → l.length = k + 1 →
        dE (hE (k + 1) (Finsupp.single (0, l) 1)) + hE k (dE (Finsupp.single (0, l) 1)) =
          Finsupp.single (0, l) 1 + gE (fE (Finsupp.single (0, l) 1)) := by
      intro l hl hlen
      set y := Finsupp.single (0, l) 1 + gE (fE (Finsupp.single (0, l) 1)) +
        hE k (dE (Finsupp.single (0, l) 1))
      have hH : hE (k + 1) (Finsupp.single (0, l) 1) = sE y := by
        rw [hE, liftLin_single_one, act_zero]
      rw [hH]
      have hdv : ∀ z ∈ (dE (Finsupp.single (0, l) 1)).support, IsPosList z.2 ∧ z.2.length = k := by
        intro z hz
        rw [dE_single_one] at hz
        have hp := dEBasis_support_props (a0 := 0) hl z hz
        exact ⟨hp.1, by omega⟩
      have hdy : dE y = 0 := by
        simp only [y, map_add]
        rw [dE_comp_gE, dSplit_comp_fE]
        have hres := dE_hE_vec_of_basis ih hdv
        rw [dE_comp_dE] at hres
        have hres' : dE (hE k (dE (Finsupp.single (0, l) 1))) =
            dE (Finsupp.single (0, l) 1) + gE (fE (dE (Finsupp.single (0, l) 1))) := by
          cases k with
          | zero => simpa using hres
          | succ k' =>
            dsimp only at hres
            rw [map_zero, add_zero] at hres
            exact hres
        rw [hres']
        exact finsupp_add_self _
      have hy_ok : ∀ z ∈ y.support, IsPosList z.2 ∧ (z.1 ≠ 0 ∨ z.2 ≠ []) := by
        intro z hz
        rcases Finset.mem_union.mp (Finsupp.support_add hz) with h12 | h3
        · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
          · have heq : z = (0, l) := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
            subst heq; exact ⟨hl, Or.inr (by intro hnil; dsimp only at hnil; rw [hnil] at hlen; simp at hlen)⟩
          · have hp := gE_fE_support_props hl z h2
            exact ⟨hp.1, Or.inr (by intro hnil; rw [hnil] at hp; simp [hlen] at hp)⟩
        · have hp := hE_support_vec hdv z h3
          exact ⟨hp.1, Or.inr (by intro hnil; rw [hnil] at hp; simp at hp)⟩
      have hds := dE_sE_add_sE_dE hy_ok
      rw [hdy, map_zero, add_zero] at hds
      rw [hds]
      exact finsupp_add_cancel_right _ _
    intro a0 l hl hlen
    have hact : act a0 (Finsupp.single (0, l) 1) = Finsupp.single (a0, l) 1 := by
      rw [act_single, one_smul, actBasis, add_zero, gammaCoeff_zero_right]
    have h2 := congrArg (act a0) (hzero l hl hlen)
    simp only [map_add] at h2
    rw [← dE_act, ← hE_act, ← hE_act, ← dE_act, ← gE_fE_act, hact] at h2
    exact h2

/-! Projecting to the reduced bar complex via aug : ResVec → BarVec -/

noncomputable def augBasis : ℕ × List ℕ → BarVec
  | (0, l) => Finsupp.single l 1
  | (_ + 1, _) => 0

noncomputable def aug : ResVec →ₗ[ZMod 2] BarVec := liftLin augBasis

lemma aug_single (x : ℕ × List ℕ) (c : ZMod 2) : aug (Finsupp.single x c) = c • augBasis x :=
  liftLin_single _ _ _

lemma aug_mapDomain_zero (v : BarVec) : aug (v.mapDomain (0, ·)) = v := by
  rw [aug, liftLin_mapDomain]
  exact liftLin_id_of_single (fun _ => rfl) v

lemma aug_mapDomain_succ (n : ℕ) (v : BarVec) : aug (v.mapDomain (n + 1, ·)) = 0 := by
  rw [aug, liftLin_mapDomain]
  exact liftLin_eq_zero_on (fun _ _ => rfl)

lemma aug_act_pos {r : ℕ} (hr : 0 < r) (v : ResVec) : aug (act r v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single x c =>
    rcases x with ⟨a0, l⟩
    rw [act_single, map_smul, actBasis, aug_single]
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r + a0 ≠ 0)
    rw [hr', augBasis, smul_zero, smul_zero]

lemma aug_dE_basis {a0 : ℕ} {l : List ℕ} (hl : IsPosList l) :
    aug (dEBasis (a0, l)) = dBar (augBasis (a0, l)) := by
  cases a0 with
  | zero =>
    cases l with
    | nil => simp [dEBasis, augBasis, dBar_single_one, dBarList]
    | cons a1 t =>
      have ha1 : 0 < a1 := (isPosList_cons.mp hl).1
      obtain ⟨b1, hb1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a1 ≠ 0)
      rw [dEBasis, map_add, aug_single, zero_add, hb1,
        show augBasis (b1.succ, t) = 0 from rfl, smul_zero, zero_add,
        aug_mapDomain_zero, augBasis, dBar_single_one]
  | succ a0' =>
    cases l with
    | nil => simp [dEBasis, augBasis]
    | cons a1 t =>
      rw [dEBasis, map_add, aug_single, show a0' + 1 + a1 = (a0' + a1) + 1 by omega,
        augBasis, smul_zero, zero_add, aug_mapDomain_succ, augBasis, map_zero]

lemma aug_dE {v : ResVec} (hv : ∀ x ∈ v.support, IsPosList x.2) :
    aug (dE v) = dBar (aug v) := by
  classical
  induction v using Finsupp.induction with
  | zero => simp
  | single_add x c w hxw hc ih =>
    have hsupp := support_single_add_eq hxw hc
    have hx := hv x (by rw [hsupp]; exact Finset.mem_insert_self _ _)
    have hw : ∀ y ∈ w.support, IsPosList y.2 :=
      fun y hy => hv y (by rw [hsupp]; exact Finset.mem_insert_of_mem hy)
    rw [map_add, map_add, map_add, map_add, ih hw]
    congr 1
    rcases x with ⟨a0, l⟩
    rw [dE_single, aug_single, map_smul, map_smul, aug_dE_basis hx]

/-! Induced bar complex maps fBar, gBar, hBar, dSplitBar -/

noncomputable def fBarList : List ℕ → SplitBarVec
  | [] => Finsupp.single (0, []) 1
  | a :: t =>
    if a % 2 = 0 then
      if t.all (fun x => decide (x % 2 = 0)) then
        Finsupp.single (0, (a :: t).map (· / 2)) 1
      else 0
    else if a = 1 then
      (fBarList t).mapDomain (fun (p, r) => (p + 1, r))
    else 0

noncomputable def fBar : BarVec →ₗ[ZMod 2] SplitBarVec := liftLin fBarList

lemma fBar_single (l : List ℕ) (c : ZMod 2) : fBar (Finsupp.single l c) = c • fBarList l :=
  liftLin_single _ _ _
lemma fBar_single_one (l : List ℕ) : fBar (Finsupp.single l 1) = fBarList l :=
  liftLin_single_one _ _

noncomputable def gBarBasis : SplitBarBasis → BarVec
  | (p, r) => shuf (List.replicate p 1) (r.map (2 * ·))

noncomputable def gBar : SplitBarVec →ₗ[ZMod 2] BarVec := liftLin gBarBasis

lemma gBar_single (x : SplitBarBasis) (c : ZMod 2) : gBar (Finsupp.single x c) = c • gBarBasis x :=
  liftLin_single _ _ _

noncomputable def dSplitBarBasis : SplitBarBasis → SplitBarVec
  | (p, r) => (dBarList r).mapDomain (p, ·)

noncomputable def dSplitBar : SplitBarVec →ₗ[ZMod 2] SplitBarVec := liftLin dSplitBarBasis

lemma dSplitBar_single (x : SplitBarBasis) (c : ZMod 2) :
    dSplitBar (Finsupp.single x c) = c • dSplitBarBasis x := liftLin_single _ _ _

noncomputable def hBar (k : ℕ) : BarVec →ₗ[ZMod 2] BarVec :=
  liftLin fun l => aug (hE k (Finsupp.single (0, l) 1))

lemma fInner_pos_s0 {u : ℕ} (hu : 0 < u) (m : List ℕ) :
    ∀ z ∈ (fInner u m).support, 0 < z.2.1 := by
  induction m generalizing u with
  | nil =>
    intro z hz; rw [fInner] at hz
    have heq : z = (0, u, []) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
    subst heq; exact hu
  | cons c v ihm =>
    intro z hz; rw [fInner] at hz
    split_ifs at hz with hc hv
    · have heq : z = (0, u, (c :: v).map (· / 2)) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
      subst heq; exact hu
    · simp at hz
    · have hz' := Finsupp.support_smul hz
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hz') with ⟨w, hw, rfl⟩
      exact ihm (by omega) w hw

lemma aug_gE_mapDomain_false (w : InnerVec) :
    aug (gE (w.mapDomain (fun (p, s0', r) => (false, p, s0', r)))) =
      liftLin (fun (p, s0', r) => if s0' = 0 then gBarBasis (p, r) else 0) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, hx, hy]
  | single z c =>
    rcases z with ⟨p, s0', r⟩
    rw [Finsupp.mapDomain_single, gE_single, map_smul, liftLin_single, gEBasis, Bool.toNat_false, zero_add]
    congr 1
    dsimp only
    cases s0' with
    | zero => rw [mul_zero, if_pos rfl, aug_mapDomain_zero]; rfl
    | succ s' =>
      rw [if_neg (Nat.succ_ne_zero _), show 2 * (s' + 1) = (2 * s' + 1) + 1 by omega, aug_mapDomain_succ]

lemma proj_zero_fInner (m : List ℕ) :
    liftLin (fun (p, s0', r) => if s0' = 0 then Finsupp.single (p, r) 1 else 0) (fInner 0 m) =
      fBarList m := by
  induction m with
  | nil => simp [fInner, fBarList, liftLin_single]
  | cons c v ihm =>
    by_cases hc : c % 2 = 0
    · by_cases hv : v.all (fun x => decide (x % 2 = 0)) = true
      · simp [fInner, fBarList, hc, hv, liftLin_single]
      · simp [fInner, fBarList, hc, hv]
    · by_cases hc1 : c = 1
      · subst hc1
        rw [fInner, if_neg hc, fBarList, if_neg hc, if_pos rfl]
        rw [show (1 : ℕ) / 2 = 0 from rfl, add_zero, gammaCoeff_zero_left, one_smul]
        rw [liftLin_mapDomain, ← ihm, mapDomain_liftLin]
        apply liftLin_ext_on; intro z _; rcases z with ⟨p, s0', r⟩
        cases s0' <;> simp [Function.comp_apply]
      · rw [fInner, if_neg hc, fBarList, if_neg hc, if_neg hc1, map_smul, liftLin_mapDomain]
        have hpk := fInner_pos_s0 (by omega : 0 < 0 + c / 2) v
        rw [liftLin_eq_zero_on (fun z hz => by
          rcases z with ⟨p, s0', r⟩
          have hs : 0 < s0' := hpk (p, s0', r) hz
          simp [Function.comp_apply, show s0' ≠ 0 by omega]), smul_zero]

lemma aug_gE_fE_zero (l : List ℕ) :
    aug (gE (fE (Finsupp.single (0, l) 1))) = gBar (fBarList l) := by
  rw [fE_single_one, fEBasis, Nat.zero_div, Nat.zero_mod,
    show decide (0 = 1) = false by decide, aug_gE_mapDomain_false, ← proj_zero_fInner l]
  generalize fInner 0 l = w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single z c =>
    rcases z with ⟨p, s0', r⟩
    cases s0' <;> simp [liftLin_single, gBar_single]

lemma dBar_hBar_add_hBar_dBar (k : ℕ) (l : List ℕ) (hl : IsPosList l) (hlen : l.length = k) :
    dBar (hBar k (Finsupp.single l 1)) +
      (match k with | 0 => 0 | k' + 1 => hBar k' (dBar (Finsupp.single l 1))) =
    Finsupp.single l 1 + gBar (fBar (Finsupp.single l 1)) := by
  have hE_eq := dE_hE_add_hE_dE k 0 l hl hlen
  have haug := congrArg aug hE_eq
  simp only [map_add] at haug
  have hsupp_hE : ∀ y ∈ (hE k (Finsupp.single (0, l) 1)).support, IsPosList y.2 :=
    fun y hy => (hE_support_props k 0 l hl hlen y hy).1
  rw [aug_dE hsupp_hE] at haug
  have haug0 : aug (Finsupp.single (0, l) 1) = Finsupp.single l 1 := by
    rw [aug_single, one_smul, augBasis]
  rw [haug0, aug_gE_fE_zero] at haug
  cases k with
  | zero =>
    simpa [hBar, fBar_single_one, liftLin_single_one] using haug
  | succ k' =>
    dsimp only at haug ⊢
    cases l with
    | nil => simp at hlen
    | cons a1 t =>
      have ha1 : 0 < a1 := (isPosList_cons.mp hl).1
      have hd0 : dE (Finsupp.single (0, a1 :: t) 1) =
          act a1 (Finsupp.single (0, t) 1) + (dBarList (a1 :: t)).mapDomain (0, ·) := by
        rw [dE_single_one, dEBasis, act_single, one_smul, actBasis, zero_add, add_zero,
          gammaCoeff_zero_left, gammaCoeff_zero_right]
      rw [hd0, map_add, map_add, hE_act, aug_act_pos ha1, zero_add] at haug
      have hmap : aug (hE k' ((dBarList (a1 :: t)).mapDomain (0, ·))) =
          hBar k' (dBarList (a1 :: t)) := by
        generalize dBarList (a1 :: t) = w
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, hx, hy]
        | single m c =>
          rw [Finsupp.mapDomain_single, hBar, liftLin_single,
            show Finsupp.single (0, m) c = c • Finsupp.single (0, m) 1 by simp, map_smul, map_smul]
      rw [hmap] at haug
      simpa [hBar, fBar_single_one, dBar_single_one, liftLin_single_one] using haug

lemma dBar_comp_gBar (v : SplitBarVec) : dBar (gBar v) = gBar (dSplitBar v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single x c =>
    rcases x with ⟨p, r⟩
    rw [gBar_single, dSplitBar_single, map_smul, map_smul, gBarBasis, dSplitBarBasis]
    congr 1
    have heven : ∀ y ∈ r.map (2 * ·), y % 2 = 0 := fun y hy => by
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; omega
    rw [dBar_shuf_ones p (r.map (2 * ·)) heven, dBarList_map_two_mul,
      shufLeft, liftLin_mapDomain, gBar, liftLin_mapDomain]
    rfl

lemma fBar_comp_gBar (v : SplitBarVec) : fBar (gBar v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single x c =>
    rcases x with ⟨p, r⟩
    rw [gBar_single, map_smul, gBarBasis]
    have hfg : fBar (shuf (List.replicate p 1) (r.map (2 * ·))) = Finsupp.single (p, r) 1 := by
      induction p generalizing r with
      | zero =>
        rw [List.replicate_zero, shuf_nil_left, fBar_single_one]
        cases r with
        | nil => rfl
        | cons b r' =>
          have hall : (r'.map (2 * ·)).all (fun x => decide (x % 2 = 0)) = true := by
            rw [List.all_eq_true]; intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; simp
          rw [List.map_cons, fBarList, if_pos (by omega), if_pos hall, ← List.map_cons,
            map_div_two_two_mul]
      | succ p ihp =>
        cases r with
        | nil =>
          rw [List.map_nil, List.replicate_succ, shuf_nil_right, fBar_single_one, fBarList,
            if_neg (by decide), if_pos rfl]
          have ih0 := ihp []
          rw [List.map_nil, shuf_nil_right, fBar_single_one] at ih0
          rw [ih0, Finsupp.mapDomain_single]
        | cons b r' =>
          rw [List.replicate_succ, List.map_cons, shuf_cons_cons, map_add, fBar, liftLin_mapDomain,
            liftLin_mapDomain]
          have hzero : liftLin (fBarList ∘ ((2 * b) :: ·))
              (shuf (1 :: List.replicate p 1) (r'.map (2 * ·))) = 0 := by
            apply liftLin_eq_zero_on
            intro l hl
            have h1 : 1 ∈ l := mem_of_mem_shuf_left List.mem_cons_self l hl
            simp only [Function.comp_apply, fBarList, if_pos (by omega : (2 * b) % 2 = 0)]
            have hf : l.all (fun x => decide (x % 2 = 0)) = false := by
              rw [List.all_eq_false]; exact ⟨1, h1, by decide⟩
            rw [hf]; simp
          rw [hzero, add_zero]
          have hfirst : liftLin (fBarList ∘ (1 :: ·))
                (shuf (List.replicate p 1) ((2 * b) :: r'.map (2 * ·))) =
              (liftLin fBarList (shuf (List.replicate p 1) ((2 * b) :: r'.map (2 * ·)))).mapDomain
                (fun (q, u) => (q + 1, u)) := by
            rw [mapDomain_liftLin]; rfl
          rw [hfirst]
          have ih1 := ihp (b :: r')
          rw [List.map_cons, fBar] at ih1
          rw [ih1, Finsupp.mapDomain_single]
    rw [hfg, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma fBar_dBarList (l : List ℕ) (hl : IsPosList l) :
    fBar (dBarList l) = dSplitBar (fBarList l) := by
  induction l with
  | nil => simp [dBarList, fBarList, dSplitBar_single, dSplitBarBasis]
  | cons a t ih =>
    cases t with
    | nil =>
      by_cases ha : a % 2 = 0
      · simp [dBarList, fBarList, ha, dSplitBar_single, dSplitBarBasis]
      · by_cases ha1 : a = 1 <;> simp [dBarList, fBarList, ha, ha1, dSplitBar_single, dSplitBarBasis]
    | cons b t' =>
      by_cases ha : a % 2 = 0
      · by_cases hall : (b :: t').all (fun x => decide (x % 2 = 0)) = true
        · have hbt : ∀ x ∈ b :: t', x % 2 = 0 := fun x hx => by
            simpa using List.all_eq_true.mp hall x hx
          have hall_abt : ∀ x ∈ a :: b :: t', x % 2 = 0 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hbt x hx'
          rw [fBarList, if_pos ha, if_pos hall, dSplitBar_single, one_smul, dSplitBarBasis,
            dBarList_map_div_two hall_abt, ← Finsupp.mapDomain_comp, fBar]
          have heq : liftLin fBarList (dBarList (a :: b :: t')) =
              liftLin (fun m => Finsupp.single (0, m.map (· / 2)) 1) (dBarList (a :: b :: t')) := by
            apply liftLin_ext_on
            intro m hm
            have hme := all_even_of_mem_dBarList hall_abt m hm
            cases m with
            | nil => simp [fBarList]
            | cons u v =>
              have hu0 : u % 2 = 0 := hme u (by simp)
              have hv0 : v.all (fun x => decide (x % 2 = 0)) = true := by
                rw [List.all_eq_true]; intro x hx; simp [hme x (by simp [hx])]
              simp [fBarList, hu0, hv0]
          rw [heq]
          exact liftLin_eq_mapDomain (fun _ => rfl) _
        · have hex : ∃ x ∈ b :: t', x % 2 = 1 := by
            have hfalse : (b :: t').all (fun x => decide (x % 2 = 0)) = false := by
              cases h : (b :: t').all (fun x => decide (x % 2 = 0))
              · rfl
              · exact absurd h hall
            rcases List.all_eq_false.mp hfalse with ⟨x, hx, hxne⟩
            exact ⟨x, hx, by simp at hxne; omega⟩
          rw [fBarList, if_pos ha, if_neg hall, map_zero, dBarList, map_add, fBar_single,
            fBar, liftLin_mapDomain]
          have htail0 : liftLin (fBarList ∘ (a :: ·)) (dBarList (b :: t')) = 0 := by
            apply liftLin_eq_zero_on
            intro m hm
            rcases exists_odd_of_mem_dBarList hex m hm with ⟨x, hx, hx1⟩
            simp only [Function.comp_apply, fBarList, if_pos ha]
            have hf : m.all (fun y => decide (y % 2 = 0)) = false := by
              rw [List.all_eq_false]; exact ⟨x, hx, by simp [show x % 2 ≠ 0 by omega]⟩
            rw [hf]; simp
          rw [htail0, add_zero]
          have ha_pos : 0 < a := (isPosList_cons.mp hl).1
          have hb_pos : 0 < b := (isPosList_cons.mp (isPosList_cons.mp hl).2).1
          by_cases hb : b % 2 = 0
          · have hex' : ∃ x ∈ t', x % 2 = 1 := by
              rcases hex with ⟨x, hx, hx1⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · exact ⟨x, hx', hx1⟩
            have hf : t'.all (fun x => decide (x % 2 = 0)) = false := by
              rw [List.all_eq_false]
              rcases hex' with ⟨x, hx, hx1⟩; exact ⟨x, hx, by simp [show x % 2 ≠ 0 by omega]⟩
            rw [fBarList, if_pos (by omega : (a + b) % 2 = 0), hf]; simp
          · rw [fBarList, if_neg (by omega : ¬ (a + b) % 2 = 0),
              if_neg (by omega : a + b ≠ 1), smul_zero]
      · by_cases ha1 : a = 1
        · subst ha1
          rw [fBarList, if_neg ha, if_pos rfl, dBarList, map_add, fBar_single, fBar, liftLin_mapDomain]
          have hb_pos : 0 < b := (isPosList_cons.mp (isPosList_cons.mp hl).2).1
          have hhead0 : gammaCoeff 1 b • fBarList ((1 + b) :: t') = 0 := by
            by_cases hb : b % 2 = 1
            · rw [gammaCoeff_odd_odd (by decide) hb, zero_smul]
            · rw [fBarList, if_neg (by omega : ¬ (1 + b) % 2 = 0),
                if_neg (by omega : 1 + b ≠ 1), smul_zero]
          rw [hhead0, zero_add]
          have htail : liftLin (fBarList ∘ (1 :: ·)) (dBarList (b :: t')) =
              (fBar (dBarList (b :: t'))).mapDomain (fun (p, r) => (p + 1, r)) := by
            rw [fBar, mapDomain_liftLin]; rfl
          rw [htail, ih (isPosList_cons.mp hl).2, dSplitBar, liftLin_mapDomain, mapDomain_liftLin]
          apply congrFun (congrArg DFunLike.coe _)
          congr 1; funext x; rcases x with ⟨p, r⟩
          simp only [Function.comp_apply, dSplitBarBasis, ← Finsupp.mapDomain_comp]; rfl
        · rw [fBarList, if_neg ha, if_neg ha1, map_zero, dBarList, map_add, fBar_single,
            fBar, liftLin_mapDomain]
          have hb_pos : 0 < b := (isPosList_cons.mp (isPosList_cons.mp hl).2).1
          have hhead0 : gammaCoeff a b • fBarList ((a + b) :: t') = 0 := by
            by_cases hb : b % 2 = 1
            · rw [gammaCoeff_odd_odd (by omega) hb, zero_smul]
            · rw [fBarList, if_neg (by omega : ¬ (a + b) % 2 = 0),
                if_neg (by omega : a + b ≠ 1), smul_zero]
          have htail0 : liftLin (fBarList ∘ (a :: ·)) (dBarList (b :: t')) = 0 :=
            liftLin_eq_zero_on (fun _ _ => by simp [Function.comp_apply, fBarList, ha, ha1])
          rw [hhead0, htail0, add_zero]

/-! Module 4: Dualization to Cobar complex and Strong Induction on n -/

abbrev CobarFn := List ℕ → ZMod 2
abbrev SplitCobarFn := SplitBarBasis → ZMod 2

noncomputable def dualMap {α β : Type*} (T : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) :
    (β → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2) where
  toFun φ a := (T (Finsupp.single a 1)).sum (fun b c => c * φ b)
  map_add' φ ψ := by
    funext a
    simp only [Pi.add_apply, mul_add]
    exact Finsupp.sum_add
  map_smul' r φ := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

lemma dualMap_eval {α β : Type*} (T : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2))
    (φ : β → ZMod 2) (a : α) :
    dualMap T φ a = (T (Finsupp.single a 1)).sum (fun b c => c * φ b) := rfl

lemma dualMap_comp_eval {α β γ : Type*}
    (S : (β →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2))
    (T : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2))
    (φ : γ → ZMod 2) (a : α) :
    dualMap (S.comp T) φ a = dualMap T (dualMap S φ) a := by
  simp only [dualMap_eval, LinearMap.comp_apply]
  generalize T (Finsupp.single a 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), hx, hy]
  | single b c =>
    conv_lhs => rw [show Finsupp.single b c = c • Finsupp.single b 1 by simp, map_smul]
    rw [Finsupp.sum_single_index (zero_mul _)]
    simp only [Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (c • S (Finsupp.single b 1)).support ⊆ (S (Finsupp.single b 1)).support :=
      Finsupp.support_smul
    rw [Finset.sum_subset hsub (fun x _ hx => by
      have h0 : (c • S (Finsupp.single b 1)) x = 0 := Finsupp.notMem_support_iff.mp hx
      simp only [Finsupp.smul_apply, smul_eq_mul] at h0
      rw [h0, zero_mul])]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

noncomputable def dCobar : CobarFn →ₗ[ZMod 2] CobarFn := dualMap dBar
noncomputable def dSplitCobar : SplitCobarFn →ₗ[ZMod 2] SplitCobarFn := dualMap dSplitBar
noncomputable def iotaCobar : SplitCobarFn →ₗ[ZMod 2] CobarFn := dualMap fBar
noncomputable def piCobar : CobarFn →ₗ[ZMod 2] SplitCobarFn := dualMap gBar
noncomputable def hCobar (k : ℕ) : CobarFn →ₗ[ZMod 2] CobarFn := dualMap (hBar k)

noncomputable def dPos : CobarFn →ₗ[ZMod 2] CobarFn where
  toFun φ l := open Classical in if IsPosList l then dCobar φ l else 0
  map_add' φ ψ := by
    classical
    funext l; by_cases h : IsPosList l <;> simp [h]
  map_smul' r φ := by
    classical
    funext l; by_cases h : IsPosList l <;> simp [h]

lemma dPos_of_pos (φ : CobarFn) {l : List ℕ} (hl : IsPosList l) : dPos φ l = dCobar φ l := by
  classical simp [dPos, hl]

lemma dPos_of_not_pos (φ : CobarFn) {l : List ℕ} (hl : ¬ IsPosList l) : dPos φ l = 0 := by
  classical simp [dPos, hl]

lemma dPos_dPos (φ : CobarFn) : dPos (dPos φ) = 0 := by
  funext l
  by_cases hl : IsPosList l
  · rw [dPos_of_pos _ hl, dCobar, dualMap_eval]
    have h1 : (dBar (Finsupp.single l 1)).sum (fun m c => c * dPos φ m) =
        (dBar (Finsupp.single l 1)).sum (fun m c => c * dCobar φ m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [dBar_single_one] at hm
      dsimp only
      rw [dPos_of_pos _ (dBarList_support_props hl m hm).1]
    rw [h1]
    change dualMap dBar (dualMap dBar φ) l = 0
    rw [← dualMap_comp_eval]
    simp [dualMap_eval, dBar_comp_dBar]
  · exact dPos_of_not_pos _ hl

lemma piCobar_iotaCobar (ψ : SplitCobarFn) : piCobar (iotaCobar ψ) = ψ := by
  funext x
  change dualMap gBar (dualMap fBar ψ) x = ψ x
  rw [← dualMap_comp_eval]
  simp [dualMap_eval, fBar_comp_gBar]

lemma piCobar_dPos (φ : CobarFn) (p : ℕ) (r : List ℕ) (hr : IsPosList r) :
    piCobar (dPos φ) (p, r) = dSplitCobar (piCobar φ) (p, r) := by
  have h1 : piCobar (dPos φ) (p, r) = piCobar (dCobar φ) (p, r) := by
    simp only [piCobar, dualMap_eval]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [gBar_single, one_smul, gBarBasis] at hl
    have hpos := (shuf_support_props l hl).2.2 (isPosList_replicate_one p) (isPosList_map_two_mul hr)
    dsimp only
    rw [dPos_of_pos _ hpos]
  rw [h1]
  change dualMap gBar (dualMap dBar φ) (p, r) = dualMap dSplitBar (dualMap gBar φ) (p, r)
  rw [← dualMap_comp_eval, ← dualMap_comp_eval]
  simp only [dualMap_eval, LinearMap.comp_apply, dBar_comp_gBar]

lemma dPos_iotaCobar (ψ : SplitCobarFn) {l : List ℕ} (hl : IsPosList l) :
    dPos (iotaCobar ψ) l = iotaCobar (dSplitCobar ψ) l := by
  rw [dPos_of_pos _ hl]
  change dualMap dBar (dualMap fBar ψ) l = dualMap fBar (dualMap dSplitBar ψ) l
  rw [← dualMap_comp_eval, ← dualMap_comp_eval]
  simp only [dualMap_eval, LinearMap.comp_apply, dBar_single_one, fBar_dBarList l hl, fBar_single_one]

lemma cobar_homotopy (k : ℕ) (φ : CobarFn) {l : List ℕ} (hl : IsPosList l) (hlen : l.length = k) :
    hCobar k (dPos φ) l + (match k with | 0 => 0 | k' + 1 => dPos (hCobar k' φ) l) =
      φ l + iotaCobar (piCobar φ) l := by
  have h1 : hCobar k (dPos φ) l = hCobar k (dCobar φ) l := by
    simp only [hCobar, dualMap_eval]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hBar, liftLin_single_one] at hm
    have hm_pos : IsPosList m :=
      support_liftLin_subset (P := IsPosList) (fun x hx => by
        have hxpos := (hE_support_props k 0 l hl hlen x hx).1
        rcases x with ⟨b0, u⟩
        cases b0 with
        | zero =>
          intro y hy
          have heq : y = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
          subst heq; exact hxpos
        | succ _ => intro y hy; simp [augBasis] at hy) m hm
    dsimp only
    rw [dPos_of_pos _ hm_pos]
  rw [h1]
  cases k with
  | zero =>
    dsimp only
    rw [add_zero]
    have hbar := dBar_hBar_add_hBar_dBar 0 l hl hlen
    dsimp only at hbar; rw [add_zero] at hbar
    have hL : hCobar 0 (dCobar φ) l = (dBar (hBar 0 (Finsupp.single l 1))).sum (fun m c => c * φ m) := by
      change dualMap (hBar 0) (dualMap dBar φ) l = _
      rw [← dualMap_comp_eval]; rfl
    have hR : φ l + iotaCobar (piCobar φ) l =
        (Finsupp.single l 1 + gBar (fBar (Finsupp.single l 1))).sum (fun m c => c * φ m) := by
      rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), one_mul]
      congr 1
      change dualMap fBar (dualMap gBar φ) l = _
      rw [← dualMap_comp_eval]; rfl
    rw [hL, hR, hbar]
  | succ k' =>
    dsimp only
    rw [dPos_of_pos _ hl]
    have hbar := dBar_hBar_add_hBar_dBar (k' + 1) l hl hlen
    dsimp only at hbar
    have hL : hCobar (k' + 1) (dCobar φ) l + dCobar (hCobar k' φ) l =
        (dBar (hBar (k' + 1) (Finsupp.single l 1)) + hBar k' (dBar (Finsupp.single l 1))).sum
          (fun m c => c * φ m) := by
      rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      congr 1
      · change dualMap (hBar (k' + 1)) (dualMap dBar φ) l = _
        rw [← dualMap_comp_eval]; rfl
      · change dualMap dBar (dualMap (hBar k') φ) l = _
        rw [← dualMap_comp_eval]; rfl
    have hR : φ l + iotaCobar (piCobar φ) l =
        (Finsupp.single l 1 + gBar (fBar (Finsupp.single l 1))).sum (fun m c => c * φ m) := by
      rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), one_mul]
      congr 1
      change dualMap fBar (dualMap gBar φ) l = _
      rw [← dualMap_comp_eval]; rfl
    rw [hL, hR, hbar]

/-! Strong induction on n for the cobar kernel decomposition -/

def IsComp (k n : ℕ) (l : List ℕ) : Prop := l.length = k ∧ IsPosList l ∧ l.sum = n
def IsPow2List (l : List ℕ) : Prop := (∀ x ∈ l, ∃ r : ℕ, x = 2 ^ r) ∧ l.Pairwise (· ≤ ·)

def cobarSpace (k n : ℕ) : Submodule (ZMod 2) CobarFn where
  carrier := {φ | ∀ l, φ l ≠ 0 → IsComp k n l}
  zero_mem' := fun _ h => absurd rfl h
  add_mem' := fun {a b} h1 h2 l hl => by
    by_cases ha : a l = 0
    · exact h2 l (by intro hb; apply hl; simp [ha, hb])
    · exact h1 l ha
  smul_mem' := fun c _ h l hl => h l (fun h0 => hl (by simp [h0]))

def cobarPow2 (k n : ℕ) : Submodule (ZMod 2) CobarFn where
  carrier := {φ | ∀ l, φ l ≠ 0 → IsComp k n l ∧ IsPow2List l}
  zero_mem' := fun _ h => absurd rfl h
  add_mem' := fun {a b} h1 h2 l hl => by
    by_cases ha : a l = 0
    · exact h2 l (by intro hb; apply hl; simp [ha, hb])
    · exact h1 l ha
  smul_mem' := fun c _ h l hl => h l (fun h0 => hl (by simp [h0]))

lemma cobarPow2_le_cobarSpace (k n : ℕ) : cobarPow2 k n ≤ cobarSpace k n :=
  fun _ hφ l hl => (hφ l hl).1

lemma dPos_maps_cobarSpace {k n : ℕ} {φ : CobarFn} (hφ : φ ∈ cobarSpace k n) :
    dPos φ ∈ cobarSpace (k + 1) n := by
  intro l hl
  by_cases hpos : IsPosList l
  · rw [dPos_of_pos _ hpos, dCobar, dualMap_eval, dBar_single_one] at hl
    have hex : ∃ m ∈ (dBarList l).support, φ m ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hl
      apply Finset.sum_eq_zero
      intro m hm; simp [hnone m hm]
    rcases hex with ⟨m, hm, hfm⟩
    rcases hφ m hfm with ⟨hm_len, _, hm_sum⟩
    have hprops := dBarList_support_props hpos m hm
    exact ⟨by omega, hpos, by omega⟩
  · exact absurd (dPos_of_not_pos φ hpos) hl

lemma dBarList_apply_pow2 {l m : List ℕ} (hl : IsPosList l) (hm : ∀ x ∈ m, ∃ r : ℕ, x = 2 ^ r) :
    dBarList l m = 0 := by
  induction l generalizing m with
  | nil => simp [dBarList]
  | cons a t ih =>
    cases t with
    | nil => simp [dBarList]
    | cons b t' =>
      rw [dBarList, Finsupp.add_apply]
      have h1 : (Finsupp.single ((a + b) :: t') (gammaCoeff a b)) m = 0 := by
        by_cases heq : (a + b) :: t' = m
        · subst heq
          rcases hm (a + b) List.mem_cons_self with ⟨r, hr⟩
          have ha : 0 < a := (isPosList_cons.mp hl).1
          have hb : 0 < b := (isPosList_cons.mp (isPosList_cons.mp hl).2).1
          rw [gammaCoeff_pow2_eq_zero ha hb hr, Finsupp.single_zero, Finsupp.zero_apply]
        · exact Finsupp.single_eq_of_ne (Ne.symm heq)
      have h2 : ((dBarList (b :: t')).mapDomain (a :: ·)) m = 0 := by
        cases m with
        | nil =>
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
        | cons u m' =>
          by_cases hau : a = u
          · subst hau
            rw [Finsupp.mapDomain_apply (List.cons_injective (a := a))]
            exact ih (isPosList_cons.mp hl).2 (fun x hx => hm x (List.mem_cons_of_mem _ hx))
          · rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; exact hau (List.cons.inj h).1
      rw [h1, h2, add_zero]

lemma cobarPow2_le_ker {k n : ℕ} {φ : CobarFn} (hφ : φ ∈ cobarPow2 k n) : dPos φ = 0 := by
  funext l
  by_cases hpos : IsPosList l
  · rw [dPos_of_pos _ hpos, dCobar, dualMap_eval, dBar_single_one]
    apply Finset.sum_eq_zero
    intro m hm
    by_cases hfm : φ m = 0
    · simp [hfm]
    · have hpow := (hφ m hfm).2.1
      have hz := dBarList_apply_pow2 hpos hpow
      exact absurd hz (Finsupp.mem_support_iff.mp hm)
  · exact dPos_of_not_pos φ hpos

noncomputable def sliceSplit (p : ℕ) (ψ : SplitCobarFn) : CobarFn := fun r => ψ (p, r)

noncomputable def embedSplit (p : ℕ) (η : CobarFn) : SplitCobarFn :=
  fun x => if x.1 = p then η x.2 else 0

lemma dSplitCobar_eval (ψ : SplitCobarFn) (p : ℕ) (r : List ℕ) :
    dSplitCobar ψ (p, r) = dCobar (sliceSplit p ψ) r := by
  simp only [dSplitCobar, dCobar, dualMap_eval, dSplitBar_single, one_smul, dSplitBarBasis,
    dBar_single_one, sliceSplit]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

lemma fBarList_eq_single_iff (l : List ℕ) (p : ℕ) (r : List ℕ) :
    fBarList l = Finsupp.single (p, r) 1 ↔ l = List.replicate p 1 ++ r.map (2 * ·) := by
  induction l generalizing p r with
  | nil =>
    simp only [fBarList]
    constructor
    · intro h
      have h1 : (Finsupp.single (0, ([] : List ℕ)) (1 : ZMod 2)) (p, r) =
          (Finsupp.single (p, r) (1 : ZMod 2)) (p, r) := congrFun (congrArg DFunLike.coe h) (p, r)
      rw [Finsupp.single_eq_same] at h1
      by_cases heq : (0, ([] : List ℕ)) = (p, r)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      · rw [Finsupp.single_eq_of_ne (Ne.symm heq)] at h1; exact absurd h1 (by decide)
    · intro h
      have hp : p = 0 := by
        have := congrArg List.length h; simp at this; omega
      have hr : r = [] := by
        have := congrArg List.length h; simp [hp] at this; exact List.eq_nil_of_length_eq_zero this.symm
      subst hp; subst hr; rfl
  | cons a t ih =>
    constructor
    · intro h
      rw [fBarList] at h
      split_ifs at h with ha ht ha1
      · have h1 : (Finsupp.single (0, (a :: t).map (· / 2)) (1 : ZMod 2)) (p, r) = 1 := by
          rw [h, Finsupp.single_eq_same]
        by_cases heq : (0, (a :: t).map (· / 2)) = (p, r)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [List.replicate_zero, List.nil_append]
          have hall : ∀ x ∈ a :: t, x % 2 = 0 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · simpa using List.all_eq_true.mp ht x hx'
          exact (map_two_mul_div_two hall).symm
        · rw [Finsupp.single_eq_of_ne (Ne.symm heq)] at h1; exact absurd h1 (by decide)
      · have h1 : (0 : ZMod 2) = 1 := by
          have := congrFun (congrArg DFunLike.coe h) (p, r); simpa using this
        exact absurd h1 (by decide)
      · subst ha1
        have h1 : ((fBarList t).mapDomain (fun (q, u) => (q + 1, u))) (p, r) = 1 := by
          rw [h, Finsupp.single_eq_same]
        cases p with
        | zero =>
          rw [Finsupp.mapDomain_of_notMem_range] at h1
          · exact absurd h1 (by decide)
          · rintro ⟨⟨q, u⟩, hq⟩; simp at hq
        | succ p' =>
          have hinj : Function.Injective (fun x : SplitBarBasis => match x with | (q, u) => (q + 1, u)) := by
            rintro ⟨q1, u1⟩ ⟨q2, u2⟩ hq; simp at hq; exact Prod.ext hq.1 hq.2
          have hft : fBarList t = Finsupp.single (p', r) 1 := by
            ext ⟨q, u⟩
            have hq := congrFun (congrArg DFunLike.coe h) (q + 1, u)
            rw [Finsupp.mapDomain_apply hinj (a := (q, u))] at hq
            rw [hq]
            by_cases hqu : (p', r) = (q, u)
            · rcases Prod.mk.inj hqu with ⟨rfl, rfl⟩; simp
            · rw [Finsupp.single_eq_of_ne (Ne.symm hqu), Finsupp.single_eq_of_ne]
              intro heq; apply hqu; simp at heq; exact Prod.ext heq.1.symm heq.2.symm
          rw [(ih p' r).mp hft, List.replicate_succ, List.cons_append]
      · have h1 : (0 : ZMod 2) = 1 := by
          have := congrFun (congrArg DFunLike.coe h) (p, r); simpa using this
        exact absurd h1 (by decide)
    · intro h
      cases p with
      | zero =>
        simp only [List.replicate_zero, List.nil_append] at h
        cases r with
        | nil => simp at h
        | cons b r' =>
          simp only [List.map_cons, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hall : (r'.map (2 * ·)).all (fun x => decide (x % 2 = 0)) = true := by
            rw [List.all_eq_true]; intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; simp
          rw [fBarList, if_pos (by omega), if_pos hall, ← List.map_cons, map_div_two_two_mul]
      | succ p' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [fBarList, if_neg (by decide), if_pos rfl, (ih p' r).mpr rfl, Finsupp.mapDomain_single]

lemma fBarList_cases (l : List ℕ) :
    fBarList l = 0 ∨ ∃ p r, fBarList l = Finsupp.single (p, r) 1 := by
  induction l with
  | nil => exact Or.inr ⟨0, [], rfl⟩
  | cons a t ih =>
    rw [fBarList]
    split_ifs with ha ht ha1
    · exact Or.inr ⟨0, (a :: t).map (· / 2), rfl⟩
    · exact Or.inl rfl
    · rcases ih with h0 | ⟨p, r, hr⟩
      · rw [h0, Finsupp.mapDomain_zero]; exact Or.inl rfl
      · rw [hr, Finsupp.mapDomain_single]; exact Or.inr ⟨p + 1, r, rfl⟩
    · exact Or.inl rfl

lemma iotaCobar_embed_eval (p : ℕ) (η : CobarFn) (l : List ℕ) :
    iotaCobar (embedSplit p η) l =
      open Classical in
      if h : ∃ r, l = List.replicate p 1 ++ r.map (2 * ·) then η h.choose else 0 := by
  classical
  simp only [iotaCobar, dualMap_eval, fBar_single_one]
  rcases fBarList_cases l with h0 | ⟨q, r, hqr⟩
  · rw [h0, Finsupp.sum_zero_index]
    split_ifs with hex
    · rcases hex with ⟨r', hr'⟩
      have h1 := (fBarList_eq_single_iff l p r').mpr hr'
      rw [h0] at h1
      have h2 : (0 : ZMod 2) = 1 := by
        have := congrFun (congrArg DFunLike.coe h1) (p, r'); simpa using this
      exact absurd h2 (by decide)
    · rfl
  · rw [hqr, Finsupp.sum_single_index (zero_mul _), one_mul]
    have hl : l = List.replicate q 1 ++ r.map (2 * ·) := (fBarList_eq_single_iff l q r).mp hqr
    by_cases hqp : q = p
    · subst hqp
      have hex : ∃ r' : List ℕ, l = List.replicate q 1 ++ r'.map (2 * ·) := ⟨r, hl⟩
      rw [dif_pos hex, embedSplit, if_pos rfl]
      have huniq : hex.choose = r := by
        have h1 := (fBarList_eq_single_iff l q hex.choose).mpr hex.choose_spec
        rw [hqr] at h1
        have h2 : (Finsupp.single (q, r) (1 : ZMod 2)) (q, hex.choose) = 1 := by
          rw [h1, Finsupp.single_eq_same]
        by_contra hne
        rw [Finsupp.single_eq_of_ne (fun h => hne (Prod.mk.inj h).2)] at h2
        exact absurd h2 (by decide)
      rw [huniq]
    · rw [embedSplit, if_neg hqp]
      split_ifs with hex
      · exfalso
        have h1 := (fBarList_eq_single_iff l p hex.choose).mpr hex.choose_spec
        rw [hqr] at h1
        have h2 : (Finsupp.single (q, r) (1 : ZMod 2)) (p, hex.choose) = 1 := by
          rw [h1, Finsupp.single_eq_same]
        rw [Finsupp.single_eq_of_ne (fun h => hqp (Prod.mk.inj h).1.symm)] at h2
        exact absurd h2 (by decide)
      · rfl

lemma sliceSplit_piCobar_mem {k n : ℕ} {φ : CobarFn} (hφ : φ ∈ cobarSpace k n) (p : ℕ) :
    ∀ r, sliceSplit p (piCobar φ) r ≠ 0 →
      p + r.length = k ∧ IsPosList r ∧ p + 2 * r.sum = n := by
  intro r hr
  simp only [sliceSplit, piCobar, dualMap_eval, gBar_single, one_smul, gBarBasis] at hr
  have hex : ∃ l ∈ (shuf (List.replicate p 1) (r.map (2 * ·))).support, φ l ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hr
    apply Finset.sum_eq_zero; intro l hl; simp [hnone l hl]
  rcases hex with ⟨l, hl, hfl⟩
  have hcomp := hφ l hfl
  have hsh := shuf_support_props l hl
  have hsum_rep : (List.replicate p 1).sum = p := by simp
  have hsum_map := sum_map_two_mul r
  have hlen_rep : (List.replicate p 1).length = p := by simp
  have hlen_map : (r.map (2 * ·)).length = r.length := by simp
  have hr_pos : IsPosList r := by
    intro x hx
    have h2x : 2 * x ∈ r.map (2 * ·) := List.mem_map_of_mem hx
    -- Show 2 * x ∈ l (since l is a shuffle of replicate p 1 and r.map (2 * ·))
    have hmem_right : ∀ (L R : List ℕ) (y : ℕ), y ∈ R → ∀ m ∈ (shuf L R).support, y ∈ m := by
      intro L
      induction L with
      | nil =>
        intro R y hy m hm; rw [shuf_nil_left] at hm
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm); subst this; exact hy
      | cons a L' ihL =>
        intro R y hy
        induction R with
        | nil => cases hy
        | cons b R' ihR =>
          intro m hm; rw [shuf_cons_cons] at hm
          rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
          · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨u, hu, rfl⟩
            exact List.mem_cons_of_mem _ (ihL (b :: R') y hy u hu)
          · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨u, hu, rfl⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ihR hy' u hu)
    have h2xl : 2 * x ∈ l := hmem_right _ _ _ h2x l hl
    have hpos2x := hcomp.2.1 (2 * x) h2xl
    omega
  rcases hcomp with ⟨hl_len, _, hl_sum⟩
  exact ⟨by omega, hr_pos, by omega⟩

lemma isPow2List_split (l : List ℕ) (hl : IsPow2List l) :
    ∃ p r, l = List.replicate p 1 ++ r.map (2 * ·) ∧ IsPow2List r := by
  induction l with
  | nil => exact ⟨0, [], rfl, ⟨(fun _ h => by cases h), List.Pairwise.nil⟩⟩
  | cons a t ih =>
    rcases hl with ⟨hpow, hpair⟩
    have hpair_t : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hle_t : ∀ y ∈ t, a ≤ y := (List.pairwise_cons.mp hpair).1
    have hpow_t : ∀ x ∈ t, ∃ r : ℕ, x = 2 ^ r := fun x hx => hpow x (List.mem_cons_of_mem _ hx)
    rcases hpow a List.mem_cons_self with ⟨e, rfl⟩
    cases e with
    | zero =>
      rcases ih ⟨hpow_t, hpair_t⟩ with ⟨p, r, ht, hr⟩
      exact ⟨p + 1, r, by rw [ht, List.replicate_succ, List.cons_append]; rfl, hr⟩
    | succ e' =>
      -- All elements of t are ≥ 2^(e'+1) ≥ 2, so all are even powers of 2!
      have hge2 : ∀ x ∈ (2 ^ (e' + 1) :: t), ∃ s : ℕ, x = 2 * 2 ^ s := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨e', by rw [pow_succ, mul_comm]⟩
        · rcases hpow_t x hx' with ⟨s, rfl⟩
          have hle := hle_t (2 ^ s) hx'
          cases s with
          | zero =>
            have : 2 ≤ 2 ^ (e' + 1) := by rw [pow_succ]; have := Nat.one_le_pow e' 2 (by decide); omega
            omega
          | succ s' => exact ⟨s', by rw [pow_succ, mul_comm]⟩
      refine ⟨0, (2 ^ (e' + 1) :: t).map (· / 2), ?_, ?_, ?_⟩
      · simp only [List.replicate_zero, List.nil_append]
        have hev : ∀ x ∈ 2 ^ (e' + 1) :: t, x % 2 = 0 := fun x hx => by
          rcases hge2 x hx with ⟨s, rfl⟩; omega
        exact (map_two_mul_div_two hev).symm
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases hge2 x hx with ⟨s, rfl⟩
        exact ⟨s, by simp⟩
      · exact hpair.map (· / 2) (fun _ _ h => Nat.div_le_div_right h)

lemma isPow2List_replicate_append_two_mul (p : ℕ) {r : List ℕ} (hr : IsPow2List r) :
    IsPow2List (List.replicate p 1 ++ r.map (2 * ·)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rw [List.mem_replicate] at h1; exact ⟨0, by omega⟩
    · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
      rcases hr.1 y hy with ⟨s, rfl⟩
      exact ⟨s + 1, by rw [pow_succ, mul_comm]⟩
  · rw [List.pairwise_append]
    refine ⟨?_, hr.2.map (2 * ·) (fun _ _ h => by omega), ?_⟩
    · induction p with
      | zero => exact List.Pairwise.nil
      | succ p ihp =>
        rw [List.replicate_succ, List.pairwise_cons]
        exact ⟨fun y hy => by rw [List.mem_replicate] at hy; omega, ihp⟩
    · intro x hx y hy
      rw [List.mem_replicate] at hx
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      rcases hr.1 z hz with ⟨s, rfl⟩
      have := Nat.one_le_pow s 2 (by decide)
      omega

lemma cobar_decomp : ∀ n : ℕ, 1 ≤ n →
    (∀ φ ∈ cobarSpace 1 n, dPos φ = 0 → φ ∈ cobarPow2 1 n) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ φ ∈ cobarSpace (k + 1) n, dPos φ = 0 →
        ∃ α ∈ cobarSpace k n, ∃ ξ ∈ cobarPow2 (k + 1) n, φ = dPos α + ξ) ∧
      (∀ α ∈ cobarSpace k n, dPos α ∈ cobarPow2 (k + 1) n → dPos α = 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    -- Helper: decompose any φ ∈ cobarSpace k n (k ≥ 1) with dPos φ = 0 via one-bit homotopy!
    have hsplit : ∀ k : ℕ, 1 ≤ k → ∀ φ ∈ cobarSpace k n, dPos φ = 0 →
        (k = 1 → φ ∈ cobarPow2 1 n) ∧
        (∀ k', k = k' + 1 → 1 ≤ k' →
          ∃ α ∈ cobarSpace k' n, ∃ ξ ∈ cobarPow2 (k' + 1) n, φ = dPos α + ξ) := by
      intro k hk φ hφ hdφ
      -- Express iotaCobar (piCobar φ) as sum over p ∈ range (k + 1) of iotaCobar (embedSplit p (sliceSplit p (piCobar φ)))!
      have hsum_iota : ∀ l, iotaCobar (piCobar φ) l =
          ∑ p ∈ Finset.range (k + 1), iotaCobar (embedSplit p (sliceSplit p (piCobar φ))) l := by
        intro l
        rw [← Finset.sum_apply, ← map_sum]
        -- Check piCobar φ agrees with sum on every (q, r) with q ≤ k (and vanishes for q > k)!
        have hpi_eq : piCobar φ = ∑ p ∈ Finset.range (k + 1), embedSplit p (sliceSplit p (piCobar φ)) := by
          funext ⟨q, r⟩
          rw [Finset.sum_apply]
          by_cases hqk : q < k + 1
          · rw [Finset.sum_eq_single q]
            · simp [embedSplit, sliceSplit]
            · intro p _ hpq; simp [embedSplit, hpq.symm]
            · intro hq; exact absurd (Finset.mem_range.mpr hqk) hq
          · rw [Finset.sum_eq_zero (fun p hp => by
              simp [embedSplit, show q ≠ p by have := Finset.mem_range.mp hp; omega])]
            by_contra hne
            have hp := sliceSplit_piCobar_mem hφ q r hne
            omega
        conv_lhs => rw [hpi_eq]
      -- For each p ∈ range (k + 1), decompose iotaCobar (embedSplit p (sliceSplit p (piCobar φ)))!
      have hpiece : ∀ p ∈ Finset.range (k + 1),
          (k = 1 → iotaCobar (embedSplit p (sliceSplit p (piCobar φ))) ∈ cobarPow2 1 n) ∧
          (∀ k', k = k' + 1 → 1 ≤ k' →
            ∃ α ∈ cobarSpace k' n, ∃ ξ ∈ cobarPow2 (k' + 1) n,
              iotaCobar (embedSplit p (sliceSplit p (piCobar φ))) = dPos α + ξ) := by
        intro p hp
        have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        set ψp := sliceSplit p (piCobar φ)
        -- If ψp = 0, trivial!
        by_cases hzero : ψp = 0
        · have hi0 : iotaCobar (embedSplit p ψp) = 0 := by
            have he0 : embedSplit p ψp = 0 := by funext x; simp [embedSplit, hzero]
            rw [he0, map_zero]
          rw [hi0]
          exact ⟨fun _ => Submodule.zero_mem _, fun k' _ _ => ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩⟩
        · have hexr : ∃ r, ψp r ≠ 0 := by
            by_contra hall; push Not at hall; exact hzero (funext hall)
          rcases hexr with ⟨r0, hr0⟩
          have hprops0 := sliceSplit_piCobar_mem hφ p r0 hr0
          -- Two cases: p = k (so r = [] and p = n) vs p < k (so n' = (n - p)/2 ≥ 1 and n' < n!)
          by_cases hpeq : p = k
          · -- Every r with ψp r ≠ 0 has r.length = 0, so r = [], and p = n!
            have hmem : iotaCobar (embedSplit p ψp) ∈ cobarPow2 k n := by
              intro l hl
              rw [iotaCobar_embed_eval] at hl
              split_ifs at hl with hex
              · have hpr := sliceSplit_piCobar_mem hφ p hex.choose hl
                have hrnil : hex.choose = [] := List.eq_nil_of_length_eq_zero (by omega)
                rw [hrnil] at hpr
                have hl_eq : l = List.replicate p 1 := by simpa [hrnil] using hex.choose_spec
                rw [hl_eq]
                refine ⟨⟨by simp [hpeq], isPosList_replicate_one p, by simp at hpr ⊢; omega⟩, ?_⟩
                simpa using isPow2List_replicate_append_two_mul p
                  (r := []) ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
              · exact absurd rfl hl
            exact ⟨fun hk1 => by subst hk1; exact hmem,
              fun k' hk' _ => ⟨0, Submodule.zero_mem _, iotaCobar (embedSplit p ψp),
                by subst hk'; exact hmem, by simp⟩⟩
          · -- p < k! Let k1 = k - p ≥ 1, n1 = (n - p) / 2!
            have hk1_pos : 1 ≤ k - p := by omega
            have h2div : 2 * r0.sum = n - p := by omega
            have hn1_pos : 1 ≤ (n - p) / 2 := by
              cases r0 with
              | nil => simp at hprops0; omega
              | cons c t =>
                have hc : 0 < c := (isPosList_cons.mp hprops0.2.1).1
                simp only [List.sum_cons] at h2div
                omega
            have hn1_lt : (n - p) / 2 < n := by omega
            have hψp_mem : ψp ∈ cobarSpace (k - p) ((n - p) / 2) := by
              intro r hr
              have hpr := sliceSplit_piCobar_mem hφ p r hr
              exact ⟨by omega, hpr.2.1, by omega⟩
            have hdψp : dPos ψp = 0 := by
              funext r
              by_cases hrpos : IsPosList r
              · rw [dPos_of_pos _ hrpos, ← dSplitCobar_eval, ← piCobar_dPos φ p r hrpos, hdφ,
                  map_zero]; rfl
              · exact dPos_of_not_pos _ hrpos
            -- Helper: iotaCobar (embedSplit p _) maps cobarSpace (m) ((n-p)/2) into cobarSpace (p + m) n
            -- and cobarPow2 (k - p) ((n-p)/2) into cobarPow2 k n!
            have hiota_space : ∀ m, ∀ η ∈ cobarSpace m ((n - p) / 2),
                iotaCobar (embedSplit p η) ∈ cobarSpace (p + m) n := by
              intro m η hη l hl
              rw [iotaCobar_embed_eval] at hl
              split_ifs at hl with hex
              · have hc := hη hex.choose hl
                rw [hex.choose_spec]
                refine ⟨by simp [hc.1], ?_, ?_⟩
                · intro x hx
                  rcases List.mem_append.mp hx with h1 | h2
                  · exact isPosList_replicate_one p x h1
                  · exact isPosList_map_two_mul hc.2.1 x h2
                · simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
                    sum_map_two_mul, hc.2.2]
                  omega
              · exact absurd rfl hl
            have hiota_pow2 : ∀ ξ ∈ cobarPow2 (k - p) ((n - p) / 2),
                iotaCobar (embedSplit p ξ) ∈ cobarPow2 k n := by
              intro ξ hξ l hl
              rw [iotaCobar_embed_eval] at hl
              split_ifs at hl with hex
              · have hc := hξ hex.choose hl
                have hsp := hiota_space (k - p) ξ (cobarPow2_le_cobarSpace _ _ hξ) l (by
                  rw [iotaCobar_embed_eval, dif_pos hex]; exact hl)
                rw [show p + (k - p) = k by omega] at hsp
                exact ⟨hsp, by rw [hex.choose_spec]; exact isPow2List_replicate_append_two_mul p hc.2⟩
              · exact absurd rfl hl
            have hih := ih ((n - p) / 2) hn1_lt hn1_pos
            by_cases hk1_eq1 : k - p = 1
            · have hψp1 : ψp ∈ cobarSpace 1 ((n - p) / 2) := by rwa [← hk1_eq1]
              have hψp_pow2 : ψp ∈ cobarPow2 (k - p) ((n - p) / 2) := by
                rw [hk1_eq1]; exact hih.1 ψp hψp1 hdψp
              have hmem := hiota_pow2 ψp hψp_pow2
              exact ⟨fun hk1 => by subst hk1; exact hmem,
                fun k' hk' _ => ⟨0, Submodule.zero_mem _, iotaCobar (embedSplit p ψp),
                  by subst hk'; exact hmem, by simp⟩⟩
            · -- k - p ≥ 2! So k ≥ 2 as well!
              have hk1_ge2 : 1 ≤ k - p - 1 := by omega
              have hk1_succ : (k - p - 1) + 1 = k - p := by omega
              have hψp_s : ψp ∈ cobarSpace ((k - p - 1) + 1) ((n - p) / 2) := by rwa [hk1_succ]
              rcases (hih.2 (k - p - 1) hk1_ge2).1 ψp hψp_s hdψp with ⟨αp, hαp, ξp, hξp, hdecomp⟩
              -- Lift αp and ξp via iotaCobar (embedSplit p _)
              have hlift_d : dPos (iotaCobar (embedSplit p αp)) = iotaCobar (embedSplit p (dPos αp)) := by
                funext l
                by_cases hpos : IsPosList l
                · rw [dPos_iotaCobar _ hpos]
                  simp only [iotaCobar, dualMap_eval, fBar_single_one]
                  rcases fBarList_cases l with h0 | ⟨q, r, hqr⟩
                  · simp [h0]
                  · rw [hqr, Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
                      one_mul, one_mul, dSplitCobar_eval]
                    by_cases hqp : q = p
                    · subst hqp
                      have hl_eq : l = List.replicate q 1 ++ r.map (2 * ·) :=
                        (fBarList_eq_single_iff l q r).mp hqr
                      have hr_pos : IsPosList r := by
                        intro x hx
                        have h2x : 2 * x ∈ l := by
                          rw [hl_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hx)
                        have := hpos (2 * x) h2x; omega
                      have hslice : sliceSplit q (embedSplit q αp) = αp := by
                        funext u; simp [sliceSplit, embedSplit]
                      rw [hslice, embedSplit, if_pos rfl, dPos_of_pos _ hr_pos]
                    · have hslice0 : sliceSplit q (embedSplit p αp) = 0 := by
                        funext u; simp [sliceSplit, embedSplit, hqp]
                      rw [hslice0, map_zero, Pi.zero_apply, embedSplit, if_neg hqp]
                · rw [dPos_of_not_pos _ hpos]
                  symm
                  rw [iotaCobar_embed_eval]
                  split_ifs with hex
                  · by_contra hne
                    have hd_mem := dPos_maps_cobarSpace hαp hex.choose hne
                    apply hpos
                    rw [hex.choose_spec]
                    intro x hx
                    rcases List.mem_append.mp hx with h1 | h2
                    · exact isPosList_replicate_one p x h1
                    · exact isPosList_map_two_mul hd_mem.2.1 x h2
                  · rfl
              refine ⟨fun hk1 => by omega, fun k' hk' _ => ?_⟩
              refine ⟨iotaCobar (embedSplit p αp), ?_, iotaCobar (embedSplit p ξp), ?_, ?_⟩
              · have hm := hiota_space (k - p - 1) αp hαp
                rwa [show p + (k - p - 1) = k' by omega] at hm
              · have hm := hiota_pow2 ξp (by rwa [← hk1_succ])
                rwa [← hk']
              · rw [hlift_d, ← map_add]
                congr 1; funext ⟨q, r⟩
                simp only [embedSplit, Pi.add_apply]
                by_cases hqp : q = p
                · simp [hqp, hdecomp]
                · simp [hqp]
      -- Combine homotopy with sum of pieces!
      refine ⟨fun hk1 => ?_, fun k' hk' hk'_pos => ?_⟩
      · -- k = 1! Homotopy gives φ = iotaCobar (piCobar φ) (since hCobar 0 = 0 and dPos φ = 0)!
        have hφ_eq : φ = iotaCobar (piCobar φ) := by
          funext l
          by_cases hpos : IsPosList l
          · by_cases hlen : l.length = 1
            · have hh := cobar_homotopy 1 φ hpos hlen
              dsimp only at hh
              have hh0 : hCobar 0 φ = 0 := by
                funext m; simp [hCobar, dualMap_eval, hBar, hE, liftLin_single_one]
              rw [hdφ, map_zero, Pi.zero_apply, hh0, map_zero, Pi.zero_apply, add_zero] at hh
              exact zmod2_eq_of_add_eq_zero hh.symm
            · have hφ0 : φ l = 0 := by
                by_contra hne; exact hlen (by rw [← hk1]; exact (hφ l hne).1)
              have hi0 : iotaCobar (piCobar φ) l = 0 := by
                rw [hsum_iota]
                apply Finset.sum_eq_zero
                intro p hp
                by_contra hne
                exact hlen ((hpiece p hp).1 hk1 l hne).1.1
              rw [hφ0, hi0]
          · have hφ0 : φ l = 0 := by
              by_contra hne; exact hpos (hφ l hne).2.1
            have hi0 : iotaCobar (piCobar φ) l = 0 := by
              rw [hsum_iota]
              apply Finset.sum_eq_zero
              intro p hp
              by_contra hne
              exact hpos ((hpiece p hp).1 hk1 l hne).1.2.1
            rw [hφ0, hi0]
        rw [hφ_eq]
        have hsum_fn : iotaCobar (piCobar φ) =
            ∑ p ∈ Finset.range (k + 1), iotaCobar (embedSplit p (sliceSplit p (piCobar φ))) := by
          funext l; rw [hsum_iota, Finset.sum_apply]
        rw [hsum_fn]
        exact Submodule.sum_mem _ (fun p hp => (hpiece p hp).1 hk1)
      · -- k = k' + 1 with k' ≥ 1!
        -- First sum up the pieces for iotaCobar (piCobar φ) = dPos α1 + ξ1!
        have hex_sum : ∃ α1 ∈ cobarSpace k' n, ∃ ξ1 ∈ cobarPow2 (k' + 1) n,
            iotaCobar (piCobar φ) = dPos α1 + ξ1 := by
          have hfin : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ Finset.range (k + 1)) →
              ∃ α1 ∈ cobarSpace k' n, ∃ ξ1 ∈ cobarPow2 (k' + 1) n,
                (∑ p ∈ s, iotaCobar (embedSplit p (sliceSplit p (piCobar φ)))) = dPos α1 + ξ1 := by
            classical
            intro s
            induction s using Finset.induction with
            | empty =>
              intro _; exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
            | insert p s' hps ihs =>
              intro hs
              rcases ihs (fun q hq => hs q (Finset.mem_insert_of_mem hq)) with ⟨αs, hαs, ξs, hξs, heqs⟩
              rcases (hpiece p (hs p (Finset.mem_insert_self _ _))).2 k' hk' hk'_pos with
                ⟨αp, hαp, ξp, hξp, heqp⟩
              refine ⟨αp + αs, Submodule.add_mem _ hαp hαs, ξp + ξs, Submodule.add_mem _ hξp hξs, ?_⟩
              rw [Finset.sum_insert hps, heqp, heqs, map_add]; abel
          rcases hfin (Finset.range (k + 1)) (fun _ h => h) with ⟨α1, hα1, ξ1, hξ1, heq⟩
          refine ⟨α1, hα1, ξ1, hξ1, ?_⟩
          funext l; rw [hsum_iota, ← Finset.sum_apply, heq]
        rcases hex_sum with ⟨α1, hα1, ξ1, hξ1, hiota_eq⟩
        -- Define α0 := restrict hCobar k' φ to IsComp k' n!
        let α0 : CobarFn := fun m => open Classical in if IsComp k' n m then hCobar k' φ m else 0
        have hα0 : α0 ∈ cobarSpace k' n := by
          intro m hm; classical
          by_contra hnc; apply hm; simp [α0, hnc]
        -- Show φ = dPos (α0 + α1) + ξ1!
        refine ⟨α0 + α1, Submodule.add_mem _ hα0 hα1, ξ1, hξ1, ?_⟩
        rw [map_add, add_assoc, ← hiota_eq]
        funext l
        by_cases hcomp : IsComp (k' + 1) n l
        · have hh := cobar_homotopy (k' + 1) φ hcomp.2.1 hcomp.1
          dsimp only at hh
          rw [hdφ, map_zero, Pi.zero_apply, zero_add] at hh
          have hd0 : dPos α0 l = dPos (hCobar k' φ) l := by
            rw [dPos_of_pos _ hcomp.2.1, dPos_of_pos _ hcomp.2.1, dCobar, dualMap_eval, dualMap_eval,
              dBar_single_one]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmp := dBarList_support_props hcomp.2.1 m hm
            rcases hcomp with ⟨hl_len, _, hl_sum⟩
            have hm_comp : IsComp k' n m := ⟨by omega, hmp.1, by omega⟩
            classical simp [α0, hm_comp]
          rw [Pi.add_apply, hd0]
          have hsum0 : φ l + (dPos (hCobar k' φ) l + iotaCobar (piCobar φ) l) = 0 := by
            rw [hh]
            calc φ l + (φ l + iotaCobar (piCobar φ) l + iotaCobar (piCobar φ) l)
                = (φ l + φ l) + (iotaCobar (piCobar φ) l + iotaCobar (piCobar φ) l) := by abel
              _ = 0 := by simp [zmod2_add_self]
          exact zmod2_eq_of_add_eq_zero hsum0
        · have hφ0 : φ l = 0 := by
            by_contra hne; exact hcomp (by rw [← hk']; exact hφ l hne)
          have hdα0 : dPos α0 l = 0 := by
            by_contra hne; exact hcomp (dPos_maps_cobarSpace hα0 l hne)
          have hi0 : iotaCobar (piCobar φ) l = 0 := by
            rw [hiota_eq, Pi.add_apply]
            have h1 : dPos α1 l = 0 := by
              by_contra hne; exact hcomp (dPos_maps_cobarSpace hα1 l hne)
            have h2 : ξ1 l = 0 := by
              by_contra hne; exact hcomp (hξ1 l hne).1
            rw [h1, h2, add_zero]
          rw [hφ0, Pi.add_apply, hdα0, hi0, add_zero]
    -- Now assemble both conclusions of cobar_decomp!
    refine ⟨fun φ hφ hdφ => (hsplit 1 le_rfl φ hφ hdφ).1 rfl, fun k hk => ⟨?_, ?_⟩⟩
    · intro φ hφ hdφ
      exact (hsplit (k + 1) (by omega) φ hφ hdφ).2 k rfl hk
    · -- Disjointness: α ∈ cobarSpace k n, dPos α ∈ cobarPow2 (k + 1) n → dPos α = 0!
      intro α hα hda
      -- Construct ψ on SplitBarBasis such that iotaCobar ψ = dPos α!
      let ψ : SplitCobarFn := fun (p, r) => dPos α (List.replicate p 1 ++ r.map (2 * ·))
      have hiota_ψ : iotaCobar ψ = dPos α := by
        funext l
        simp only [iotaCobar, dualMap_eval, fBar_single_one]
        rcases fBarList_cases l with h0 | ⟨p, r, hpr⟩
        · rw [h0, Finsupp.sum_zero_index]
          symm; by_contra hne
          rcases isPow2List_split l (hda l hne).2 with ⟨p, r, hl, _⟩
          have h1 := (fBarList_eq_single_iff l p r).mpr hl
          rw [h0] at h1
          have h2 : (0 : ZMod 2) = 1 := by
            have := congrFun (congrArg DFunLike.coe h1) (p, r); simpa using this
          exact absurd h2 (by decide)
        · rw [hpr, Finsupp.sum_single_index (zero_mul _), one_mul]
          have hl := (fBarList_eq_single_iff l p r).mp hpr
          simp [ψ, hl]
      -- Apply piCobar to iotaCobar ψ = dPos α: ψ = piCobar (dPos α)!
      have hψ_eq : ψ = piCobar (dPos α) := by rw [← hiota_ψ, piCobar_iotaCobar]
      -- Show ψ = 0!
      have hψ0 : ψ = 0 := by
        funext ⟨p, r⟩
        by_contra hne
        have hcomp := (hda _ hne).1
        have hpow := (hda _ hne).2
        have hlen_eq : p + r.length = k + 1 := by
          have := hcomp.1; simp at this; exact this
        have hsum_eq : p + 2 * r.sum = n := by
          have := hcomp.2.2; simp [sum_map_two_mul] at this; exact this
        have hr_pos : IsPosList r := fun x hx => by
          have h2x : 2 * x ∈ List.replicate p 1 ++ r.map (2 * ·) :=
            List.mem_append_right _ (List.mem_map_of_mem hx)
          have := hcomp.2.1 (2 * x) h2x; omega
        -- Compute ψ (p, r) = dSplitCobar (piCobar α) (p, r) = dCobar (sliceSplit p (piCobar α)) r!
        have heval : ψ (p, r) = dPos (sliceSplit p (piCobar α)) r := by
          rw [hψ_eq, piCobar_dPos α p r hr_pos, dSplitCobar_eval, dPos_of_pos _ hr_pos]
        -- Case split on r.length!
        cases r with
        | nil =>
          -- dBarList [] = 0!
          rw [heval, dPos_of_pos _ hr_pos, dCobar, dualMap_eval, dBar_single_one, dBarList,
            Finsupp.sum_zero_index] at hne
          exact hne rfl
        | cons b t =>
          cases t with
          | nil =>
            -- dBarList [b] = 0!
            rw [heval, dPos_of_pos _ hr_pos, dCobar, dualMap_eval, dBar_single_one, dBarList,
              Finsupp.sum_zero_index] at hne
            exact hne rfl
          | cons c t' =>
            -- r.length ≥ 2! So k' := k - p ≥ 1, and n' := (n - p) / 2 ≥ 1 and n' < n!
            have hn'_pos : 1 ≤ (n - p) / 2 := by
              have hb := hr_pos b List.mem_cons_self
              simp only [List.sum_cons] at hsum_eq; omega
            have hn'_lt : (n - p) / 2 < n := by omega
            have hk'_pos : 1 ≤ k - p := by simp at hlen_eq; omega
            have hαp : sliceSplit p (piCobar α) ∈ cobarSpace (k - p) ((n - p) / 2) := by
              intro u hu
              have hpu := sliceSplit_piCobar_mem hα p u hu
              exact ⟨by omega, hpu.2.1, by omega⟩
            have hdαp_pow2 : dPos (sliceSplit p (piCobar α)) ∈ cobarPow2 ((k - p) + 1) ((n - p) / 2) := by
              intro u hu
              have hu_comp := dPos_maps_cobarSpace hαp u hu
              have hpu_ne : ψ (p, u) ≠ 0 := by
                rwa [hψ_eq, piCobar_dPos α p u hu_comp.2.1, dSplitCobar_eval, ← dPos_of_pos _ hu_comp.2.1]
              have hpow_u := (hda _ hpu_ne).2
              refine ⟨hu_comp, ?_, ?_⟩
              · intro x hx
                have h2x : 2 * x ∈ List.replicate p 1 ++ u.map (2 * ·) :=
                  List.mem_append_right _ (List.mem_map_of_mem hx)
                rcases hpow_u.1 (2 * x) h2x with ⟨s, hs⟩
                cases s with
                | zero => omega
                | succ s' => rw [pow_succ, mul_comm] at hs; exact ⟨s', by omega⟩
              · have hpw := (List.pairwise_append.mp hpow_u.2).2.1
                have hdiv : (u.map (2 * ·)).map (· / 2) = u := map_div_two_two_mul u
                rw [← hdiv]
                exact hpw.map (· / 2) (fun _ _ h => Nat.div_le_div_right h)
            have h0 := (ih ((n - p) / 2) hn'_lt hn'_pos).2 (k - p) hk'_pos
            have hz := h0.2 (sliceSplit p (piCobar α)) hαp hdαp_pow2
            rw [heval, hz, Pi.zero_apply] at hne
            exact hne rfl
      rw [← hiota_ψ, hψ0, map_zero]

/-! Module 2: Bridge between MvPolynomial (Fin k) (ZMod 2) and CobarFn -/

open OMA.S_mo_445969_c3

noncomputable def expOf {k : ℕ} (a : Fin k → ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

lemma expOf_apply {k : ℕ} (a : Fin k → ℕ) (i : Fin k) : expOf a i = a i := rfl

lemma expOf_injective (k : ℕ) : Function.Injective (expOf (k := k)) :=
  Finsupp.equivFunOnFinite.symm.injective

lemma prod_X_pow_eq_monomial {k : ℕ} (a : Fin k → ℕ) :
    (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ a i) =
      MvPolynomial.monomial (expOf a) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have h0 : expOf a i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [h0, pow_zero]

def toFn (k : ℕ) (l : List ℕ) : Fin k → ℕ :=
  fun i => l.getD i.val 0

lemma toFn_ofFn {k : ℕ} (a : Fin k → ℕ) : toFn k (List.ofFn a) = a := by
  funext i
  simp [toFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]

lemma ofFn_toFn {k : ℕ} {l : List ℕ} (h : l.length = k) : List.ofFn (toFn k l) = l := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp [toFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

lemma isPosList_ofFn_iff {k : ℕ} (a : Fin k → ℕ) :
    IsPosList (List.ofFn a) ↔ ∀ i : Fin k, 0 < a i := by
  constructor
  · intro h i; exact h (a i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact h i

lemma pairwise_le_ofFn_iff {k : ℕ} (a : Fin k → ℕ) :
    (List.ofFn a).Pairwise (· ≤ ·) ↔ Monotone a := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · have := h i.val j.val (by simp) (by simp) hlt
      simpa using this
    · exact le_rfl
  · intro h i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact h (Fin.mk_le_mk.mpr (le_of_lt hij))

lemma isPow2List_ofFn_iff {k : ℕ} (a : Fin k → ℕ) :
    IsPow2List (List.ofFn a) ↔ (∀ i : Fin k, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a := by
  rw [IsPow2List, pairwise_le_ofFn_iff]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨fun i => h1 (a i) (List.mem_ofFn.mpr ⟨i, rfl⟩), h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact h1 i, h2⟩

noncomputable def polyToCobar (k : ℕ) :
    MvPolynomial (Fin k) (ZMod 2) →ₗ[ZMod 2] CobarFn where
  toFun p l := if l.length = k then MvPolynomial.coeff (expOf (toFn k l)) p else 0
  map_add' p q := by funext l; by_cases h : l.length = k <;> simp [h]
  map_smul' r p := by funext l; by_cases h : l.length = k <;> simp [h]

lemma polyToCobar_injective (k : ℕ) : Function.Injective (polyToCobar k) := by
  intro p q hpq
  apply MvPolynomial.ext
  intro s
  have h := congrFun hpq (List.ofFn s)
  simp only [polyToCobar, LinearMap.coe_mk, AddHom.coe_mk, List.length_ofFn, ↓reduceIte,
    toFn_ofFn] at h
  have hs : expOf (fun i => s i) = s := by ext i; rfl
  rwa [hs] at h

lemma polyToCobar_monomial {k : ℕ} (a : Fin k → ℕ) (l : List ℕ) :
    polyToCobar k (∏ i : Fin k, MvPolynomial.X i ^ a i) l =
      if l = List.ofFn a then 1 else 0 := by
  rw [prod_X_pow_eq_monomial]
  simp only [polyToCobar, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_monomial]
  by_cases hlen : l.length = k
  · rw [if_pos hlen]
    by_cases heq : expOf a = expOf (toFn k l)
    · have ha : a = toFn k l := expOf_injective k heq
      have hl : l = List.ofFn a := by rw [ha, ofFn_toFn hlen]
      rw [if_pos heq, if_pos hl]
    · have hl : l ≠ List.ofFn a := by
        rintro rfl; apply heq; rw [toFn_ofFn]
      rw [if_neg heq, if_neg hl]
  · have hl : l ≠ List.ofFn a := by
      rintro rfl; exact hlen (List.length_ofFn)
    rw [if_neg hlen, if_neg hl]

lemma polyToCobar_mem_cobarSpace {k n : ℕ} {p : MvPolynomial (Fin k) (ZMod 2)}
    (hp : p ∈ polySpace k n) : polyToCobar k p ∈ cobarSpace k n := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    rcases hq with ⟨a, hpos, hsum, rfl⟩
    intro l hl
    rw [polyToCobar_monomial] at hl
    split_ifs at hl with heq
    · subst heq
      exact ⟨List.length_ofFn, (isPosList_ofFn_iff a).mpr hpos, by rw [List.sum_ofFn]; exact hsum⟩
    · exact absurd rfl hl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma polyToCobar_mem_cobarPow2 {k n : ℕ} {p : MvPolynomial (Fin k) (ZMod 2)}
    (hp : p ∈ pow2Space k n) : polyToCobar k p ∈ cobarPow2 k n := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    rcases hq with ⟨a, hpow, hmono, hsum, rfl⟩
    intro l hl
    rw [polyToCobar_monomial] at hl
    split_ifs at hl with heq
    · subst heq
      have hpos : ∀ i, 0 < a i := fun i => by
        rcases hpow i with ⟨r, hr⟩; rw [hr]; exact Nat.one_le_pow r 2 (by decide)
      exact ⟨⟨List.length_ofFn, (isPosList_ofFn_iff a).mpr hpos, by rw [List.sum_ofFn]; exact hsum⟩,
        (isPow2List_ofFn_iff a).mpr ⟨hpow, hmono⟩⟩
    · exact absurd rfl hl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma polyToCobar_surj_cobarSpace {k n : ℕ} {φ : CobarFn} (hφ : φ ∈ cobarSpace k n) :
    ∃ p ∈ polySpace k n, polyToCobar k p = φ := by
  let p : MvPolynomial (Fin k) (ZMod 2) :=
    ∑ a : Fin k → Fin (n + 1),
      φ (List.ofFn (fun i => (a i).val)) • ∏ i : Fin k, MvPolynomial.X i ^ (a i).val
  refine ⟨p, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro a _
    by_cases h0 : φ (List.ofFn (fun i => (a i).val)) = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      have hc := hφ _ h0
      refine ⟨fun i => (a i).val, (isPosList_ofFn_iff _).mp hc.2.1, ?_, rfl⟩
      rw [← List.sum_ofFn]; exact hc.2.2
  · funext l
    simp only [p, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polyToCobar_monomial]
    by_cases hcomp : IsComp k n l
    · have hle : ∀ i : Fin k, toFn k l i < n + 1 := fun i => by
        have hi : i.val < l.length := by rw [hcomp.1]; exact i.isLt
        have hmem : toFn k l i ∈ l := by
          simp only [toFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        have hle_sum : toFn k l i ≤ l.sum := List.le_sum_of_mem hmem
        rw [hcomp.2.2] at hle_sum
        omega
      let a0 : Fin k → Fin (n + 1) := fun i => ⟨toFn k l i, hle i⟩
      rw [Finset.sum_eq_single a0]
      · have hl0 : l = List.ofFn (fun i => (a0 i).val) := (ofFn_toFn hcomp.1).symm
        rw [if_pos hl0, mul_one, ← hl0]
      · intro a _ ha
        have hne : l ≠ List.ofFn (fun i => (a i).val) := by
          intro heq; apply ha; funext i; apply Fin.ext
          have := congrArg (toFn k) heq
          rw [toFn_ofFn] at this
          exact (congrFun this i).symm
        rw [if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a0) h
    · have hφ0 : φ l = 0 := by by_contra hne; exact hcomp (hφ l hne)
      rw [hφ0]
      apply Finset.sum_eq_zero
      intro a _
      by_cases heq : l = List.ofFn (fun i => (a i).val)
      · subst heq; simp [hφ0]
      · rw [if_neg heq, mul_zero]

lemma polyToCobar_surj_cobarPow2 {k n : ℕ} {φ : CobarFn} (hφ : φ ∈ cobarPow2 k n) :
    ∃ p ∈ pow2Space k n, polyToCobar k p = φ := by
  let p : MvPolynomial (Fin k) (ZMod 2) :=
    ∑ a : Fin k → Fin (n + 1),
      φ (List.ofFn (fun i => (a i).val)) • ∏ i : Fin k, MvPolynomial.X i ^ (a i).val
  refine ⟨p, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro a _
    by_cases h0 : φ (List.ofFn (fun i => (a i).val)) = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      have hc := hφ _ h0
      have hpw := (isPow2List_ofFn_iff (fun i => (a i).val)).mp hc.2
      refine ⟨fun i => (a i).val, hpw.1, hpw.2, ?_, rfl⟩
      rw [← List.sum_ofFn]; exact hc.1.2.2
  · funext l
    simp only [p, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polyToCobar_monomial]
    by_cases hcomp : IsComp k n l
    · have hle : ∀ i : Fin k, toFn k l i < n + 1 := fun i => by
        have hi : i.val < l.length := by rw [hcomp.1]; exact i.isLt
        have hmem : toFn k l i ∈ l := by
          simp only [toFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        have hle_sum : toFn k l i ≤ l.sum := List.le_sum_of_mem hmem
        rw [hcomp.2.2] at hle_sum
        omega
      let a0 : Fin k → Fin (n + 1) := fun i => ⟨toFn k l i, hle i⟩
      rw [Finset.sum_eq_single a0]
      · have hl0 : l = List.ofFn (fun i => (a0 i).val) := (ofFn_toFn hcomp.1).symm
        rw [if_pos hl0, mul_one, ← hl0]
      · intro a _ ha
        have hne : l ≠ List.ofFn (fun i => (a i).val) := by
          intro heq; apply ha; funext i; apply Fin.ext
          have := congrArg (toFn k) heq
          rw [toFn_ofFn] at this
          exact (congrFun this i).symm
        rw [if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a0) h
    · have hφ0 : φ l = 0 := by by_contra hne; exact hcomp (hφ l hne).1
      rw [hφ0]
      apply Finset.sum_eq_zero
      intro a _
      by_cases heq : l = List.ofFn (fun i => (a i).val)
      · subst heq; simp [hφ0]
      · rw [if_neg heq, mul_zero]

/-! Explicit action of fMap on a positive monomial -/

def mergeAt {k : ℕ} (i : Fin k) (b : Fin (k + 1) → ℕ) : Fin k → ℕ :=
  fun j => if j < i then b j.castSucc else if j = i then b j.castSucc + b j.succ else b j.succ

def splitAt {k : ℕ} (i : Fin k) (a : Fin k → ℕ) (r : ℕ) : Fin (k + 1) → ℕ :=
  fun m =>
    if h1 : m.val < i.val then a ⟨m.val, by omega⟩
    else if h2 : m.val = i.val then r
    else if h3 : m.val = i.val + 1 then a i - r
    else a ⟨m.val - 1, by omega⟩

lemma mergeAt_splitAt {k : ℕ} (i : Fin k) (a : Fin k → ℕ) {r : ℕ} (hr : r ≤ a i) :
    mergeAt i (splitAt i a r) = a := by
  funext j
  simp only [mergeAt, splitAt]
  by_cases hji : j < i
  · have h1 : j.castSucc.val < i.val := Fin.lt_def.mp hji
    rw [if_pos hji, dif_pos h1]
    congr 1
  · by_cases heq : j = i
    · subst heq
      rw [if_neg (lt_irrefl _), if_pos rfl]
      have h1 : ¬ (j.castSucc.val < j.val) := by simp
      have h2 : j.castSucc.val = j.val := by simp
      have h3 : ¬ (j.succ.val < j.val) := by simp
      have h4 : ¬ (j.succ.val = j.val) := by simp
      have h5 : j.succ.val = j.val + 1 := by simp
      rw [dif_neg h1, dif_pos h2, dif_neg h3, dif_neg h4, dif_pos h5]
      omega
    · rw [if_neg hji, if_neg heq]
      have hgt : i.val < j.val := by
        have hle := not_lt.mp hji
        have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
        omega
      rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega)]
      congr 1

lemma splitAt_mergeAt {k : ℕ} (i : Fin k) (b : Fin (k + 1) → ℕ) :
    splitAt i (mergeAt i b) (b i.castSucc) = b := by
  funext m
  simp only [splitAt, mergeAt]
  by_cases h1 : m.val < i.val
  · rw [dif_pos h1, if_pos (Fin.lt_def.mpr h1)]
    congr 1
  · by_cases h2 : m.val = i.val
    · rw [dif_neg h1, dif_pos h2]
      congr 1; apply Fin.ext; simp [h2]
    · by_cases h3 : m.val = i.val + 1
      · rw [dif_neg h1, dif_neg h2, dif_pos h3]
        simp only [lt_irrefl, ↓reduceIte]
        have hsub : b i.castSucc + b i.succ - b i.castSucc = b i.succ := by omega
        rw [hsub]; congr 1; apply Fin.ext; simp [h3]
      · rw [dif_neg h1, dif_neg h2, dif_neg h3]
        have hgt : i.val < m.val - 1 := by omega
        rw [if_neg (by simp [Fin.lt_def]; omega), if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        congr 1; apply Fin.ext; simp; omega

lemma dBarList_ofFn {k : ℕ} (b : Fin (k + 1) → ℕ) :
    dBarList (List.ofFn b) =
      ∑ i : Fin k, Finsupp.single (List.ofFn (mergeAt i b)) (gammaCoeff (b i.castSucc) (b i.succ)) := by
  induction k with
  | zero =>
    simp [List.ofFn_succ, dBarList]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dBarList, Fin.sum_univ_succ]
    congr 1
    · congr 1
      rw [List.ofFn_succ, List.cons.injEq]
      refine ⟨by simp [mergeAt], ?_⟩
      congr 1
    · have h1 : b (Fin.succ 0) :: List.ofFn (fun i : Fin k => b i.succ.succ) =
          List.ofFn (b ∘ Fin.succ) := by
        rw [List.ofFn_succ]; rfl
      rw [h1, ih (b ∘ Fin.succ)]
      have hmd_sum : ∀ (s : Finset (Fin k)) (g : Fin k → BarVec),
          (∑ i ∈ s, g i).mapDomain (b 0 :: ·) = ∑ i ∈ s, (g i).mapDomain (b 0 :: ·) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' has ihs => rw [Finset.sum_cons, Finsupp.mapDomain_add, ihs, Finset.sum_cons]
      rw [hmd_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.mapDomain_single]
      congr 1
      rw [List.ofFn_succ, List.cons.injEq]
      refine ⟨by simp [mergeAt], ?_⟩
      congr 1; funext j
      simp only [mergeAt, Function.comp_apply]
      by_cases hji : j < i
      · have h1 : j.succ < i.succ := Fin.succ_lt_succ_iff.mpr hji
        rw [if_pos hji, if_pos h1]; rfl
      · by_cases heq : j = i
        · subst heq
          rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]; rfl
        · have h1 : ¬ (j.succ < i.succ) := fun h => hji (Fin.succ_lt_succ_iff.mp h)
          have h2 : j.succ ≠ i.succ := fun h => heq (Fin.succ_inj.mp h)
          rw [if_neg hji, if_neg heq, if_neg h1, if_neg h2]

lemma telescoping_ZMod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {k : ℕ} (B : Fin (k + 1) → M) :
    B 0 + (∑ i : Fin k, (B i.castSucc + B i.succ)) + B (Fin.last k) = 0 := by
  have hadd_self : ∀ x : M, x + x = 0 := fun x => by
    have h2 : (1 + 1 : ZMod 2) • x = 0 := by rw [zmod2_add_self, zero_smul]
    rwa [add_smul, one_smul] at h2
  have hcancel : ∀ x y : M, x + y = 0 → x = y := fun x y h => by
    calc x = x + (y + y) := by rw [hadd_self, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.last_zero]
    exact hadd_self (B 0)
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun m => B m.castSucc)
    simp only [Fin.castSucc_zero] at hih
    have h1 := hcancel _ _ hih
    have hsum_eq : (∑ i : Fin k, (B i.castSucc.castSucc + B i.castSucc.succ)) =
        ∑ i : Fin k, (B i.castSucc.castSucc + B i.succ.castSucc) := rfl
    rw [hsum_eq, ← add_assoc, h1]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hlast]
    calc B (Fin.last k).castSucc + (B (Fin.last k).castSucc + B (Fin.last (k + 1))) + B (Fin.last (k + 1))
        = (B (Fin.last k).castSucc + B (Fin.last k).castSucc) + (B (Fin.last (k + 1)) + B (Fin.last (k + 1))) := by abel
      _ = 0 := by rw [hadd_self, hadd_self, add_zero]

lemma fMap_monomial_expansion {k : ℕ} (a : Fin k → ℕ) (hpos : ∀ i, 0 < a i) :
    fMap k (∏ j : Fin k, MvPolynomial.X j ^ a j) =
      ∑ i : Fin k, ∑ r ∈ Finset.Ioo 0 (a i),
        ((a i).choose r : ZMod 2) • ∏ m : Fin (k + 1), MvPolynomial.X m ^ splitAt i a r m := by
  let B : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (ZMod 2) :=
    fun m => ∏ j : Fin k, MvPolynomial.X (m.succAbove j) ^ a j
  have hB0 : MvPolynomial.aeval (R := ZMod 2) (fun j : Fin k => (MvPolynomial.X j.succ : MvPolynomial (Fin (k + 1)) (ZMod 2)))
      (∏ j : Fin k, MvPolynomial.X j ^ a j) = B 0 := by
    simp [B, map_prod, map_pow, Fin.succAbove_zero]
  have hBlast : MvPolynomial.aeval (R := ZMod 2) (fun j : Fin k => (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2)))
      (∏ j : Fin k, MvPolynomial.X j ^ a j) = B (Fin.last k) := by
    simp [B, map_prod, map_pow, Fin.succAbove_last]
  have hterm : ∀ i : Fin k,
      MvPolynomial.aeval (R := ZMod 2) (fun j : Fin k =>
        if j < i then (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2))
        else if j = i then MvPolynomial.X j.castSucc + MvPolynomial.X j.succ
        else MvPolynomial.X j.succ)
      (∏ j : Fin k, MvPolynomial.X j ^ a j) =
      B i.castSucc + B i.succ +
      ∑ r ∈ Finset.Ioo 0 (a i),
        ((a i).choose r : ZMod 2) • ∏ m : Fin (k + 1), MvPolynomial.X m ^ splitAt i a r m := by
    intro i
    simp only [map_prod, map_pow, MvPolynomial.aeval_X]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [if_neg (lt_irrefl _), if_pos rfl, add_pow]
    -- Split sum over range (a i + 1) into r = 0, r = a i, and 0 < r < a i!
    have ha_pos : 0 < a i := hpos i
    have hsplit_sum :
        (∑ r ∈ Finset.range (a i + 1),
          (MvPolynomial.X i.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2)) ^ r *
          MvPolynomial.X i.succ ^ (a i - r) * ((a i).choose r : MvPolynomial (Fin (k + 1)) (ZMod 2))) =
        MvPolynomial.X i.succ ^ a i + MvPolynomial.X i.castSucc ^ a i +
        ∑ r ∈ Finset.Ioo 0 (a i),
          ((a i).choose r : ZMod 2) • (MvPolynomial.X i.castSucc ^ r * MvPolynomial.X i.succ ^ (a i - r)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
      have hrange : Finset.range (a i) = insert 0 (Finset.Ioo 0 (a i)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [add_assoc (MvPolynomial.X i.succ ^ a i), add_comm (∑ r ∈ Finset.Ioo 0 (a i), _), ← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm, map_natCast]
    rw [hsplit_sum, add_mul, add_mul, Finset.sum_mul]
    -- Match the three parts!
    have hrest : ∀ j ∈ Finset.univ.erase i,
        (if j < i then (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2))
         else if j = i then MvPolynomial.X j.castSucc + MvPolynomial.X j.succ
         else MvPolynomial.X j.succ) ^ a j =
        (if j < i then MvPolynomial.X j.castSucc else MvPolynomial.X j.succ) ^ a j := by
      intro j hj
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hne]
    have hprod_erase : (∏ j ∈ Finset.univ.erase i,
        (if j < i then (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2))
         else if j = i then MvPolynomial.X j.castSucc + MvPolynomial.X j.succ
         else MvPolynomial.X j.succ) ^ a j) =
        ∏ j ∈ Finset.univ.erase i,
          (if j < i then MvPolynomial.X j.castSucc else MvPolynomial.X j.succ) ^ a j :=
      Finset.prod_congr rfl hrest
    rw [hprod_erase]
    have hB_cast : MvPolynomial.X i.succ ^ a i *
        (∏ j ∈ Finset.univ.erase i,
          (if j < i then (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2))
           else MvPolynomial.X j.succ) ^ a j) = B i.castSucc := by
      simp only [B]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [Fin.succAbove_castSucc_self]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        by_cases hji : j < i
        · rw [if_pos hji, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hji)]
        · rw [if_neg hji, Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp hji))]
    have hB_succ : MvPolynomial.X i.castSucc ^ a i *
        (∏ j ∈ Finset.univ.erase i,
          (if j < i then (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2))
           else MvPolynomial.X j.succ) ^ a j) = B i.succ := by
      simp only [B]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [Fin.succAbove_succ_self]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        by_cases hji : j < i
        · rw [if_pos hji, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (le_of_lt hji))]
        · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hji) hne.symm
          rw [if_neg hji, Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
    rw [hB_cast, hB_succ]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_assoc]
    congr 1
    -- Show X i.castSucc ^ r * X i.succ ^ (a i - r) * ∏_{j ≠ i} ... = ∏_{m : Fin (k+1)} X m ^ splitAt i a r m!
    have hne_cs : i.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i.castSucc)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i.castSucc) _ (Finset.mem_erase.mpr ⟨hne_cs, Finset.mem_univ _⟩)]
    rw [← mul_assoc]
    congr 1
    · congr 1
      · simp [splitAt]
      · simp only [splitAt]
        rw [dif_neg (by simp), dif_neg (by simp), dif_pos (by simp)]
    · -- Bijection between (univ.erase i.succ).erase i.castSucc and univ.erase i!
      symm
      refine Finset.prod_nbij (fun j => if j < i then j.castSucc else j.succ) ?_ ?_ ?_ ?_
      · intro j hj
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases hji : j < i
        · rw [if_pos hji]
          exact ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                 fun h => hne (Fin.castSucc_injective k h)⟩
        · rw [if_neg hji]
          have hgt : i.val < j.val := by have := not_lt.mp hji; have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
          exact ⟨fun h => hne (Fin.succ_inj.mp h),
                 fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · intro j1 hj1 j2 hj2 h
        dsimp only at h
        have h1ne : j1 ≠ i := Finset.ne_of_mem_erase hj1
        have h2ne : j2 ≠ i := Finset.ne_of_mem_erase hj2
        by_cases h1 : j1 < i <;> by_cases h2 : j2 < i
        · rw [if_pos h1, if_pos h2] at h; exact Fin.castSucc_injective k h
        · rw [if_pos h1, if_neg h2] at h
          have := congrArg Fin.val h; simp at this
          have : i.val < j2.val := by have := not_lt.mp h2; have : j2.val ≠ i.val := fun e => h2ne (Fin.ext e); omega
          omega
        · rw [if_neg h1, if_pos h2] at h
          have := congrArg Fin.val h; simp at this
          have : i.val < j1.val := by have := not_lt.mp h1; have : j1.val ≠ i.val := fun e => h1ne (Fin.ext e); omega
          omega
        · rw [if_neg h1, if_neg h2] at h; exact Fin.succ_inj.mp h
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hm
        have hm1 : m.val ≠ i.val := fun h => hm.2 (Fin.ext h)
        have hm2 : m.val ≠ i.val + 1 := fun h => hm.1 (Fin.ext h)
        by_cases hlt : m.val < i.val
        · refine ⟨⟨m.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hm1 (congrArg Fin.val h), Finset.mem_univ _⟩), ?_⟩
          dsimp only
          rw [if_pos (show (⟨m.val, by omega⟩ : Fin k) < i from Fin.lt_def.mpr hlt)]
          apply Fin.ext; simp
        · refine ⟨⟨m.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩), ?_⟩
          dsimp only
          rw [if_neg (by simp [Fin.lt_def]; omega)]; apply Fin.ext; simp; omega
      · intro j hj
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        by_cases hji : j < i
        · simp only [hji, ↓reduceIte, splitAt]
          rw [dif_pos (by simp; exact Fin.lt_def.mp hji)]
          congr 2
        · have hgt : i.val < j.val := by
            have := not_lt.mp hji; have : j.val ≠ i.val := fun e => hne (Fin.ext e); omega
          simp only [hji, ↓reduceIte, splitAt]
          rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega)]
          congr 2
  -- Combine all terms using telescoping_ZMod2!
  simp only [fMap, LinearMap.add_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
  rw [hB0, hBlast]
  have hsum : (∑ i : Fin k,
      MvPolynomial.aeval (R := ZMod 2) (fun j : Fin k =>
        if j < i then (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 1)) (ZMod 2))
        else if j = i then MvPolynomial.X j.castSucc + MvPolynomial.X j.succ
        else MvPolynomial.X j.succ)
      (∏ j : Fin k, MvPolynomial.X j ^ a j)) =
      (∑ i : Fin k, (B i.castSucc + B i.succ)) +
      ∑ i : Fin k, ∑ r ∈ Finset.Ioo 0 (a i),
        ((a i).choose r : ZMod 2) • ∏ m : Fin (k + 1), MvPolynomial.X m ^ splitAt i a r m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum]
  have htel := telescoping_ZMod2 B
  calc B 0 + ((∑ i : Fin k, (B i.castSucc + B i.succ)) +
        ∑ i : Fin k, ∑ r ∈ Finset.Ioo 0 (a i),
          ((a i).choose r : ZMod 2) • ∏ m : Fin (k + 1), MvPolynomial.X m ^ splitAt i a r m) + B (Fin.last k)
      = (B 0 + (∑ i : Fin k, (B i.castSucc + B i.succ)) + B (Fin.last k)) +
        ∑ i : Fin k, ∑ r ∈ Finset.Ioo 0 (a i),
          ((a i).choose r : ZMod 2) • ∏ m : Fin (k + 1), MvPolynomial.X m ^ splitAt i a r m := by abel
    _ = ∑ i : Fin k, ∑ r ∈ Finset.Ioo 0 (a i),
          ((a i).choose r : ZMod 2) • ∏ m : Fin (k + 1), MvPolynomial.X m ^ splitAt i a r m := by
        rw [htel, zero_add]

lemma fMap_maps_polySpace (k n : ℕ) :
    Submodule.map (fMap k) (polySpace k n) ≤ polySpace (k + 1) n := by
  rw [Submodule.map_le_iff_le_comap, polySpace, Submodule.span_le]
  rintro p ⟨a, hpos, hsum, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, fMap_monomial_expansion a hpos]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro r hr
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hr_mem := Finset.mem_Ioo.mp hr
  refine ⟨splitAt i a r, ?_, ?_, rfl⟩
  · intro m
    simp only [splitAt]
    split_ifs <;> first | exact hpos _ | omega
  · have hms := mergeAt_splitAt i a (le_of_lt hr_mem.2)
    have hsum_split : ∑ m : Fin (k + 1), splitAt i a r m = ∑ j : Fin k, mergeAt i (splitAt i a r) j := by
      have hgeneral : ∀ (b : Fin (k + 1) → ℕ), ∑ m : Fin (k + 1), b m = ∑ j : Fin k, mergeAt i b j := by
        intro b
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hne_cs : i.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this
        rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i.castSucc)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i.castSucc) b (Finset.mem_erase.mpr ⟨hne_cs, Finset.mem_univ _⟩)]
        rw [← add_assoc]
        congr 1
        · simp [mergeAt]
        · symm
          refine Finset.sum_nbij (fun j => if j < i then j.castSucc else j.succ) ?_ ?_ ?_ ?_
          · intro j hj
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            by_cases hji : j < i
            · rw [if_pos hji]
              exact ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                     fun h => hne (Fin.castSucc_injective k h)⟩
            · rw [if_neg hji]
              have hgt : i.val < j.val := by have := not_lt.mp hji; have : j.val ≠ i.val := fun e => hne (Fin.ext e); omega
              exact ⟨fun h => hne (Fin.succ_inj.mp h),
                     fun h => by have := congrArg Fin.val h; simp at this; omega⟩
          · intro j1 hj1 j2 hj2 h
            dsimp only at h
            have h1ne : j1 ≠ i := Finset.ne_of_mem_erase hj1
            have h2ne : j2 ≠ i := Finset.ne_of_mem_erase hj2
            by_cases h1 : j1 < i <;> by_cases h2 : j2 < i
            · rw [if_pos h1, if_pos h2] at h; exact Fin.castSucc_injective k h
            · rw [if_pos h1, if_neg h2] at h; have := congrArg Fin.val h; simp at this
              have : i.val < j2.val := by have := not_lt.mp h2; have : j2.val ≠ i.val := fun e => h2ne (Fin.ext e); omega
              omega
            · rw [if_neg h1, if_pos h2] at h; have := congrArg Fin.val h; simp at this
              have : i.val < j1.val := by have := not_lt.mp h1; have : j1.val ≠ i.val := fun e => h1ne (Fin.ext e); omega
              omega
            · rw [if_neg h1, if_neg h2] at h; exact Fin.succ_inj.mp h
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hm
            have hm1 : m.val ≠ i.val := fun h => hm.2 (Fin.ext h)
            have hm2 : m.val ≠ i.val + 1 := fun h => hm.1 (Fin.ext h)
            by_cases hlt : m.val < i.val
            · refine ⟨⟨m.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hm1 (congrArg Fin.val h), Finset.mem_univ _⟩), ?_⟩
              dsimp only
              rw [if_pos (show (⟨m.val, by omega⟩ : Fin k) < i from Fin.lt_def.mpr hlt)]
              apply Fin.ext; simp
            · refine ⟨⟨m.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩), ?_⟩
              dsimp only
              rw [if_neg (by simp [Fin.lt_def]; omega)]; apply Fin.ext; simp; omega
          · intro j hj
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            by_cases hji : j < i
            · simp [mergeAt, hji]
            · simp [mergeAt, hji, hne]
      exact hgeneral (splitAt i a r)
    rw [hsum_split, hms, hsum]

lemma polyToCobar_fMap {k n : ℕ} {p : MvPolynomial (Fin k) (ZMod 2)} (hp : p ∈ polySpace k n) :
    polyToCobar (k + 1) (fMap k p) = dPos (polyToCobar k p) := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    rcases hq with ⟨a, hpos, hsum, rfl⟩
    rw [fMap_monomial_expansion a hpos]
    funext l
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polyToCobar_monomial]
    by_cases hcomp : l.length = k + 1 ∧ IsPosList l
    · rcases hcomp with ⟨hlen, hlpos⟩
      let b : Fin (k + 1) → ℕ := toFn (k + 1) l
      have hl_eq : l = List.ofFn b := (ofFn_toFn hlen).symm
      have hb_pos : ∀ m, 0 < b m := (isPosList_ofFn_iff b).mp (hl_eq ▸ hlpos)
      rw [dPos_of_pos _ hlpos, dCobar, dualMap_eval, dBar_single_one, hl_eq, dBarList_ofFn b]
      have hsum_finsupp : ∀ (s : Finset (Fin k)) (g : Fin k → BarVec) (ψ : CobarFn),
          (∑ i ∈ s, g i).sum (fun m c => c * ψ m) = ∑ i ∈ s, (g i).sum (fun m c => c * ψ m) := by
        intro s g ψ
        induction s using Finset.cons_induction with
        | empty => simp
        | cons u s' hus ihs =>
          rw [Finset.sum_cons, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
            ihs, Finset.sum_cons]
      rw [hsum_finsupp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_single_index (zero_mul _), polyToCobar_monomial]
      by_cases hma : mergeAt i b = a
      · rw [if_pos (congrArg List.ofFn hma), mul_one]
        have hr_in : b i.castSucc ∈ Finset.Ioo 0 (a i) := by
          rw [Finset.mem_Ioo]
          have hai : a i = b i.castSucc + b i.succ := by
            have := congrFun hma i; simp [mergeAt] at this; exact this.symm
          exact ⟨hb_pos i.castSucc, by have := hb_pos i.succ; omega⟩
        rw [Finset.sum_eq_single (b i.castSucc)]
        · have hsp : splitAt i a (b i.castSucc) = b := by rw [← hma]; exact splitAt_mergeAt i b
          rw [if_pos (congrArg List.ofFn hsp.symm), mul_one]
          have hai : a i = b i.castSucc + b i.succ := by
            have := congrFun hma i; simp [mergeAt] at this; exact this.symm
          rw [hai]; rfl
        · intro r _ hrne
          have hne : List.ofFn b ≠ List.ofFn (splitAt i a r) := by
            intro heq
            have hfn := congrArg (toFn (k + 1)) heq
            rw [toFn_ofFn, toFn_ofFn] at hfn
            have hv := congrFun hfn i.castSucc
            simp [splitAt] at hv
            exact hrne hv.symm
          rw [if_neg hne, mul_zero]
        · intro h; exact absurd hr_in h
      · rw [if_neg (fun heq => hma (by have := congrArg (toFn k) heq; rwa [toFn_ofFn, toFn_ofFn] at this)),
          mul_zero]
        apply Finset.sum_eq_zero
        intro r hr
        have hne : List.ofFn b ≠ List.ofFn (splitAt i a r) := by
          intro heq
          have hfn := congrArg (toFn (k + 1)) heq
          rw [toFn_ofFn, toFn_ofFn] at hfn
          apply hma
          rw [hfn]
          exact mergeAt_splitAt i a (le_of_lt (Finset.mem_Ioo.mp hr).2)
        rw [if_neg hne, mul_zero]
    · -- Either l.length ≠ k + 1 or ¬ IsPosList l: both sides are 0!
      have hL : (∑ i : Fin k, ∑ r ∈ Finset.Ioo 0 (a i),
          ((a i).choose r : ZMod 2) * if l = List.ofFn (splitAt i a r) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro r hr
        have hne : l ≠ List.ofFn (splitAt i a r) := by
          rintro rfl
          apply hcomp
          refine ⟨List.length_ofFn, (isPosList_ofFn_iff _).mpr fun m => ?_⟩
          have hr_mem := Finset.mem_Ioo.mp hr
          simp only [splitAt]
          split_ifs <;> first | exact hpos _ | omega
        rw [if_neg hne, mul_zero]
      have hR : dPos (polyToCobar k (∏ j : Fin k, MvPolynomial.X j ^ a j)) l = 0 := by
        by_cases hlpos : IsPosList l
        · have hlen : l.length ≠ k + 1 := fun h => hcomp ⟨h, hlpos⟩
          rw [dPos_of_pos _ hlpos, dCobar, dualMap_eval, dBar_single_one]
          apply Finset.sum_eq_zero; intro m hm
          have hmp := dBarList_support_props hlpos m hm
          dsimp only
          rw [polyToCobar_monomial, if_neg (by intro heq; subst heq; simp at hmp; omega), mul_zero]
        · exact dPos_of_not_pos _ hlpos
      rw [hL, hR]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

/-! Module 5: Structure, Dimensions, and Closed-Form Formulas -/

lemma poly_decomp_1 (n : ℕ) (hn : 1 ≤ n) :
    polySpace 1 n ⊓ LinearMap.ker (fMap 1) = pow2Space 1 n := by
  apply le_antisymm
  · intro p ⟨hp, hker⟩
    have hcp := polyToCobar_mem_cobarSpace hp
    have hd0 : dPos (polyToCobar 1 p) = 0 := by
      rw [← polyToCobar_fMap hp, LinearMap.mem_ker.mp hker, map_zero]
    have hpow := (cobar_decomp n hn).1 (polyToCobar 1 p) hcp hd0
    rcases polyToCobar_surj_cobarPow2 hpow with ⟨q, hq, hqp⟩
    have : p = q := polyToCobar_injective 1 hqp.symm
    rwa [this]
  · intro p hp
    have hcp := polyToCobar_mem_cobarPow2 hp
    have hsp : p ∈ polySpace 1 n := by
      rcases polyToCobar_surj_cobarSpace (cobarPow2_le_cobarSpace 1 n hcp) with ⟨q, hq, hqp⟩
      rwa [polyToCobar_injective 1 hqp.symm]
    refine ⟨hsp, LinearMap.mem_ker.mpr ?_⟩
    apply polyToCobar_injective 2
    rw [polyToCobar_fMap hsp, cobarPow2_le_ker hcp, map_zero]

lemma poly_decomp_succ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    polySpace (k + 1) n ⊓ LinearMap.ker (fMap (k + 1)) =
      Submodule.map (fMap k) (polySpace k n) ⊔ pow2Space (k + 1) n ∧
    Disjoint (Submodule.map (fMap k) (polySpace k n)) (pow2Space (k + 1) n) := by
  constructor
  · apply le_antisymm
    · intro p ⟨hp, hker⟩
      have hcp := polyToCobar_mem_cobarSpace hp
      have hd0 : dPos (polyToCobar (k + 1) p) = 0 := by
        rw [← polyToCobar_fMap hp, LinearMap.mem_ker.mp hker, map_zero]
      rcases ((cobar_decomp n hn).2 k hk).1 (polyToCobar (k + 1) p) hcp hd0 with
        ⟨α, hα, ξ, hξ, heq⟩
      rcases polyToCobar_surj_cobarSpace hα with ⟨a, ha, ha_eq⟩
      rcases polyToCobar_surj_cobarPow2 hξ with ⟨q, hq, hq_eq⟩
      have hp_eq : p = fMap k a + q := by
        apply polyToCobar_injective (k + 1)
        rw [map_add, polyToCobar_fMap ha, ha_eq, hq_eq, heq]
      rw [hp_eq]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ha) hq
    · refine sup_le ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        refine ⟨fMap_maps_polySpace k n (Submodule.mem_map_of_mem ha), LinearMap.mem_ker.mpr ?_⟩
        apply polyToCobar_injective (k + 2)
        rw [polyToCobar_fMap (fMap_maps_polySpace k n (Submodule.mem_map_of_mem ha)),
          polyToCobar_fMap ha, dPos_dPos, map_zero]
      · intro p hp
        have hcp := polyToCobar_mem_cobarPow2 hp
        have hsp : p ∈ polySpace (k + 1) n := by
          rcases polyToCobar_surj_cobarSpace (cobarPow2_le_cobarSpace (k + 1) n hcp) with ⟨q, hq, hqp⟩
          rwa [polyToCobar_injective (k + 1) hqp.symm]
        refine ⟨hsp, LinearMap.mem_ker.mpr ?_⟩
        apply polyToCobar_injective (k + 2)
        rw [polyToCobar_fMap hsp, cobarPow2_le_ker hcp, map_zero]
  · rw [Submodule.disjoint_def]
    intro p hmap hpow
    rcases hmap with ⟨a, ha, rfl⟩
    have hca := polyToCobar_mem_cobarSpace ha
    have hd_pow : dPos (polyToCobar k a) ∈ cobarPow2 (k + 1) n := by
      rw [← polyToCobar_fMap ha]; exact polyToCobar_mem_cobarPow2 hpow
    have hz := ((cobar_decomp n hn).2 k hk).2 (polyToCobar k a) hca hd_pow
    apply polyToCobar_injective (k + 1)
    rw [polyToCobar_fMap ha, hz, map_zero]

lemma linearIndependent_monomial_family {k : ℕ} {ι : Type*} (g : ι → (Fin k → ℕ))
    (hg : Function.Injective g) :
    LinearIndependent (ZMod 2)
      (fun x : ι => ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ g x i) := by
  have heq : (fun x : ι => ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ g x i) =
      (fun x : ι => (MvPolynomial.basisMonomials (Fin k) (ZMod 2)) (expOf (g x))) := by
    funext x
    rw [prod_X_pow_eq_monomial, MvPolynomial.coe_basisMonomials]
  rw [heq]
  exact (MvPolynomial.basisMonomials (Fin k) (ZMod 2)).linearIndependent.comp
    (expOf ∘ g) ((expOf_injective k).comp hg)

lemma finite_comp_subtype (k n : ℕ) :
    Finite {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n} := by
  have hinj : Function.Injective
      (fun x : {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n} =>
        fun i : Fin k => (⟨x.1 i, by
          have : x.1 i ≤ ∑ j : Fin k, x.1 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega⟩ : Fin (n + 1))) := by
    intro x y h
    apply Subtype.ext; funext i
    have := congrArg Fin.val (congrFun h i)
    exact this
  exact Finite.of_injective _ hinj

lemma finite_binPart_subtype (k n : ℕ) :
    Finite {a : Fin k → ℕ // (∀ i, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a ∧ ∑ i, a i = n} := by
  have hinj : Function.Injective
      (fun x : {a : Fin k → ℕ // (∀ i, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a ∧ ∑ i, a i = n} =>
        fun i : Fin k => (⟨x.1 i, by
          have : x.1 i ≤ ∑ j : Fin k, x.1 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega⟩ : Fin (n + 1))) := by
    intro x y h
    apply Subtype.ext; funext i
    exact congrArg Fin.val (congrFun h i)
  exact Finite.of_injective _ hinj

lemma finrank_pow2Space (k n : ℕ) :
    Module.finrank (ZMod 2) (pow2Space k n) = binPartCount k n := by
  letI : Finite {a : Fin k → ℕ // (∀ i, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a ∧ ∑ i, a i = n} :=
    finite_binPart_subtype k n
  letI := Fintype.ofFinite {a : Fin k → ℕ // (∀ i, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a ∧ ∑ i, a i = n}
  let v : {a : Fin k → ℕ // (∀ i, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a ∧ ∑ i, a i = n} →
      MvPolynomial (Fin k) (ZMod 2) :=
    fun x => ∏ i : Fin k, MvPolynomial.X i ^ x.1 i
  have hspan : Submodule.span (ZMod 2) (Set.range v) = pow2Space k n := by
    congr 1; ext p
    simp only [Set.mem_range, Set.mem_setOf_eq, v, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨a, h1, h2, h3, rfl⟩
    · rintro ⟨a, h1, h2, h3, rfl⟩; exact ⟨a, ⟨h1, h2, h3⟩, rfl⟩
  have hind : LinearIndependent (ZMod 2) v :=
    linearIndependent_monomial_family Subtype.val Subtype.val_injective
  rw [← hspan, finrank_span_eq_card hind, binPartCount, Nat.card_eq_fintype_card]

lemma card_posComps : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    Nat.card {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n} = Nat.choose (n - 1) (k - 1) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk
    cases n with
    | zero =>
      -- n + 1 = 1!
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.choose_self]
          have huniq : Unique {a : Fin 1 → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = 1} :=
            { default := ⟨fun _ => 1, fun _ => Nat.zero_lt_one, by simp⟩
              uniq := fun ⟨a, _, hs⟩ => by
                apply Subtype.ext; funext i; fin_cases i; simpa using hs }
          exact Nat.card_unique
        | succ k'' =>
          simp only [Nat.add_sub_cancel, Nat.choose_zero_succ]
          haveI : IsEmpty {a : Fin (k'' + 2) → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = 1} :=
            ⟨fun ⟨a, hpos, hs⟩ => by
              have hle : ∑ i : Fin (k'' + 2), 1 ≤ ∑ i : Fin (k'' + 2), a i :=
                Finset.sum_le_sum fun i _ => hpos i
              simp at hle; omega⟩
          simp
    | succ n' =>
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.choose_zero_right]
          have huniq : Unique {a : Fin 1 → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n' + 2} :=
            { default := ⟨fun _ => n' + 2, fun _ => Nat.succ_pos _, by simp⟩
              uniq := fun ⟨a, _, hs⟩ => by
                apply Subtype.ext; funext i; fin_cases i; simpa using hs }
          exact Nat.card_unique
        | succ k'' =>
          let A := {a : Fin (k'' + 2) → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n' + 2}
          let B1 := {a : Fin (k'' + 1) → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n' + 1}
          let B2 := {a : Fin (k'' + 2) → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n' + 1}
          let e : A ≃ B1 ⊕ B2 :=
            { toFun := fun x =>
                if h0 : x.1 0 = 1 then
                  Sum.inl ⟨fun i => x.1 i.succ, fun i => x.2.1 i.succ, by
                    have hs := x.2.2; rw [Fin.sum_univ_succ, h0] at hs; dsimp only; omega⟩
                else
                  Sum.inr ⟨fun i => if i = 0 then x.1 0 - 1 else x.1 i,
                    fun i => by by_cases hi : i = 0 <;> simp [hi]; have := x.2.1 0; omega; exact x.2.1 i,
                    by
                      have hs := x.2.2
                      rw [Fin.sum_univ_succ] at hs ⊢
                      simp only [↓reduceIte, Fin.succ_ne_zero]
                      have := x.2.1 0; omega⟩
              invFun := fun y => match y with
                | Sum.inl x => ⟨Fin.cons 1 x.1,
                    fun i => Fin.cases (by simp) (fun j => by simp [x.2.1 j]) i,
                    by rw [Fin.sum_univ_succ]; simp [x.2.2]; omega⟩
                | Sum.inr x => ⟨fun i => if i = 0 then x.1 0 + 1 else x.1 i,
                    fun i => by by_cases hi : i = 0 <;> simp [hi]; exact x.2.1 i,
                    by
                      have hs := x.2.2
                      rw [Fin.sum_univ_succ] at hs ⊢
                      simp only [↓reduceIte, Fin.succ_ne_zero]
                      omega⟩
              left_inv := fun x => by
                dsimp only
                by_cases h0 : x.1 0 = 1
                · rw [dif_pos h0]
                  apply Subtype.ext; funext i
                  refine Fin.cases ?_ ?_ i
                  · simp [h0]
                  · intro j; simp
                · rw [dif_neg h0]
                  apply Subtype.ext; funext i
                  by_cases hi : i = 0
                  · subst hi; simp; have := x.2.1 0; omega
                  · simp [hi]
              right_inv := fun y => by
                cases y with
                | inl x =>
                  simp only [Fin.cons_zero, ↓reduceDIte, Sum.inl.injEq]
                  apply Subtype.ext; funext i; simp
                | inr x =>
                  have hne : ¬ (x.1 0 + 1 = 1) := by have := x.2.1 0; omega
                  simp only [↓reduceIte, hne, ↓reduceDIte, Sum.inr.injEq]
                  apply Subtype.ext; funext i
                  by_cases hi : i = 0
                  · subst hi; simp
                  · simp [hi] }
          haveI := finite_comp_subtype (k'' + 2) (n' + 2)
          haveI := finite_comp_subtype (k'' + 1) (n' + 1)
          haveI := finite_comp_subtype (k'' + 2) (n' + 1)
          have hcard : Nat.card A = Nat.card B1 + Nat.card B2 := by
            rw [Nat.card_congr e, Nat.card_sum]
          rw [hcard, ih (k'' + 1) (by omega) (by omega), ih (k'' + 2) (by omega) (by omega)]
          simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
          rw [show k'' + 2 - 1 = k''.succ by omega]

lemma finrank_polySpace (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Module.finrank (ZMod 2) (polySpace k n) = Nat.choose (n - 1) (k - 1) := by
  letI : Finite {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n} := finite_comp_subtype k n
  letI := Fintype.ofFinite {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n}
  let v : {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n} →
      MvPolynomial (Fin k) (ZMod 2) :=
    fun x => ∏ i : Fin k, MvPolynomial.X i ^ x.1 i
  have hspan : Submodule.span (ZMod 2) (Set.range v) = polySpace k n := by
    congr 1; ext p
    simp only [Set.mem_range, Set.mem_setOf_eq, v, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨a, h1, h2, rfl⟩
    · rintro ⟨a, h1, h2, rfl⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩
  have hind : LinearIndependent (ZMod 2) v :=
    linearIndependent_monomial_family Subtype.val Subtype.val_injective
  rw [← hspan, finrank_span_eq_card hind, ← Nat.card_eq_fintype_card, card_posComps n k hn hk]

lemma finiteDimensional_polySpace (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    FiniteDimensional (ZMod 2) (polySpace k n) := by
  letI : Finite {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n} := finite_comp_subtype k n
  letI := Fintype.ofFinite {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n}
  let v : {a : Fin k → ℕ // (∀ i, 0 < a i) ∧ ∑ i, a i = n} →
      MvPolynomial (Fin k) (ZMod 2) :=
    fun x => ∏ i : Fin k, MvPolynomial.X i ^ x.1 i
  have hspan : Submodule.span (ZMod 2) (Set.range v) = polySpace k n := by
    congr 1; ext p
    simp only [Set.mem_range, Set.mem_setOf_eq, v, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨a, h1, h2, rfl⟩
    · rintro ⟨a, h1, h2, rfl⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩
  rw [← hspan]
  exact FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range v)

lemma finrank_ker_f_eq_inf (k n : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker (f k n)) =
      Module.finrank (ZMod 2) ↥(polySpace k n ⊓ LinearMap.ker (fMap k)) := by
  let e : LinearMap.ker (f k n) ≃ₗ[ZMod 2] ↥(polySpace k n ⊓ LinearMap.ker (fMap k)) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

lemma finrank_ker_f_recurrence (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (Module.finrank (ZMod 2) (LinearMap.ker (f (k + 1) n)) : ℤ) =
      (binPartCount (k + 1) n : ℤ) + (Nat.choose (n - 1) (k - 1) : ℤ) -
        (Module.finrank (ZMod 2) (LinearMap.ker (f k n)) : ℤ) := by
  letI := finiteDimensional_polySpace k n hk hn
  letI := finiteDimensional_polySpace (k + 1) n (by omega) hn
  have hdecomp := poly_decomp_succ k n hk hn
  have hrange_eq : LinearMap.range (f k n) = Submodule.map (fMap k) (polySpace k n) := by
    ext y; simp [f, LinearMap.domRestrict]
  have hfin_im : FiniteDimensional (ZMod 2) (Submodule.map (fMap k) (polySpace k n)) := by
    rw [← hrange_eq]; infer_instance
  have hfin_pow2 : FiniteDimensional (ZMod 2) (pow2Space (k + 1) n) := by
    have hle : pow2Space (k + 1) n ≤ polySpace (k + 1) n := by
      intro p hp
      have h1 := poly_decomp_succ k n hk hn
      have hmem : p ∈ Submodule.map (fMap k) (polySpace k n) ⊔ pow2Space (k + 1) n :=
        Submodule.mem_sup_right hp
      rw [← h1.1] at hmem
      exact hmem.1
    exact Submodule.finiteDimensional_of_le hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.map (fMap k) (polySpace k n)) (pow2Space (k + 1) n)
  have hinf0 : Module.finrank (ZMod 2)
      (Submodule.map (fMap k) (polySpace k n) ⊓ pow2Space (k + 1) n :
        Submodule (ZMod 2) (MvPolynomial (Fin (k + 1)) (ZMod 2))) = 0 := by
    rw [disjoint_iff.mp hdecomp.2, finrank_bot]
  rw [hinf0, add_zero, ← hdecomp.1, ← finrank_ker_f_eq_inf, finrank_pow2Space] at hsup
  have hrn := LinearMap.finrank_range_add_finrank_ker (f k n)
  rw [hrange_eq, finrank_polySpace k n hk hn] at hrn
  omega

lemma finrank_ker_f_closed_form (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (Module.finrank (ZMod 2) (LinearMap.ker (f k n)) : ℤ) =
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * (binPartCount j n : ℤ)) +
      (∑ j ∈ Finset.Icc 1 (k - 1),
        (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (n - 1) (j - 1) : ℤ)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [finrank_ker_f_eq_inf, poly_decomp_1 n hn, finrank_pow2Space]
      simp
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      rw [finrank_ker_f_recurrence (k' + 1) n hk1 hn, ih hk1]
      have hIcc1 : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub2 : k' + 2 - 1 = k' + 1 := by omega
      have hshift1 : (∑ j ∈ Finset.Icc 1 (k' + 1), (-1 : ℤ) ^ (k' + 2 - j) * (binPartCount j n : ℤ)) =
          -(∑ j ∈ Finset.Icc 1 (k' + 1), (-1 : ℤ) ^ (k' + 1 - j) * (binPartCount j n : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle := (Finset.mem_Icc.mp hj).2
        have hexp : k' + 2 - j = (k' + 1 - j) + 1 := by omega
        rw [hexp, pow_succ]; ring
      have hshift2 : (∑ j ∈ Finset.Icc 1 k', (-1 : ℤ) ^ (k' + 1 - j) * (Nat.choose (n - 1) (j - 1) : ℤ)) =
          -(∑ j ∈ Finset.Icc 1 k', (-1 : ℤ) ^ (k' - j) * (Nat.choose (n - 1) (j - 1) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle := (Finset.mem_Icc.mp hj).2
        have hexp : k' + 1 - j = (k' - j) + 1 := by omega
        rw [hexp, pow_succ]; ring
      have hrhs1 : (∑ j ∈ Finset.Icc 1 (k' + 2), (-1 : ℤ) ^ (k' + 2 - j) * (binPartCount j n : ℤ)) =
          (binPartCount (k' + 2) n : ℤ) -
            ∑ j ∈ Finset.Icc 1 (k' + 1), (-1 : ℤ) ^ (k' + 1 - j) * (binPartCount j n : ℤ) := by
        rw [hIcc1, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, hshift1, sub_eq_add_neg]
      have hrhs2 : (∑ j ∈ Finset.Icc 1 (k' + 1), (-1 : ℤ) ^ (k' + 1 - j) * (Nat.choose (n - 1) (j - 1) : ℤ)) =
          (Nat.choose (n - 1) k' : ℤ) -
            ∑ j ∈ Finset.Icc 1 k', (-1 : ℤ) ^ (k' - j) * (Nat.choose (n - 1) (j - 1) : ℤ) := by
        rw [hIcc2, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel,
          hshift2, sub_eq_add_neg]
      rw [hsub2, hrhs1, hrhs2]
      simp only [Nat.add_sub_cancel]
      ring

lemma alt_sum_choose_eq (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 1 (k - 1),
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (n - 1) (j - 1) : ℤ)) =
    (Nat.choose (n - 2) (k - 2) : ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => simp
      | succ k'' =>
        have hk2 : 2 ≤ k'' + 2 := by omega
        have hIcc : Finset.Icc 1 (k'' + 2) = insert (k'' + 2) (Finset.Icc 1 (k'' + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
        have hshift : (∑ j ∈ Finset.Icc 1 (k'' + 1), (-1 : ℤ) ^ (k'' + 2 - j) * (Nat.choose (n - 1) (j - 1) : ℤ)) =
            -(∑ j ∈ Finset.Icc 1 (k'' + 1), (-1 : ℤ) ^ (k'' + 1 - j) * (Nat.choose (n - 1) (j - 1) : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hle := (Finset.mem_Icc.mp hj).2
          have hexp : k'' + 2 - j = (k'' + 1 - j) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hshift, ih hk2]
        have hpas : Nat.choose (n - 1) (k'' + 1) = Nat.choose (n - 2) k'' + Nat.choose (n - 2) (k'' + 1) := by
          have hn1 : n - 1 = (n - 2) + 1 := by omega
          rw [hn1, Nat.choose_succ_succ]
        rw [show k'' + 2 - 1 = k'' + 1 by omega, show k'' + 1 + 1 - 2 = k'' by omega,
          show k'' + 1 + 1 + 1 - 2 = k'' + 1 by omega, hpas]
        push_cast; ring

end OMA.P_mo_445969_c3

theorem OMA.solution : type_of% @OMA.S_mo_445969_c3.main := by
  refine ⟨fun k n _ _ => OMA.P_mo_445969_c3.fMap_maps_polySpace k n,
    fun n hn => OMA.P_mo_445969_c3.poly_decomp_1 n hn,
    fun k n hk hn => OMA.P_mo_445969_c3.poly_decomp_succ k n hk hn,
    fun k n _ _ => OMA.P_mo_445969_c3.finrank_pow2Space k n,
    fun k n hk hn => OMA.P_mo_445969_c3.finrank_ker_f_closed_form k n hk hn,
    fun k n hk hn => ?_⟩
  rw [OMA.P_mo_445969_c3.finrank_ker_f_closed_form k n (by omega) (by omega),
    OMA.P_mo_445969_c3.alt_sum_choose_eq k n hk hn, add_comm]

