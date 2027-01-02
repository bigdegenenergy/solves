import OMAStatements.S_mo_99550_c3

namespace OMA.P_mo_99550_c3

open OMA.S_mo_99550_c3

private lemma not_hasABConfig_one (n N : ℕ) (h1N : 1 ≤ N)
    (u : Fin 1 → Letter n) (v : Fin N → Letter n) (a b : Fin n) (d : ℕ) :
    ¬ HasABConfig h1N u v a b d := by
  rintro ⟨_, h1 | h2 | h3⟩
  · rcases h1 with ⟨_, p, q, r, s, _, hqr, _⟩
    omega
  · rcases h2 with ⟨_, _, p, q, r, s, _, hrq, _⟩
    omega
  · rcases h3 with ⟨_, _, _, p, q, hpq, _⟩
    omega

private lemma not_inABConfig_one (n N : ℕ) (h1N : 1 ≤ N)
    (u : Fin 1 → Letter n) (v : Fin N → Letter n) (a b : Fin n) :
    ¬ InABConfig h1N u v a b := by
  rintro ⟨d, hd⟩
  exact not_hasABConfig_one n N h1N u v a b d hd

private lemma satisfiesMN2_one (n N : ℕ) (h1N : 1 ≤ N)
    (u : Fin 1 → Letter n) (v : Fin N → Letter n) :
    SatisfiesMN2 h1N u v := by
  intro a b d hd
  exact (not_hasABConfig_one n N h1N u v a b d hd).elim

private lemma isAdmissibleColumn_one (n : ℕ) (c : Fin 1 → Letter n) :
    IsAdmissibleColumn n 1 c := by
  refine ⟨?_, ?_⟩
  · intro k l hkl
    omega
  · intro k l a hk hl
    have hkl : k = l := Subsingleton.elim k l
    subst hkl
    rw [hk] at hl
    cases hl

private lemma nakashimaPair_one_iff {n : ℕ} (w : Letter n × Letter n) :
    NakashimaPair (le_refl 1) (singleCol w.1) (singleCol w.2) ↔
      ord w.2 ≤ ord w.1 ∧ ¬ (w.1 = .zero ∧ w.2 = .zero) := by
  unfold NakashimaPair SatisfiesMN1 singleCol
  constructor
  · rintro ⟨_, _, hmn1, _⟩
    obtain ⟨hle, hne⟩ := hmn1 ⟨0, by omega⟩
    exact ⟨hle, fun ⟨h1, h2⟩ => hne ⟨h2, h1⟩⟩
  · rintro ⟨hle, hne⟩
    refine ⟨isAdmissibleColumn_one n _, isAdmissibleColumn_one n _, ?_, satisfiesMN2_one n 1 (le_refl 1) _ _⟩
    intro k
    exact ⟨hle, fun ⟨h2, h1⟩ => hne ⟨h1, h2⟩⟩

private lemma ord_lt {n : ℕ} (x : Letter n) : ord x < 2 * n + 1 := by
  cases x with
  | pos k => dsimp only [ord]; omega
  | zero => dsimp only [ord]; omega
  | neg k => dsimp only [ord]; omega

private lemma ord_injective {n : ℕ} : Function.Injective (@ord n) := by
  intro x y h
  cases x <;> cases y <;> simp [ord] at h
  · congr 1; exact Fin.ext h
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · omega
  · congr 1; exact Fin.ext (by omega)

private def ofOrd (n : ℕ) (m : Fin (2 * n + 1)) : Letter n :=
  if h : m.1 < n then .pos ⟨m.1, h⟩
  else if h2 : m.1 = n then .zero
  else .neg ⟨2 * n - m.1, by omega⟩

private lemma ord_ofOrd {n : ℕ} (m : Fin (2 * n + 1)) : ord (ofOrd n m) = m.1 := by
  unfold ofOrd
  split_ifs with h1 h2
  · rfl
  · exact h2.symm
  · simp [ord]; omega

private def letterEquiv (n : ℕ) : Letter n ≃ Fin (2 * n + 1) where
  toFun x := ⟨ord x, ord_lt x⟩
  invFun := ofOrd n
  left_inv x := ord_injective (ord_ofOrd ⟨ord x, ord_lt x⟩)
  right_inv m := Fin.ext (ord_ofOrd m)

private lemma fOp_iff_eOp {n : ℕ} (i : Fin n) (x y : Letter n) :
    fOp i x = some y ↔ eOp i y = some x := by
  unfold fOp eOp
  split_ifs with h
  · cases x with
    | pos kx =>
      cases y with
      | pos ky =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Letter.pos.injEq]
        constructor
        · rintro ⟨hkx, rfl⟩
          exact ⟨rfl, Fin.ext hkx.symm⟩
        · rintro ⟨hky, rfl⟩
          exact ⟨rfl, Fin.ext hky.symm⟩
      | zero => simp
      | neg ky => simp
    | zero =>
      cases y <;> simp
    | neg kx =>
      cases y with
      | pos ky => simp
      | zero => simp
      | neg ky =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Letter.neg.injEq]
        constructor
        · rintro ⟨hkx, rfl⟩
          exact ⟨rfl, Fin.ext hkx.symm⟩
        · rintro ⟨hky, rfl⟩
          exact ⟨rfl, Fin.ext hky.symm⟩
  · cases x with
    | pos kx =>
      cases y with
      | pos ky => simp
      | zero =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Letter.pos.injEq]
        constructor
        · rintro ⟨hkx, _⟩; exact Fin.ext hkx.symm
        · intro h1; subst h1; exact ⟨rfl, trivial⟩
      | neg ky => simp
    | zero =>
      cases y with
      | pos ky => simp
      | zero => simp
      | neg ky =>
        simp only [Option.some.injEq, Letter.neg.injEq, Option.ite_none_right_eq_some]
        constructor
        · intro h1; subst h1; exact ⟨rfl, trivial⟩
        · rintro ⟨hky, _⟩; exact Fin.ext hky.symm
    | neg kx =>
      cases y <;> simp

private lemma fOp_ord {n : ℕ} {i : Fin n} {x y : Letter n} (h : fOp i x = some y) :
    ord y = ord x + 1 := by
  unfold fOp at h
  split_ifs at h with hi
  · cases x with
    | pos kx =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      rcases h with ⟨hkx, rfl⟩
      simp [ord, hkx]
    | zero => simp at h
    | neg kx =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      rcases h with ⟨hkx, rfl⟩
      simp [ord]; omega
  · cases x with
    | pos kx =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      rcases h with ⟨hkx, rfl⟩
      simp [ord]; omega
    | zero =>
      simp only [Option.some.injEq] at h
      subst h
      simp [ord]; omega
    | neg kx => simp at h

private lemma fOp_phi_eps {n : ℕ} {i : Fin n} {x y : Letter n} (h : fOp i x = some y) :
    phi i x = phi i y + 1 ∧ eps i y = eps i x + 1 := by
  unfold fOp at h
  unfold phi eps
  split_ifs at h ⊢ with hi
  · cases x with
    | pos kx =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      rcases h with ⟨hkx, rfl⟩
      simp [hkx]
    | zero => simp at h
    | neg kx =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      rcases h with ⟨hkx, rfl⟩
      simp [hkx]
  · cases x with
    | pos kx =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      rcases h with ⟨hkx, rfl⟩
      simp [hkx]
    | zero =>
      simp only [Option.some.injEq] at h
      subst h
      simp
    | neg kx => simp at h

private lemma eps_pos_iff_eOp {n : ℕ} (i : Fin n) (x : Letter n) :
    0 < eps i x ↔ (eOp i x).isSome := by
  unfold eps eOp
  split_ifs with hi
  · cases x with
    | pos k => by_cases hk : k.1 = i.1 + 1 <;> simp [hk]
    | zero => simp
    | neg k => by_cases hk : k.1 = i.1 <;> simp [hk]
  · cases x with
    | pos k => simp
    | zero => simp
    | neg k => by_cases hk : k.1 = i.1 <;> simp [hk]

private lemma tensorF_iff_tensorE {n : ℕ} (i : Fin n) (u v : Letter n × Letter n) :
    tensorF i u = some v ↔ tensorE i v = some u := by
  unfold tensorF tensorE
  constructor
  · intro h
    split_ifs at h with hgt
    · rw [Option.map_eq_some_iff] at h
      rcases h with ⟨x, hx, rfl⟩
      have hpe := fOp_phi_eps hx
      have hnotlt : ¬ phi i x < eps i u.2 := by omega
      rw [if_neg hnotlt, Option.map_eq_some_iff]
      exact ⟨u.1, (fOp_iff_eOp i u.1 x).mp hx, rfl⟩
    · rw [Option.map_eq_some_iff] at h
      rcases h with ⟨y, hy, rfl⟩
      have hpe := fOp_phi_eps hy
      have hlt : phi i u.1 < eps i y := by omega
      rw [if_pos hlt, Option.map_eq_some_iff]
      exact ⟨u.2, (fOp_iff_eOp i u.2 y).mp hy, rfl⟩
  · intro h
    split_ifs at h with hlt
    · rw [Option.map_eq_some_iff] at h
      rcases h with ⟨y, hy, rfl⟩
      have hf := (fOp_iff_eOp i y v.2).mpr hy
      have hpe := fOp_phi_eps hf
      have hnotgt : ¬ phi i v.1 > eps i y := by omega
      rw [if_neg hnotgt, Option.map_eq_some_iff]
      exact ⟨v.2, hf, rfl⟩
    · rw [Option.map_eq_some_iff] at h
      rcases h with ⟨x, hx, rfl⟩
      have hf := (fOp_iff_eOp i x v.1).mpr hx
      have hpe := fOp_phi_eps hf
      have hgt : phi i x > eps i v.2 := by omega
      rw [if_pos hgt, Option.map_eq_some_iff]
      exact ⟨v.1, hf, rfl⟩

private lemma edge_rank {n : ℕ} {u v : Letter n × Letter n} (h : Edge u v) :
    ord v.1 + ord v.2 = ord u.1 + ord u.2 + 1 := by
  rcases h with ⟨i, hi⟩
  unfold tensorF at hi
  split_ifs at hi
  · rw [Option.map_eq_some_iff] at hi
    rcases hi with ⟨x, hx, rfl⟩
    have := fOp_ord hx
    dsimp only
    omega
  · rw [Option.map_eq_some_iff] at hi
    rcases hi with ⟨y, hy, rfl⟩
    have := fOp_ord hy
    dsimp only
    omega

private lemma highest_iff_eOp {n : ℕ} (w : Letter n × Letter n) :
    Highest w ↔ (∀ i : Fin n, eOp i w.1 = none) ∧ (∀ i : Fin n, eps i w.2 ≤ phi i w.1) := by
  unfold Highest tensorE
  constructor
  · intro h
    have hle : ∀ i : Fin n, eps i w.2 ≤ phi i w.1 := by
      intro i
      by_contra hlt
      push Not at hlt
      have hi := h i
      rw [if_pos hlt] at hi
      have hpos : 0 < eps i w.2 := by omega
      rw [eps_pos_iff_eOp, Option.isSome_iff_exists] at hpos
      rcases hpos with ⟨y, hy⟩
      simp [hy] at hi
    refine ⟨?_, hle⟩
    intro i
    have hi := h i
    rw [if_neg (by have := hle i; omega)] at hi
    cases he : eOp i w.1 with
    | none => rfl
    | some x => simp [he] at hi
  · rintro ⟨he, hle⟩ i
    rw [if_neg (by have := hle i; omega), he i]
    rfl

private lemma eOp_all_none_iff {n : ℕ} (hn : 0 < n) (x : Letter n) :
    (∀ i : Fin n, eOp i x = none) ↔ x = .pos ⟨0, hn⟩ := by
  constructor
  · intro h
    cases x with
    | pos k =>
      by_cases hk : k.1 = 0
      · congr 1; exact Fin.ext hk
      · have hi := h ⟨k.1 - 1, by omega⟩
        unfold eOp at hi
        have hlt : k.1 - 1 + 1 < n := by omega
        rw [dif_pos hlt] at hi
        dsimp only at hi
        rw [if_pos (show k.1 = k.1 - 1 + 1 by omega)] at hi
        cases hi
    | zero =>
      have hi := h ⟨n - 1, by omega⟩
      unfold eOp at hi
      have hnotlt : ¬ (n - 1 + 1 < n) := by omega
      rw [dif_neg hnotlt] at hi
      simp at hi
    | neg k =>
      have hi := h k
      unfold eOp at hi
      split_ifs at hi <;> simp at hi
  · rintro rfl i
    unfold eOp
    split_ifs <;> simp

private lemma highest_iff_n1 (w : Letter 1 × Letter 1) :
    Highest w ↔
      w = (.pos ⟨0, by omega⟩, .pos ⟨0, by omega⟩) ∨
      w = (.pos ⟨0, by omega⟩, .zero) ∨
      w = (.pos ⟨0, by omega⟩, .neg ⟨0, by omega⟩) := by
  rw [highest_iff_eOp, eOp_all_none_iff (by omega)]
  constructor
  · rintro ⟨hw1, _⟩
    cases w with
    | mk u v =>
      dsimp at hw1
      subst hw1
      cases v with
      | pos k => left; congr 2; exact Subsingleton.elim k _
      | zero => right; left; rfl
      | neg k => right; right; congr 2; exact Subsingleton.elim k _
  · rintro (rfl | rfl | rfl)
    all_goals
      refine ⟨rfl, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Subsingleton.elim i _
      subst hi
      simp [phi, eps]

private lemma highest_iff_ge2 {n : ℕ} (hn2 : 2 ≤ n) (w : Letter n × Letter n) :
    Highest w ↔
      w = (.pos ⟨0, by omega⟩, .pos ⟨0, by omega⟩) ∨
      w = (.pos ⟨0, by omega⟩, .pos ⟨1, hn2⟩) ∨
      w = (.pos ⟨0, by omega⟩, .neg ⟨0, by omega⟩) := by
  rw [highest_iff_eOp, eOp_all_none_iff (by omega)]
  constructor
  · rintro ⟨hw1, hle⟩
    cases w with
    | mk u v =>
      dsimp at hw1 hle
      subst hw1
      cases v with
      | pos k =>
        by_cases hk0 : k.1 = 0
        · left; congr 2; exact Fin.ext hk0
        · by_cases hk1 : k.1 = 1
          · right; left; congr 2; exact Fin.ext hk1
          · have hi := hle ⟨k.1 - 1, by omega⟩
            unfold phi eps at hi
            have hlt : k.1 - 1 + 1 < n := by omega
            rw [if_pos hlt, if_pos hlt] at hi
            dsimp only at hi
            rw [if_pos (show k.1 = k.1 - 1 + 1 by omega),
                if_neg (show ¬ (0 = k.1 - 1) by omega)] at hi
            omega
      | zero =>
        have hi := hle ⟨n - 1, by omega⟩
        unfold phi eps at hi
        have hnotlt : ¬ (n - 1 + 1 < n) := by omega
        rw [if_neg hnotlt, if_neg hnotlt] at hi
        simp [show ¬ (0 = n - 1) by omega] at hi
      | neg k =>
        by_cases hk0 : k.1 = 0
        · right; right; congr 2; exact Fin.ext hk0
        · have hi := hle k
          unfold phi eps at hi
          split_ifs at hi <;> simp [show ¬ (0 = k.1) by omega] at hi
  · rintro (rfl | rfl | rfl)
    · refine ⟨rfl, fun i => ?_⟩
      unfold phi eps
      split_ifs <;> simp
    · refine ⟨rfl, fun i => ?_⟩
      unfold phi eps
      split_ifs with hlt
      · by_cases hi0 : i.1 = 0
        · simp [hi0]
        · simp [hi0, Ne.symm hi0]
      · simp
    · refine ⟨rfl, fun i => ?_⟩
      unfold phi eps
      split_ifs with hlt
      · by_cases hi0 : i.1 = 0
        · simp [hi0]
        · simp [show ¬ (0 = i.1) by omega]
      · simp [show ¬ (0 = i.1) by omega]

private def inRow {n : ℕ} (w : Letter n × Letter n) : Prop :=
  ord w.2 ≤ ord w.1 ∧ ¬ (w.1 = .zero ∧ w.2 = .zero)

private lemma inRow_closed_f {n : ℕ} {i : Fin n} {u v : Letter n × Letter n}
    (hu : inRow u) (hf : tensorF i u = some v) : inRow v := by
  rcases hu with ⟨hle, hnz⟩
  unfold tensorF at hf
  split_ifs at hf with hgt
  · rw [Option.map_eq_some_iff] at hf
    rcases hf with ⟨x, hx, rfl⟩
    have hord := fOp_ord hx
    dsimp only [inRow]
    refine ⟨by omega, ?_⟩
    rintro ⟨hx0, hu20⟩
    rw [hx0, ord] at hord
    rw [hu20, ord] at hle
    omega
  · rw [Option.map_eq_some_iff] at hf
    rcases hf with ⟨y, hy, rfl⟩
    have hord := fOp_ord hy
    have hpe := fOp_phi_eps hy
    dsimp only [inRow]
    unfold fOp at hy
    split_ifs at hy with hi
    · cases hu2 : u.2 with
      | pos k =>
        rw [hu2] at hy
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hy
        rcases hy with ⟨hk, rfl⟩
        have heps : eps i u.2 = 0 := by
          rw [hu2]; unfold eps; rw [if_pos hi]; simp; omega
        have hphi : phi i u.1 = 0 := by omega
        have hne : u.1 ≠ u.2 := by
          intro heq
          rw [heq, hu2] at hphi
          unfold phi at hphi
          rw [if_pos hi] at hphi
          simp [hk] at hphi
        have hlt : ord u.2 < ord u.1 := by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact (hne (ord_injective heq.symm)).elim
          · exact hlt
        refine ⟨by omega, ?_⟩
        rintro ⟨_, hcontra⟩
        cases hcontra
      | zero => rw [hu2] at hy; simp at hy
      | neg k =>
        rw [hu2] at hy
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hy
        rcases hy with ⟨hk, rfl⟩
        have heps : eps i u.2 = 0 := by
          rw [hu2]; unfold eps; rw [if_pos hi]; simp; omega
        have hphi : phi i u.1 = 0 := by omega
        have hne : u.1 ≠ u.2 := by
          intro heq
          rw [heq, hu2] at hphi
          unfold phi at hphi
          rw [if_pos hi] at hphi
          simp [hk] at hphi
        have hlt : ord u.2 < ord u.1 := by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact (hne (ord_injective heq.symm)).elim
          · exact hlt
        refine ⟨by omega, ?_⟩
        rintro ⟨_, hcontra⟩
        cases hcontra
    · cases hu2 : u.2 with
      | pos k =>
        rw [hu2] at hy
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hy
        rcases hy with ⟨hk, rfl⟩
        have heps : eps i u.2 = 0 := by
          rw [hu2]; unfold eps; rw [if_neg hi]
        have hphi : phi i u.1 = 0 := by omega
        have hne1 : u.1 ≠ .pos k := by
          intro heq; rw [heq] at hphi; unfold phi at hphi; rw [if_neg hi] at hphi; simp [hk] at hphi
        have hne0 : u.1 ≠ .zero := by
          intro heq; rw [heq] at hphi; unfold phi at hphi; rw [if_neg hi] at hphi; simp at hphi
        have hord2 : ord u.2 = n - 1 := by rw [hu2]; simp [ord]; omega
        have hord1 : ord u.1 ≠ n - 1 := by
          intro heq
          exact hne1 (ord_injective (by rw [heq, ← hord2, hu2]))
        have hord10 : ord u.1 ≠ n := by
          intro heq
          exact hne0 (ord_injective (by rw [heq]; rfl))
        have hordz : ord (Letter.zero : Letter n) = n := rfl
        refine ⟨by omega, ?_⟩
        rintro ⟨h1, _⟩
        exact hne0 h1
      | zero =>
        rw [hu2] at hy
        simp only [Option.some.injEq] at hy
        subst hy
        have hne0 : u.1 ≠ .zero := fun h1 => hnz ⟨h1, hu2⟩
        have hord10 : ord u.1 ≠ n := fun heq => hne0 (ord_injective (by rw [heq]; rfl))
        have hord2z : ord u.2 = n := by rw [hu2]; rfl
        have hordneg : ord (Letter.neg i) = 2 * n - i.1 := rfl
        refine ⟨by omega, ?_⟩
        rintro ⟨_, hcontra⟩
        cases hcontra
      | neg k => rw [hu2] at hy; simp at hy

private lemma inRow_closed_e {n : ℕ} {i : Fin n} {u v : Letter n × Letter n}
    (hv : inRow v) (he : tensorE i v = some u) : inRow u := by
  rcases hv with ⟨hle, hnz⟩
  unfold tensorE at he
  split_ifs at he with hlt
  · rw [Option.map_eq_some_iff] at he
    rcases he with ⟨y, hy, rfl⟩
    have hf := (fOp_iff_eOp i y v.2).mpr hy
    have hord := fOp_ord hf
    dsimp only [inRow]
    refine ⟨by omega, ?_⟩
    rintro ⟨hv10, hy0⟩
    rw [hy0, ord] at hord
    rw [hv10, ord] at hle
    omega
  · rw [Option.map_eq_some_iff] at he
    rcases he with ⟨x, hx, rfl⟩
    have hf := (fOp_iff_eOp i x v.1).mpr hx
    have hord := fOp_ord hf
    dsimp only [inRow]
    unfold eOp at hx
    split_ifs at hx with hi
    · cases hv1 : v.1 with
      | pos k =>
        rw [hv1] at hx
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx
        rcases hx with ⟨hk, rfl⟩
        have hphi : phi i v.1 = 0 := by
          rw [hv1]; unfold phi; rw [if_pos hi]; simp; omega
        have heps : eps i v.2 = 0 := by omega
        have hne : v.2 ≠ v.1 := by
          intro heq
          rw [heq, hv1] at heps
          unfold eps at heps; rw [if_pos hi] at heps; simp [hk] at heps
        have hlt2 : ord v.2 < ord v.1 := by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt2
          · exact (hne (ord_injective heq)).elim
          · exact hlt2
        refine ⟨by omega, ?_⟩
        rintro ⟨hcontra, _⟩
        cases hcontra
      | zero => rw [hv1] at hx; simp at hx
      | neg k =>
        rw [hv1] at hx
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx
        rcases hx with ⟨hk, rfl⟩
        have hphi : phi i v.1 = 0 := by
          rw [hv1]; unfold phi; rw [if_pos hi]; simp; omega
        have heps : eps i v.2 = 0 := by omega
        have hne : v.2 ≠ v.1 := by
          intro heq
          rw [heq, hv1] at heps
          unfold eps at heps; rw [if_pos hi] at heps; simp [hk] at heps
        have hlt2 : ord v.2 < ord v.1 := by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt2
          · exact (hne (ord_injective heq)).elim
          · exact hlt2
        refine ⟨by omega, ?_⟩
        rintro ⟨hcontra, _⟩
        cases hcontra
    · cases hv1 : v.1 with
      | pos k => rw [hv1] at hx; simp at hx
      | zero =>
        rw [hv1] at hx
        simp only [Option.some.injEq] at hx
        subst hx
        have hne0 : v.2 ≠ .zero := fun h2 => hnz ⟨hv1, h2⟩
        have hord20 : ord v.2 ≠ n := fun heq => hne0 (ord_injective (by rw [heq]; rfl))
        have hord1z : ord v.1 = n := by rw [hv1]; rfl
        have hordpos : ord (Letter.pos i) = i.1 := rfl
        refine ⟨by omega, ?_⟩
        rintro ⟨hcontra, _⟩
        cases hcontra
      | neg k =>
        rw [hv1] at hx
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx
        rcases hx with ⟨hk, rfl⟩
        have hphi : phi i v.1 = 0 := by
          rw [hv1]; unfold phi; rw [if_neg hi]
        have heps : eps i v.2 = 0 := by omega
        have hne1 : v.2 ≠ .neg k := by
          intro heq; rw [heq] at heps; unfold eps at heps; rw [if_neg hi] at heps; simp [hk] at heps
        have hne0 : v.2 ≠ .zero := by
          intro heq; rw [heq] at heps; unfold eps at heps; rw [if_neg hi] at heps; simp at heps
        have hord1 : ord v.1 = n + 1 := by rw [hv1]; simp [ord]; omega
        have hord21 : ord v.2 ≠ n + 1 := fun heq => hne1 (ord_injective (by rw [heq, ← hord1, hv1]))
        have hord20 : ord v.2 ≠ n := fun heq => hne0 (ord_injective (by rw [heq]; rfl))
        have hordz : ord (Letter.zero : Letter n) = n := rfl
        refine ⟨by omega, ?_⟩
        rintro ⟨_, h2⟩
        exact hne0 h2

private lemma tensorF_hwBar_none {n : ℕ} (hn : 0 < n) (i : Fin n) :
    tensorF i (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) = none := by
  unfold tensorF
  have hnotgt : ¬ phi i (.pos ⟨0, hn⟩) > eps i (.neg ⟨0, hn⟩) := by
    unfold phi eps
    split_ifs <;> by_cases hi0 : i.1 = 0 <;> simp [hi0]
  rw [if_neg hnotgt]
  have hf : fOp i (.neg ⟨0, hn⟩) = none := by
    unfold fOp
    split_ifs <;> simp
  rw [hf]
  rfl

private lemma highest_hwBar {n : ℕ} (hn : 0 < n) :
    Highest (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) := by
  by_cases hn2 : 2 ≤ n
  · exact (highest_iff_ge2 hn2 _).mpr (Or.inr (Or.inr rfl))
  · have hn1 : n = 1 := by omega
    subst hn1
    exact (highest_iff_n1 _).mpr (Or.inr (Or.inr rfl))

private noncomputable def top {n : ℕ} (hn : 0 < n) (w : Letter n × Letter n) :
    Letter n × Letter n :=
  by
    classical
    exact
      if inRow w then (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩)
      else if w = (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) then (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)
      else (.pos ⟨0, hn⟩, if h2 : 2 ≤ n then .pos ⟨1, h2⟩ else .zero)

private lemma edge_top {n : ℕ} (hn : 0 < n) {u v : Letter n × Letter n} (h : Edge u v) :
    top hn v = top hn u := by
  rcases h with ⟨i, hi⟩
  have hrow : inRow u ↔ inRow v :=
    ⟨fun hu => inRow_closed_f hu hi,
     fun hv => inRow_closed_e hv ((tensorF_iff_tensorE i u v).mp hi)⟩
  have huBar : u ≠ (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) := by
    rintro rfl
    rw [tensorF_hwBar_none hn i] at hi
    cases hi
  have hvBar : v ≠ (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) := by
    rintro rfl
    have he := (tensorF_iff_tensorE i u _).mp hi
    rw [highest_hwBar hn i] at he
    cases he
  unfold top
  by_cases hu : inRow u
  · have hv : inRow v := hrow.mp hu
    simp [hu, hv]
  · have hv : ¬ inRow v := fun h1 => hu (hrow.mpr h1)
    simp [hu, hv, huBar, hvBar]

private lemma top_eq_self_iff_highest {n : ℕ} (hn : 0 < n) (w : Letter n × Letter n) :
    w = top hn w ↔ Highest w := by
  have hrow11 : inRow (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) := by
    refine ⟨le_refl _, ?_⟩; rintro ⟨h, _⟩; cases h
  have hrowBar : ¬ inRow (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) := by
    rintro ⟨hle, _⟩; simp [ord] at hle; omega
  by_cases hn2 : 2 ≤ n
  · have hrow12 : ¬ inRow (.pos ⟨0, hn⟩, .pos ⟨1, hn2⟩) := by
      rintro ⟨hle, _⟩; simp [ord] at hle
    have hne12 : (Letter.pos ⟨0, hn⟩, Letter.pos ⟨1, hn2⟩) ≠
        (Letter.pos ⟨0, hn⟩, Letter.neg ⟨0, hn⟩) := by
      intro h; injection h with _ h2; cases h2
    rw [highest_iff_ge2 hn2]
    constructor
    · intro h
      unfold top at h
      split_ifs at h
      · left; exact h
      · right; right; exact h
      · right; left; simpa [hn2] using h
    · rintro (rfl | rfl | rfl)
      · unfold top; simp [hrow11]
      · unfold top; simp [hrow12, hne12, hn2]
      · unfold top; simp [hrowBar]
  · have hn1 : n = 1 := by omega
    subst hn1
    have hrow10 : ¬ inRow (.pos ⟨0, hn⟩, .zero) := by
      rintro ⟨hle, _⟩; simp [ord] at hle
    have hne10 : (Letter.pos ⟨0, hn⟩, Letter.zero) ≠
        (Letter.pos ⟨0, hn⟩, Letter.neg ⟨0, hn⟩) := by
      intro h; injection h with _ h2; cases h2
    rw [highest_iff_n1]
    constructor
    · intro h
      unfold top at h
      split_ifs at h
      · left; exact h
      · right; right; exact h
      · right; left; simpa using h
    · rintro (rfl | rfl | rfl)
      · unfold top; rw [if_pos hrow11]
      · unfold top; rw [if_neg hrow10, if_neg hne10, dif_neg (show ¬ (2 ≤ 1) by omega)]
      · unfold top; rw [if_neg hrowBar, if_pos rfl]

private lemma reaches_from_top {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (w : Letter n × Letter n), ord w.1 + ord w.2 = k →
      Relation.ReflTransGen Edge (top hn w) w := by
  intro k
  induction k with
  | zero =>
    intro w hk
    have h1 : ord w.1 = 0 := by omega
    have h2 : ord w.2 = 0 := by omega
    have hw1 : w.1 = .pos ⟨0, hn⟩ := ord_injective (by rw [h1]; rfl)
    have hw2 : w.2 = .pos ⟨0, hn⟩ := ord_injective (by rw [h2]; rfl)
    have hw : w = (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) := Prod.ext hw1 hw2
    subst hw
    have htop : top hn (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) = (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) := by
      unfold top
      have : inRow (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) := ⟨le_refl _, fun ⟨h, _⟩ => by cases h⟩
      simp [this]
    rw [htop]
  | succ k ih =>
    intro w hk
    by_cases hw : Highest w
    · rw [← (top_eq_self_iff_highest hn w).mpr hw]
    · unfold Highest at hw
      push Not at hw
      rcases hw with ⟨i, hi⟩
      rw [Option.ne_none_iff_exists'] at hi
      rcases hi with ⟨u, hu⟩
      have he : Edge u w := ⟨i, (tensorF_iff_tensorE i u w).mpr hu⟩
      have hrank := edge_rank he
      have htop := edge_top hn he
      rw [htop]
      exact (ih u (by omega)).tail he

private lemma mem_component_iff {n : ℕ} (hn : 0 < n) {u : Letter n × Letter n}
    (hu : Highest u) (v : Letter n × Letter n) :
    v ∈ component u ↔ top hn v = u := by
  have htu : top hn u = u := ((top_eq_self_iff_highest hn u).mpr hu).symm
  constructor
  · intro hv
    change Relation.ReflTransGen Edge u v at hv
    induction hv with
    | refl => exact htu
    | tail _ e ih => exact (edge_top hn e).trans ih
  · intro hv
    change Relation.ReflTransGen Edge u v
    rw [← hv]
    exact reaches_from_top hn (ord v.1 + ord v.2) v rfl

private lemma component_hw1_eq {n : ℕ} (hn : 0 < n) :
    component (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) =
      {w | NakashimaPair (le_refl 1) (singleCol w.1) (singleCol w.2)} := by
  have hh : Highest (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) := by
    by_cases hn2 : 2 ≤ n
    · exact (highest_iff_ge2 hn2 _).mpr (Or.inl rfl)
    · have hn1 : n = 1 := by omega
      subst hn1
      exact (highest_iff_n1 _).mpr (Or.inl rfl)
  ext w
  rw [mem_component_iff hn hh, Set.mem_ofPred_eq, nakashimaPair_one_iff]
  unfold top
  by_cases h : inRow w
  · simp only [if_pos h, true_iff]
    exact h
  · simp only [if_neg h]
    constructor
    · intro heq
      split_ifs at heq <;> simp at heq
    · intro hrow
      exact (h hrow).elim

private lemma component_hwBar_eq {n : ℕ} (hn : 0 < n) :
    component (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) = {(.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)} := by
  ext w
  rw [mem_component_iff hn (highest_hwBar hn), Set.mem_singleton_iff]
  unfold top
  by_cases h : inRow w
  · simp [h]
    rintro rfl
    rcases h with ⟨hle, _⟩
    simp [ord] at hle
    omega
  · simp [h]
    by_cases hbar : w = (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)
    · simp [hbar]
    · simp [hbar]
      split_ifs <;> simp

private lemma component_hwMid_eq {n : ℕ} (hn : 0 < n) :
    component (.pos ⟨0, hn⟩, if h2 : 2 ≤ n then .pos ⟨1, h2⟩ else .zero) =
      {w | ¬ inRow w ∧ w ≠ (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)} := by
  have hh : Highest (.pos ⟨0, hn⟩, if h2 : 2 ≤ n then .pos ⟨1, h2⟩ else .zero) := by
    by_cases hn2 : 2 ≤ n
    · simp only [dif_pos hn2]; exact (highest_iff_ge2 hn2 _).mpr (Or.inr (Or.inl rfl))
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [dif_neg hn2]
      exact (highest_iff_n1 _).mpr (Or.inr (Or.inl rfl))
  ext w
  rw [mem_component_iff hn hh, Set.mem_ofPred_eq]
  unfold top
  by_cases h : inRow w
  · simp [h]
    split_ifs <;> simp
  · by_cases hbar : w = (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)
    · simp [hbar]
      split_ifs <;> simp
    · simp [h, hbar]

private lemma sum_range_succ_two (m : ℕ) :
    2 * (∑ k ∈ Finset.range m, (k + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma card_le_pairs (m : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 ≤ p.1.1)).card = m * (m + 1) := by
  have h1 : (Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 ≤ p.1.1)).card =
      ∑ a : Fin m, (Finset.univ.filter (fun b : Fin m => b.1 ≤ a.1)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hp
    · intro p1 _ p2 _ h
      have h' : p1.1 = p2.1 ∧ p1.2 = p2.2 := by simpa using h
      exact Prod.ext h'.1 h'.2
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      refine ⟨(x.1, x.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
  rw [h1]
  have h2 : ∀ a : Fin m, (Finset.univ.filter (fun b : Fin m => b.1 ≤ a.1)).card = a.1 + 1 := by
    intro a
    have hbij : (Finset.univ.filter (fun b : Fin m => b.1 ≤ a.1)).card =
        (Finset.range (a.1 + 1)).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp [Finset.mem_range]; omega
      · intro b1 _ b2 _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
    rw [hbij, Finset.card_range]
  simp_rw [h2]
  rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) m]
  exact sum_range_succ_two m

private lemma ncard_inRow (n : ℕ) :
    ({w : Letter n × Letter n | inRow w}).ncard = n * (2 * n + 3) := by
  let _ : Fintype (Letter n) := Fintype.ofEquiv (Fin (2 * n + 1)) (letterEquiv n).symm
  let e : (Letter n × Letter n) ≃ (Fin (2 * n + 1) × Fin (2 * n + 1)) :=
    (letterEquiv n).prodCongr (letterEquiv n)
  let S : Finset (Fin (2 * n + 1) × Fin (2 * n + 1)) :=
    Finset.univ.filter (fun p => p.2.1 ≤ p.1.1)
  let z : Fin (2 * n + 1) × Fin (2 * n + 1) := (⟨n, by omega⟩, ⟨n, by omega⟩)
  have hz : z ∈ S := by simp [S, z]
  have hS2 : 2 * S.card = (2 * n + 1) * (2 * n + 2) := card_le_pairs (2 * n + 1)
  have hS : S.card = (2 * n + 1) * (n + 1) := by nlinarith
  have hT : (S.erase z).card = n * (2 * n + 3) := by
    rw [Finset.card_erase_of_mem hz, hS]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [← hT, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun w _ => e w) ?_ ?_ ?_
  · intro w hw
    rcases hw with ⟨hle, hnz⟩
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨?_, by simp [S, e, letterEquiv, hle]⟩
    intro heq
    have h1 : ord w.1 = n := congrArg (fun p => p.1.1) heq
    have h2 : ord w.2 = n := congrArg (fun p => p.2.1) heq
    exact hnz ⟨ord_injective h1, ord_injective h2⟩
  · intro w1 w2 _ _ h
    exact e.injective h
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_erase] at hp
    rcases hp with ⟨hpz, hpS⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpS
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    refine ⟨?_, ?_⟩
    · change ord (ofOrd n p.2) ≤ ord (ofOrd n p.1)
      rw [ord_ofOrd, ord_ofOrd]
      exact hpS
    · rintro ⟨h1, h2⟩
      apply hpz
      have hp1 : p.1.1 = n := by rw [← ord_ofOrd p.1]; exact congrArg ord h1
      have hp2 : p.2.1 = n := by rw [← ord_ofOrd p.2]; exact congrArg ord h2
      exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)

private lemma ncard_hw1 {n : ℕ} (hn : 0 < n) :
    (component (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩)).ncard = n * (2 * n + 3) := by
  rw [component_hw1_eq hn]
  have heq : {w : Letter n × Letter n | NakashimaPair (le_refl 1) (singleCol w.1) (singleCol w.2)} =
      {w : Letter n × Letter n | inRow w} := by
    ext w; exact nakashimaPair_one_iff w
  rw [heq]
  exact ncard_inRow n

private lemma ncard_hwMid {n : ℕ} (hn : 0 < n) :
    (component (.pos ⟨0, hn⟩, if h2 : 2 ≤ n then .pos ⟨1, h2⟩ else .zero)).ncard =
      n * (2 * n + 1) := by
  let _ : Fintype (Letter n) := Fintype.ofEquiv (Fin (2 * n + 1)) (letterEquiv n).symm
  classical
  have hcardAll : Fintype.card (Letter n × Letter n) = (2 * n + 1) * (2 * n + 1) := by
    rw [Fintype.card_prod, Fintype.card_congr (letterEquiv n), Fintype.card_fin]
  let A : Set (Letter n × Letter n) := {w | inRow w}
  let B : Set (Letter n × Letter n) := {(.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)}
  let C : Set (Letter n × Letter n) := {w | ¬ inRow w ∧ w ≠ (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)}
  have hAB : Disjoint A B := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨hle, _⟩
    simp [ord] at hle
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_left]
    rintro w (hA | hB) ⟨hnA, hnB⟩
    · exact hnA hA
    · exact hnB hB
  have huniv : (A ∪ B) ∪ C = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, C, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    by_cases hA : inRow w
    · exact Or.inl (Or.inl hA)
    · by_cases hB : w = (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)
      · exact Or.inl (Or.inr hB)
      · exact Or.inr ⟨hA, hB⟩
  have hsum : A.ncard + B.ncard + C.ncard = (2 * n + 1) * (2 * n + 1) := by
    rw [← Set.ncard_union_eq hAB, ← Set.ncard_union_eq hABC, huniv, Set.ncard_univ, Nat.card_eq_fintype_card, hcardAll]
  rw [component_hwMid_eq hn]
  change C.ncard = n * (2 * n + 1)
  have hA : A.ncard = n * (2 * n + 3) := ncard_inRow n
  have hB : B.ncard = 1 := Set.ncard_singleton _
  rw [hA, hB] at hsum
  nlinarith

private lemma m_pos {n : ℕ} (i : Fin n) : (0 : ℚ) < (n : ℚ) - (i.1 : ℚ) - 1 / 2 := by
  have hi : (i.1 : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast i.2
  linarith

private lemma m_sq_sub_ne_zero {n : ℕ} {i j : Fin n} (hij : i < j) :
    ((n : ℚ) - (i.1 : ℚ) - 1 / 2) ^ 2 - ((n : ℚ) - (j.1 : ℚ) - 1 / 2) ^ 2 ≠ 0 := by
  have hmi := m_pos i
  have hmj := m_pos j
  have hlt : (i.1 : ℚ) < (j.1 : ℚ) := by exact_mod_cast hij
  nlinarith

private lemma weylDimB_zero (n : ℕ) : weylDimB n 0 = 1 := by
  unfold weylDimB
  simp only [Pi.zero_apply, Int.cast_zero, zero_add]
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      (((n : ℚ) - (i.1 : ℚ) - 1 / 2) ^ 2 - ((n : ℚ) - (j.1 : ℚ) - 1 / 2) ^ 2) /
      (((n : ℚ) - (i.1 : ℚ) - 1 / 2) ^ 2 - ((n : ℚ) - (j.1 : ℚ) - 1 / 2) ^ 2)) = 1 := by
    refine Finset.prod_eq_one (fun i _ => Finset.prod_eq_one (fun j hj => ?_))
    rw [Finset.mem_filter] at hj
    exact div_self (m_sq_sub_ne_zero hj.2)
  have h2 : (∏ i : Fin n, ((n : ℚ) - (i.1 : ℚ) - 1 / 2) / ((n : ℚ) - (i.1 : ℚ) - 1 / 2)) = 1 := by
    refine Finset.prod_eq_one (fun i _ => div_self (ne_of_gt (m_pos i)))
  rw [h1, h2, mul_one]

private lemma telescope_prod (n r : ℕ) (hr : r + 1 ≤ n) :
    (∏ k ∈ Finset.range r,
      (((k : ℚ) + 3) * (2 * (n : ℚ) - (k : ℚ))) /
      (((k : ℚ) + 1) * (2 * (n : ℚ) - (k : ℚ) - 2))) =
    (((r : ℚ) + 1) * ((r : ℚ) + 2) * (n : ℚ) * (2 * (n : ℚ) - 1)) /
    ((2 * (n : ℚ) - (r : ℚ)) * (2 * (n : ℚ) - (r : ℚ) - 1)) := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_add, sub_zero, one_mul]
    have hn : (n : ℚ) ≠ 0 := by
      have : 0 < n := by omega
      exact_mod_cast ne_of_gt this
    have h2n : 2 * (n : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    field_simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih (by omega)]
    push_cast
    have hr2 : (r : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast hr
    have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
    have h1 : 2 * (n : ℚ) - (r : ℚ) ≠ 0 := by linarith
    have h2 : 2 * (n : ℚ) - (r : ℚ) - 1 ≠ 0 := by linarith
    have h3 : 2 * (n : ℚ) - (r : ℚ) - 2 ≠ 0 := by linarith
    have h4 : 2 * (n : ℚ) - ((r : ℚ) + 1) ≠ 0 := by linarith
    have h5 : 2 * (n : ℚ) - ((r : ℚ) + 1) - 1 ≠ 0 := by linarith
    field_simp
    ring

private lemma weylDimB_two_omega1 (n : ℕ) (hn : 0 < n) :
    weylDimB n (Pi.single ⟨0, hn⟩ 2) = (n : ℚ) * (2 * (n : ℚ) + 3) := by
  unfold weylDimB
  let i0 : Fin n := ⟨0, hn⟩
  let μ : Fin n → ℤ := Pi.single i0 2
  let m : Fin n → ℚ := fun i => (n : ℚ) - (i.1 : ℚ) - 1 / 2
  let l : Fin n → ℚ := fun i => (μ i : ℚ) + m i
  change (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    ((l i) ^ 2 - (l j) ^ 2) / ((m i) ^ 2 - (m j) ^ 2)) * (∏ i : Fin n, l i / m i) = _
  have hl0 : l i0 = (n : ℚ) + 3 / 2 := by
    simp [l, μ, m, i0]; ring
  have hm0 : m i0 = (n : ℚ) - 1 / 2 := by
    simp [m, i0]
  have hli : ∀ i : Fin n, i ≠ i0 → l i = m i := by
    intro i hi
    simp [l, μ, Pi.single_eq_of_ne hi]
  have hn1q : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hprod2 : (∏ i : Fin n, l i / m i) = (2 * (n : ℚ) + 3) / (2 * (n : ℚ) - 1) := by
    rw [Finset.prod_eq_single i0]
    · rw [hl0, hm0]
      have hden1 : (n : ℚ) - 1 / 2 ≠ 0 := by linarith
      have hden2 : 2 * (n : ℚ) - 1 ≠ 0 := by linarith
      rw [div_eq_div_iff hden1 hden2]
      ring
    · intro i _ hi
      rw [hli i hi]
      exact div_self (ne_of_gt (m_pos i))
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hprod1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      ((l i) ^ 2 - (l j) ^ 2) / ((m i) ^ 2 - (m j) ^ 2)) = (n : ℚ) * (2 * (n : ℚ) - 1) := by
    rw [Finset.prod_eq_single i0]
    · have hbij : (∏ j ∈ Finset.univ.filter (fun j : Fin n => i0 < j),
          ((l i0) ^ 2 - (l j) ^ 2) / ((m i0) ^ 2 - (m j) ^ 2)) =
          ∏ k ∈ Finset.range (n - 1),
            (((k : ℚ) + 3) * (2 * (n : ℚ) - (k : ℚ))) /
            (((k : ℚ) + 1) * (2 * (n : ℚ) - (k : ℚ) - 2)) := by
        refine Finset.prod_bij (fun j _ => j.1 - 1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_range]
          have : 0 < j.1 := hj.2
          omega
        · intro j1 hj1 j2 hj2 h
          rw [Finset.mem_filter] at hj1 hj2
          have : 0 < j1.1 := hj1.2
          have : 0 < j2.1 := hj2.2
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k + 1, by omega⟩, ?_, by simp⟩
          simp [Fin.lt_def, i0]
        · intro j hj
          rw [Finset.mem_filter] at hj
          have hj0 : j ≠ i0 := ne_of_gt hj.2
          have hjpos : 0 < j.1 := hj.2
          rw [hli j hj0, hl0, hm0]
          have hcast : ((j.1 - 1 : ℕ) : ℚ) = (j.1 : ℚ) - 1 := by
            rw [Nat.cast_sub hjpos, Nat.cast_one]
          rw [hcast]
          dsimp [m]
          ring_nf
      rw [hbij, telescope_prod n (n - 1) (by omega)]
      have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hcast]
      have hnum : (((n : ℚ) - 1 + 1) * ((n : ℚ) - 1 + 2) * (n : ℚ) * (2 * (n : ℚ) - 1)) =
          ((n : ℚ) * ((n : ℚ) + 1)) * ((n : ℚ) * (2 * (n : ℚ) - 1)) := by ring
      have hden : ((2 * (n : ℚ) - ((n : ℚ) - 1)) * (2 * (n : ℚ) - ((n : ℚ) - 1) - 1)) =
          (n : ℚ) * ((n : ℚ) + 1) := by ring
      rw [hnum, hden]
      have hden0 : (n : ℚ) * ((n : ℚ) + 1) ≠ 0 := by nlinarith
      exact mul_div_cancel_left₀ _ hden0
    · intro i _ hi
      refine Finset.prod_eq_one (fun j hj => ?_)
      rw [Finset.mem_filter] at hj
      have hj0 : j ≠ i0 := by
        intro h; subst h; exact Nat.not_lt_zero i.1 hj.2
      rw [hli i hi, hli j hj0]
      exact div_self (m_sq_sub_ne_zero hj.2)
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hprod1, hprod2]
  have h2n : 2 * (n : ℚ) - 1 ≠ 0 := by linarith
  rw [mul_assoc, mul_div_cancel₀ _ h2n]

private lemma weylDimB_omega2 (n : ℕ) (hn2 : 2 ≤ n) :
    weylDimB n (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, hn2⟩ 1) =
      (n : ℚ) * (2 * (n : ℚ) + 1) := by
  unfold weylDimB
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn2⟩
  let μ : Fin n → ℤ := Pi.single i0 1 + Pi.single i1 1
  let m : Fin n → ℚ := fun i => (n : ℚ) - (i.1 : ℚ) - 1 / 2
  let l : Fin n → ℚ := fun i => (μ i : ℚ) + m i
  change (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    ((l i) ^ 2 - (l j) ^ 2) / ((m i) ^ 2 - (m j) ^ 2)) * (∏ i : Fin n, l i / m i) = _
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hn2q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
  have hl0 : l i0 = (n : ℚ) + 1 / 2 := by
    simp [l, μ, m, i0, Pi.single_eq_of_ne h01]; ring
  have hl1 : l i1 = m i0 := by
    simp [l, μ, m, i0, i1]; ring
  have hm0 : m i0 = (n : ℚ) - 1 / 2 := by simp [m, i0]
  have hm1 : m i1 = (n : ℚ) - 3 / 2 := by simp [m, i1]; ring
  have hli : ∀ i : Fin n, i ≠ i0 → i ≠ i1 → l i = m i := by
    intro i h0 h1
    simp [l, μ, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
  have hprod2 : (∏ i : Fin n, l i / m i) = (2 * (n : ℚ) + 1) / (2 * (n : ℚ) - 3) := by
    have hsplit : (∏ i : Fin n, l i / m i) =
        (l i0 / m i0) * (l i1 / m i1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      have h1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.mul_prod_erase _ _ h1mem]
      have hrest : (∏ i ∈ (Finset.univ.erase i0).erase i1, l i / m i) = 1 := by
        refine Finset.prod_eq_one (fun i hi => ?_)
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        rw [hli i hi.2.1 hi.1]
        exact div_self (ne_of_gt (m_pos i))
      rw [hrest, mul_one]
    rw [hsplit, hl1, hl0, hm0, hm1]
    have hden0 : (n : ℚ) - 1 / 2 ≠ 0 := by linarith
    have hden1 : (n : ℚ) - 3 / 2 ≠ 0 := by linarith
    have h2n3 : 2 * (n : ℚ) - 3 ≠ 0 := by linarith
    rw [div_mul_div_cancel₀ hden0, div_eq_div_iff hden1 h2n3]
    ring
  have hprod1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      ((l i) ^ 2 - (l j) ^ 2) / ((m i) ^ 2 - (m j) ^ 2)) = (n : ℚ) * (2 * (n : ℚ) - 3) := by
    let F : Fin n → ℚ := fun i =>
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((l i) ^ 2 - (l j) ^ 2) / ((m i) ^ 2 - (m j) ^ 2)
    change (∏ i : Fin n, F i) = _
    have hsplit : (∏ i : Fin n, F i) = F i0 * F i1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      have h1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.mul_prod_erase _ _ h1mem]
      have hrest : (∏ i ∈ (Finset.univ.erase i0).erase i1, F i) = 1 := by
        refine Finset.prod_eq_one (fun i hi => ?_)
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        refine Finset.prod_eq_one (fun j hj => ?_)
        rw [Finset.mem_filter] at hj
        have hi2 : 2 ≤ i.1 := by
          have : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
          have : i.1 ≠ 1 := fun h => hi.1 (Fin.ext h)
          omega
        have hj0 : j ≠ i0 := fun h => by subst h; exact Nat.not_lt_zero i.1 hj.2
        have hj1 : j ≠ i1 := fun h => by subst h; have : i.1 < 1 := hj.2; omega
        rw [hli i hi.2.1 hi.1, hli j hj0 hj1]
        exact div_self (m_sq_sub_ne_zero hj.2)
      rw [hrest, mul_one]
    rw [hsplit]
    let S1 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => i1 < j)
    have hS0 : Finset.univ.filter (fun j : Fin n => i0 < j) = insert i1 S1 := by
      ext j
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, i0, i1]
      constructor
      · intro hj
        by_cases h1 : j.1 = 1
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (by omega)
      · rintro (rfl | hj)
        · simp
        · omega
    have h1notmem : i1 ∉ S1 := by simp [S1]
    have hF0 : F i0 = (((l i0) ^ 2 - (l i1) ^ 2) / ((m i0) ^ 2 - (m i1) ^ 2)) *
        (∏ j ∈ S1, ((l i0) ^ 2 - (l j) ^ 2) / ((m i0) ^ 2 - (m j) ^ 2)) := by
      dsimp [F]
      rw [hS0, Finset.prod_insert h1notmem]
    have hpair : F i0 * F i1 =
        (((l i0) ^ 2 - (l i1) ^ 2) / ((m i0) ^ 2 - (m i1) ^ 2)) *
        (∏ j ∈ S1, ((l i0) ^ 2 - (m j) ^ 2) / ((m i1) ^ 2 - (m j) ^ 2)) := by
      rw [hF0, mul_assoc]
      congr 1
      dsimp [F]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hjgt1 : i1 < j := (Finset.mem_filter.mp hj).2
      have hjgt0 : i0 < j := lt_trans (show i0 < i1 by simp [Fin.lt_def, i0, i1]) hjgt1
      have hj0 : j ≠ i0 := ne_of_gt hjgt0
      have hj1 : j ≠ i1 := ne_of_gt hjgt1
      rw [hli j hj0 hj1, hl1]
      have hden0 : (m i0) ^ 2 - (m j) ^ 2 ≠ 0 := m_sq_sub_ne_zero hjgt0
      have hden1 : (m i1) ^ 2 - (m j) ^ 2 ≠ 0 := m_sq_sub_ne_zero hjgt1
      field_simp
    rw [hpair]
    have hbij : (∏ j ∈ S1, ((l i0) ^ 2 - (m j) ^ 2) / ((m i1) ^ 2 - (m j) ^ 2)) =
        ∏ k ∈ Finset.range (n - 2),
          (((k : ℚ) + 3) * (2 * ((n - 1 : ℕ) : ℚ) - (k : ℚ))) /
          (((k : ℚ) + 1) * (2 * ((n - 1 : ℕ) : ℚ) - (k : ℚ) - 2)) := by
      refine Finset.prod_bij (fun j _ => j.1 - 2) ?_ ?_ ?_ ?_
      · intro j hj
        have : 1 < j.1 := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_range]; omega
      · intro j1 hj1 j2 hj2 h
        have : 1 < j1.1 := (Finset.mem_filter.mp hj1).2
        have : 1 < j2.1 := (Finset.mem_filter.mp hj2).2
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k + 2, by omega⟩, ?_, by simp⟩
        simp [S1, Fin.lt_def, i1]
      · intro j hj
        have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hcastj : ((j.1 - 2 : ℕ) : ℚ) = (j.1 : ℚ) - 2 := by
          rw [Nat.cast_sub hj2]; norm_num
        have hcastn : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcastj, hcastn, hl0, hm1]
        dsimp [m]
        ring_nf
    rw [hbij, telescope_prod (n - 1) (n - 2) (by omega), hl1, hl0, hm0, hm1]
    have hcast1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
      rw [Nat.cast_sub hn2]; norm_num
    rw [hcast1, hcast2]
    have hfirst : (((n : ℚ) + 1 / 2) ^ 2 - ((n : ℚ) - 1 / 2) ^ 2) /
        (((n : ℚ) - 1 / 2) ^ 2 - ((n : ℚ) - 3 / 2) ^ 2) = (n : ℚ) / ((n : ℚ) - 1) := by
      have hnum : ((n : ℚ) + 1 / 2) ^ 2 - ((n : ℚ) - 1 / 2) ^ 2 = 2 * (n : ℚ) := by ring
      have hden : ((n : ℚ) - 1 / 2) ^ 2 - ((n : ℚ) - 3 / 2) ^ 2 = 2 * ((n : ℚ) - 1) := by ring
      rw [hnum, hden]
      have h2 : (2 : ℚ) ≠ 0 := by norm_num
      exact mul_div_mul_left _ _ h2
    have hsecond : (((n : ℚ) - 2 + 1) * ((n : ℚ) - 2 + 2) * ((n : ℚ) - 1) *
          (2 * ((n : ℚ) - 1) - 1)) /
        ((2 * ((n : ℚ) - 1) - ((n : ℚ) - 2)) *
          (2 * ((n : ℚ) - 1) - ((n : ℚ) - 2) - 1)) =
        ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) := by
      have hnum : (((n : ℚ) - 2 + 1) * ((n : ℚ) - 2 + 2) * ((n : ℚ) - 1) *
            (2 * ((n : ℚ) - 1) - 1)) =
          ((n : ℚ) * ((n : ℚ) - 1)) * (((n : ℚ) - 1) * (2 * (n : ℚ) - 3)) := by ring
      have hden : ((2 * ((n : ℚ) - 1) - ((n : ℚ) - 2)) *
            (2 * ((n : ℚ) - 1) - ((n : ℚ) - 2) - 1)) =
          (n : ℚ) * ((n : ℚ) - 1) := by ring
      rw [hnum, hden]
      have hden0 : (n : ℚ) * ((n : ℚ) - 1) ≠ 0 := by nlinarith
      exact mul_div_cancel_left₀ _ hden0
    rw [hfirst, hsecond]
    have hn1 : (n : ℚ) - 1 ≠ 0 := by linarith
    rw [← mul_assoc, div_mul_cancel₀ _ hn1]
  rw [hprod1, hprod2]
  have h2n3 : 2 * (n : ℚ) - 3 ≠ 0 := by linarith
  rw [mul_assoc, mul_div_cancel₀ _ h2n3]

private lemma weylDimB_n1_omega1 :
    weylDimB 1 (Pi.single ⟨0, by omega⟩ 1) = 3 := by
  unfold weylDimB
  have hfilter : Finset.univ.filter (fun x : Fin 1 => (0 : Fin 1) < x) = ∅ := by
    ext j
    simp [Subsingleton.elim j 0]
  simp only [Fin.prod_univ_one]
  rw [hfilter, Finset.prod_empty, one_mul]
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0, Pi.single_eq_same]
  norm_num

private lemma tensorWt_hw1 {n : ℕ} (hn : 0 < n) :
    tensorWt (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) = Pi.single ⟨0, hn⟩ 2 := by
  ext i
  unfold tensorWt wt
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

private lemma tensorWt_hw1_two_smul {n : ℕ} (hn : 0 < n) :
    tensorWt (.pos ⟨0, hn⟩, .pos ⟨0, hn⟩) = 2 • wt (.pos ⟨0, hn⟩) := by
  unfold tensorWt
  rw [two_smul]

private lemma tensorWt_hwBar {n : ℕ} (hn : 0 < n) :
    tensorWt (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩) = 0 := by
  ext i
  unfold tensorWt wt
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

private lemma tensorWt_hw2 {n : ℕ} (hn2 : 2 ≤ n) :
    tensorWt (.pos ⟨0, by omega⟩, .pos ⟨1, hn2⟩) =
      Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, hn2⟩ 1 := by
  rfl

private lemma tensorWt_n1_mid :
    tensorWt ((.pos ⟨0, by omega⟩, .zero) : Letter 1 × Letter 1) =
      Pi.single ⟨0, by omega⟩ 1 := by
  ext i
  unfold tensorWt wt
  simp

private lemma highest_ncard_eq_weylDimB {n : ℕ} (hn : 0 < n)
    (w : Letter n × Letter n) (hw : Highest w) :
    ((component w).ncard : ℚ) = weylDimB n (tensorWt w) := by
  by_cases hn2 : 2 ≤ n
  · rcases (highest_iff_ge2 hn2 w).mp hw with rfl | rfl | rfl
    · rw [ncard_hw1 hn, tensorWt_hw1 hn, weylDimB_two_omega1 n hn]
      push_cast; ring
    · have hmid := ncard_hwMid hn
      simp only [dif_pos hn2] at hmid
      rw [hmid, tensorWt_hw2 hn2, weylDimB_omega2 n hn2]
      push_cast; ring
    · rw [component_hwBar_eq hn, Set.ncard_singleton, tensorWt_hwBar hn, weylDimB_zero n]
      norm_num
  · have hn1 : n = 1 := by omega
    subst hn1
    rcases (highest_iff_n1 w).mp hw with rfl | rfl | rfl
    · rw [ncard_hw1 (by omega), tensorWt_hw1 (by omega), weylDimB_two_omega1 1 (by omega)]
      norm_num
    · have hmid := ncard_hwMid (n := 1) (by omega)
      simp only [dif_neg (show ¬ (2 ≤ 1) by omega)] at hmid
      rw [hmid, tensorWt_n1_mid, weylDimB_n1_omega1]
      norm_num
    · rw [component_hwBar_eq (by omega), Set.ncard_singleton, tensorWt_hwBar (by omega),
        weylDimB_zero 1]
      norm_num

end OMA.P_mo_99550_c3

theorem OMA.solution : type_of% @OMA.S_mo_99550_c3.main := by
  open OMA.S_mo_99550_c3 OMA.P_mo_99550_c3 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n N h1N u v
    exact ⟨not_inABConfig_one n N h1N u v, satisfiesMN2_one n N h1N u v⟩
  · intro n hn
    dsimp only
    exact ⟨component_hw1_eq hn, tensorWt_hw1_two_smul hn, tensorWt_hw1 hn,
      ncard_hw1 hn, highest_ncard_eq_weylDimB hn⟩
  · intro n hn2
    dsimp only
    have hn : 0 < n := by omega
    have hmid := component_hwMid_eq hn
    simp only [dif_pos hn2] at hmid
    have hmid' : component (.pos ⟨0, hn⟩, .pos ⟨1, hn2⟩) =
        {w | ¬ NakashimaPair (le_refl 1) (singleCol w.1) (singleCol w.2) ∧
          w ≠ (.pos ⟨0, hn⟩, .neg ⟨0, hn⟩)} := by
      rw [hmid]
      ext w
      simp only [Set.mem_ofPred_eq, nakashimaPair_one_iff]
      rfl
    have hcard := ncard_hwMid hn
    simp only [dif_pos hn2] at hcard
    refine ⟨highest_iff_ge2 hn2, hmid', component_hwBar_eq hn, tensorWt_hw2 hn2, hcard, ?_⟩
    rw [component_hwBar_eq hn, Set.ncard_singleton]
  · rw [weylDimB_two_omega1 2 (by omega)]
    norm_num
  · rw [weylDimB_omega2 2 (by omega)]
    norm_num
