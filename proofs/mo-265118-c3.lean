import OMAStatements.S_mo_265118_c3

/-!
Proof of OMA.S_mo_265118_c3.main.

The juxtaposition isomorphism, distance scaling, and recoverability lifting
arguments adapt the proof pattern of mo-265118-c2 from two copies to any
r >= 1 copies, and combine it with column-equivalence and dual-code
characterizations of minimal form and minimal nonzero recoverable words.
-/

namespace OMA.P_mo_265118_c3

open OMA.S_mo_265118_c3

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

lemma zmod2_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rfl
  · exact False.elim (h rfl)

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · simp at h
  · simp at h
  · rfl

lemma word_ext_eq_one {ι : Type} {x y : Word ι} (h : ∀ j, x j = 1 ↔ y j = 1) : x = y := by
  funext j
  rcases zmod2_eq_zero_or_one (x j) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y j) with hy | hy
  · rw [hx, hy]
  · have := (h j).mpr hy
    rw [hx] at this
    exact False.elim (zero_ne_one this)
  · have := (h j).mp hx
    rw [hy] at this
    exact False.elim (zero_ne_one this)
  · rw [hx, hy]

lemma exists_eq_one_of_ne_zero {ι : Type} {x : Word ι} (hx : x ≠ 0) : ∃ i, x i = 1 := by
  by_contra h
  push Not at h
  apply hx
  funext i
  exact zmod2_eq_zero_of_ne_one (h i)

lemma prod_eq_one_imp_forall {m : ℕ} {f : Fin m → ZMod 2} (h : (∏ t, f t) = 1) :
    ∀ t, f t = 1 := by
  intro t
  by_contra ht
  have h0 : f t = 0 := zmod2_eq_zero_of_ne_one ht
  have hp : (∏ s, f s) = 0 := Finset.prod_eq_zero (Finset.mem_univ t) h0
  rw [hp] at h
  exact zero_ne_one h

lemma recoverable_exists_mem {ι : Type} {C : Submodule (ZMod 2) (Word ι)}
    {x : Word ι} {i : ι} (hrec : recoverable C x) (hi : x i = 1) :
    ∃ c ∈ C, c i = 1 := by
  rcases hrec with ⟨m, hm, w, hw⟩
  have hprod : (∏ t, (w t).val i) = 1 := by rw [hw i, hi]
  have h0 : (w ⟨0, hm⟩).val i = 1 := prod_eq_one_imp_forall hprod ⟨0, hm⟩
  exact ⟨(w ⟨0, hm⟩).val, (w ⟨0, hm⟩).property, h0⟩

lemma recoverable_eq_one_of_colEq {ι : Type} {C : Submodule (ZMod 2) (Word ι)}
    {x : Word ι} {i j : ι} (hrec : recoverable C x) (hi : x i = 1)
    (heq : ∀ c ∈ C, c j = c i) : x j = 1 := by
  rcases hrec with ⟨m, hm, w, hw⟩
  have hprod : (∏ t, (w t).val i) = 1 := by rw [hw i, hi]
  have hall : ∀ t, (w t).val i = 1 := prod_eq_one_imp_forall hprod
  rw [← hw j]
  have hj : ∀ t, (w t).val j = 1 := fun t => by
    rw [heq (w t).val (w t).property, hall t]
  simp [hj]

lemma exists_sep_one_zero {ι : Type} {C : Submodule (ZMod 2) (Word ι)} {i j : ι}
    (hc0 : ∃ c ∈ C, c i = 1) (hsep : ∃ d ∈ C, d j ≠ d i) :
    ∃ u ∈ C, u i = 1 ∧ u j = 0 := by
  rcases hc0 with ⟨c, hcC, hci⟩
  rcases zmod2_eq_zero_or_one (c j) with hcj | hcj
  · exact ⟨c, hcC, hci, hcj⟩
  · rcases hsep with ⟨d, hdC, hdji⟩
    rcases zmod2_eq_zero_or_one (d i) with hdi | hdi
    · have hdj : d j = 1 := by
        rw [hdi] at hdji
        exact (zmod2_ne_zero_iff (d j)).mp hdji
      refine ⟨c + d, C.add_mem hcC hdC, ?_, ?_⟩
      · change c i + d i = 1
        rw [hci, hdi, add_zero]
      · change c j + d j = 0
        rw [hcj, hdj]
        decide
    · have hdj : d j = 0 := by
        rw [hdi] at hdji
        exact zmod2_eq_zero_of_ne_one hdji
      exact ⟨d, hdC, hdi, hdj⟩

lemma recoverable_of_colClass {n : ℕ} {C : Submodule (ZMod 2) (Word (Fin n))}
    {i : Fin n} (hc0 : ∃ c ∈ C, c i = 1) {x : Word (Fin n)}
    (hx : ∀ j, x j = 1 ↔ ∀ c ∈ C, c j = c i) : recoverable C x := by
  classical
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hchoice : ∀ t : Fin n, ∃ u : C, u.val i = 1 ∧
      ((∃ d ∈ C, d t ≠ d i) → u.val t = 0) := by
    intro t
    by_cases hsep : ∃ d ∈ C, d t ≠ d i
    · rcases exists_sep_one_zero hc0 hsep with ⟨u, huC, hui, hut⟩
      exact ⟨⟨u, huC⟩, hui, fun _ => hut⟩
    · rcases hc0 with ⟨c, hcC, hci⟩
      exact ⟨⟨c, hcC⟩, hci, fun h => False.elim (hsep h)⟩
  choose w hw1 hw0 using hchoice
  refine ⟨n, hn, w, ?_⟩
  intro j
  by_cases heq : ∀ c ∈ C, c j = c i
  · have hxj : x j = 1 := (hx j).mpr heq
    rw [hxj]
    have hall : ∀ t : Fin n, (w t).val j = 1 := fun t => by
      rw [heq (w t).val (w t).property, hw1 t]
    simp [hall]
  · have hsep : ∃ d ∈ C, d j ≠ d i := by
      push Not at heq
      exact heq
    have hxj : x j = 0 := zmod2_eq_zero_of_ne_one (fun h => heq ((hx j).mp h))
    rw [hxj]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hw0 j hsep)

lemma recoverable_single_iff {n : ℕ} (C : Submodule (ZMod 2) (Word (Fin n))) (i : Fin n) :
    recoverable C (Pi.single i 1) ↔
      (∃ c ∈ C, c i = 1) ∧ ∀ j : Fin n, j ≠ i → ∃ c ∈ C, c i ≠ c j := by
  constructor
  · intro hrec
    have hi : (Pi.single i (1 : ZMod 2) : Word (Fin n)) i = 1 := by simp
    refine ⟨recoverable_exists_mem hrec hi, ?_⟩
    intro j hji
    by_contra hall
    push Not at hall
    have hj : (Pi.single i (1 : ZMod 2) : Word (Fin n)) j = 1 :=
      recoverable_eq_one_of_colEq hrec hi (fun c hc => (hall c hc).symm)
    simp [Pi.single_eq_of_ne hji] at hj
  · rintro ⟨hc0, hsep⟩
    apply recoverable_of_colClass hc0
    intro j
    constructor
    · intro hj c hc
      by_cases hji : j = i
      · rw [hji]
      · simp [Pi.single_eq_of_ne hji] at hj
    · intro hall
      by_cases hji : j = i
      · subst hji
        simp
      · rcases hsep j hji with ⟨c, hcC, hcij⟩
        exact False.elim (hcij (hall c hcC).symm)

lemma minimalRecoverable_iff {n : ℕ} (C : Submodule (ZMod 2) (Word (Fin n)))
    (x : Word (Fin n)) :
    minimalRecoverable C x ↔
      ∃ i : Fin n, (∃ c ∈ C, c i = 1) ∧ ∀ j : Fin n, x j = 1 ↔ ∀ c ∈ C, c j = c i := by
  classical
  constructor
  · rintro ⟨hrec, hxne, hmin⟩
    rcases exists_eq_one_of_ne_zero hxne with ⟨i, hxi⟩
    have hc0 : ∃ c ∈ C, c i = 1 := recoverable_exists_mem hrec hxi
    let b : Word (Fin n) := fun j => if ∀ c ∈ C, c j = c i then 1 else 0
    have hb_iff : ∀ j, b j = 1 ↔ ∀ c ∈ C, c j = c i := by
      intro j
      simp [b]
    have hbrec : recoverable C b := recoverable_of_colClass hc0 hb_iff
    have hbne : b ≠ 0 := by
      intro h0
      have : b i = 0 := congrFun h0 i
      have hbi : b i = 1 := (hb_iff i).mpr (fun _ _ => rfl)
      rw [hbi] at this
      exact one_ne_zero this
    have hsub : ∀ j, b j = 1 → x j = 1 := fun j hbj =>
      recoverable_eq_one_of_colEq hrec hxi ((hb_iff j).mp hbj)
    have hbx : b = x := hmin b hbrec hbne hsub
    refine ⟨i, hc0, ?_⟩
    intro j
    rw [← hbx]
    exact hb_iff j
  · rintro ⟨i, hc0, hx⟩
    have hrec : recoverable C x := recoverable_of_colClass hc0 hx
    have hxi : x i = 1 := (hx i).mpr (fun _ _ => rfl)
    have hxne : x ≠ 0 := by
      intro h0
      have : x i = 0 := congrFun h0 i
      rw [hxi] at this
      exact one_ne_zero this
    refine ⟨hrec, hxne, ?_⟩
    intro y hyrec hyne hsub
    rcases exists_eq_one_of_ne_zero hyne with ⟨j0, hyj0⟩
    have hxj0 : x j0 = 1 := hsub j0 hyj0
    have heq0 : ∀ c ∈ C, c j0 = c i := (hx j0).mp hxj0
    apply word_ext_eq_one
    intro j
    constructor
    · exact hsub j
    · intro hxj
      have heqj : ∀ c ∈ C, c j = c i := (hx j).mp hxj
      exact recoverable_eq_one_of_colEq hyrec hyj0 (fun c hc => (heqj c hc).trans (heq0 c hc).symm)

lemma encode_single {k : ℕ} {ι : Type} (G : Matrix (Fin k) ι (ZMod 2))
    (row : Fin k) (j : ι) :
    encode G (Pi.single row 1) j = G row j := by
  change (∑ r, (Pi.single row (1 : ZMod 2) : Word (Fin k)) r * G r j) = G row j
  rw [Finset.sum_eq_single row]
  · simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · intro h
    exact False.elim (h (Finset.mem_univ row))

lemma exists_mem_range_eq_one_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (i : Fin n) :
    (∃ c ∈ LinearMap.range (encode G), c i = 1) ↔ (fun row => G row i) ≠ 0 := by
  constructor
  · rintro ⟨c, ⟨a, rfl⟩, hai⟩ h0
    have : encode G a i = 0 := by
      change (∑ row, a row * G row i) = 0
      have hG : ∀ row, G row i = 0 := fun row => congrFun h0 row
      simp [hG]
    rw [this] at hai
    exact zero_ne_one hai
  · intro hne
    rcases exists_eq_one_of_ne_zero hne with ⟨row, hrow⟩
    refine ⟨encode G (Pi.single row 1), ⟨Pi.single row 1, rfl⟩, ?_⟩
    rw [encode_single, hrow]

lemma colEq_range_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (i j : Fin n) :
    (∀ c ∈ LinearMap.range (encode G), c j = c i) ↔
      (fun row => G row j) = (fun row => G row i) := by
  constructor
  · intro hall
    funext row
    have h := hall (encode G (Pi.single row 1)) ⟨Pi.single row 1, rfl⟩
    rw [encode_single, encode_single] at h
    exact h
  · rintro hcol c ⟨a, rfl⟩
    change (∑ row, a row * G row j) = ∑ row, a row * G row i
    exact Finset.sum_congr rfl fun row _ => by rw [congrFun hcol row]

lemma minimalForm_iff_cols {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    minimalForm (LinearMap.range (encode G)) ↔
      (∀ i : Fin n, (fun row => G row i) ≠ 0) ∧
      Function.Injective (fun i : Fin n => fun row : Fin k => G row i) := by
  constructor
  · intro hmin
    constructor
    · intro i
      have hi := (recoverable_single_iff (LinearMap.range (encode G)) i).mp (hmin i)
      exact (exists_mem_range_eq_one_iff G i).mp hi.1
    · intro i j hij
      by_contra hne
      have hi := (recoverable_single_iff (LinearMap.range (encode G)) i).mp (hmin i)
      rcases hi.2 j (Ne.symm hne) with ⟨c, hc, hcij⟩
      have heq : ∀ c ∈ LinearMap.range (encode G), c j = c i :=
        (colEq_range_iff G i j).mpr hij.symm
      exact hcij (heq c hc).symm
  · rintro ⟨hnz, hinj⟩ i
    rw [recoverable_single_iff]
    refine ⟨(exists_mem_range_eq_one_iff G i).mpr (hnz i), ?_⟩
    intro j hji
    by_contra hall
    push Not at hall
    have hcol : (fun row => G row j) = (fun row => G row i) :=
      (colEq_range_iff G i j).mp (fun c hc => (hall c hc).symm)
    exact hji (hinj hcol)

lemma weight_eq_card_filter {ι : Type} [Fintype ι] [DecidableEq ι] (u : Word ι) :
    weight u = (Finset.univ.filter (fun j => u j ≠ 0)).card := by
  unfold weight distance
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : u j = 0 <;> simp [h]

lemma minimalForm_iff_dual {n : ℕ} (C : Submodule (ZMod 2) (Word (Fin n))) :
    minimalForm C ↔ ∀ u ∈ dualCode C, u ≠ 0 → 3 ≤ weight u := by
  constructor
  · intro hmin u hu hune
    rw [weight_eq_card_filter]
    set S := Finset.univ.filter (fun j => u j ≠ 0)
    have hSpos : 0 < S.card := by
      rcases exists_eq_one_of_ne_zero hune with ⟨i, hi⟩
      refine Finset.card_pos.mpr ⟨i, ?_⟩
      simp [S, hi]
    by_contra hlt
    have hle : S.card ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hcases : S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨i, hSi⟩
      have hui : u i = 1 := by
        have : i ∈ S := by rw [hSi]; simp
        exact (zmod2_ne_zero_iff (u i)).mp (Finset.mem_filter.mp this).2
      have huz : ∀ j ≠ i, u j = 0 := by
        intro j hji
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hSi, Finset.mem_singleton] at this
        exact hji this
      rcases ((recoverable_single_iff C i).mp (hmin i)).1 with ⟨c, hcC, hci⟩
      have hsum : (∑ j, u j * c j) = 0 := hu c hcC
      rw [Finset.sum_eq_single i] at hsum
      · rw [hui, hci, one_mul] at hsum
        exact one_ne_zero hsum
      · intro j _ hji
        rw [huz j hji, zero_mul]
      · intro h
        exact False.elim (h (Finset.mem_univ i))
    · rcases Finset.card_eq_two.mp h2 with ⟨i, j, hij, hSij⟩
      have hui : u i = 1 := by
        have : i ∈ S := by rw [hSij]; simp
        exact (zmod2_ne_zero_iff (u i)).mp (Finset.mem_filter.mp this).2
      have huj : u j = 1 := by
        have : j ∈ S := by rw [hSij]; simp
        exact (zmod2_ne_zero_iff (u j)).mp (Finset.mem_filter.mp this).2
      have huz : ∀ k, k ≠ i → k ≠ j → u k = 0 := by
        intro k hki hkj
        by_contra hne
        have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
        rw [hSij, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hki rfl
        · exact hkj rfl
      rcases ((recoverable_single_iff C i).mp (hmin i)).2 j (Ne.symm hij) with ⟨c, hcC, hcij⟩
      have hsum : (∑ k, u k * c k) = 0 := hu c hcC
      have hsum2 : (∑ k, u k * c k) = u i * c i + u j * c j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
        · rw [Finset.sum_pair hij]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [huz k hk.1 hk.2, zero_mul]
      rw [hsum2, hui, huj, one_mul, one_mul] at hsum
      exact hcij (zmod2_eq_of_add_eq_zero hsum)
  · intro hdual i
    rw [recoverable_single_iff]
    constructor
    · by_contra hno
      push Not at hno
      let u : Word (Fin n) := Pi.single i 1
      have huC : u ∈ dualCode C := by
        intro c hcC
        rw [Finset.sum_eq_single i]
        · have hci : c i = 0 := zmod2_eq_zero_of_ne_one (hno c hcC)
          simp [u, hci]
        · intro j _ hji
          simp [u, Pi.single_eq_of_ne hji]
        · intro h
          exact False.elim (h (Finset.mem_univ i))
      have hune : u ≠ 0 := by
        intro h0
        have : u i = 0 := congrFun h0 i
        simp [u] at this
      have hwt : weight u = 1 := by
        unfold weight distance
        rw [Finset.sum_eq_single i]
        · simp [u]
        · intro j _ hji
          simp [u, Pi.single_eq_of_ne hji]
        · intro h
          exact False.elim (h (Finset.mem_univ i))
      have h3 := hdual u huC hune
      omega
    · intro j hji
      by_contra hall
      push Not at hall
      let u : Word (Fin n) := Pi.single i 1 + Pi.single j 1
      have huC : u ∈ dualCode C := by
        intro c hcC
        have hsum : (∑ k, u k * c k) = u i * c i + u j * c j := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
          · rw [Finset.sum_pair (Ne.symm hji)]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have huk : u k = 0 := by
              change (Pi.single i (1 : ZMod 2) : Word (Fin n)) k +
                (Pi.single j (1 : ZMod 2) : Word (Fin n)) k = 0
              simp [Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
            rw [huk, zero_mul]
        rw [hsum]
        have hui : u i = 1 := by
          change (Pi.single i (1 : ZMod 2) : Word (Fin n)) i +
            (Pi.single j (1 : ZMod 2) : Word (Fin n)) i = 1
          simp [Pi.single_eq_of_ne (Ne.symm hji)]
        have huj : u j = 1 := by
          change (Pi.single i (1 : ZMod 2) : Word (Fin n)) j +
            (Pi.single j (1 : ZMod 2) : Word (Fin n)) j = 1
          simp [Pi.single_eq_of_ne hji]
        rw [hui, huj, one_mul, one_mul, hall c hcC]
        rcases zmod2_eq_zero_or_one (c j) with hcj | hcj <;> rw [hcj] <;> decide
      have hune : u ≠ 0 := by
        intro h0
        have : u i = 0 := congrFun h0 i
        have hui : u i = 1 := by
          change (Pi.single i (1 : ZMod 2) : Word (Fin n)) i +
            (Pi.single j (1 : ZMod 2) : Word (Fin n)) i = 1
          simp [Pi.single_eq_of_ne (Ne.symm hji)]
        rw [hui] at this
        exact one_ne_zero this
      have hwt : weight u = 2 := by
        rw [weight_eq_card_filter]
        have hfilt : Finset.univ.filter (fun k => u k ≠ 0) = {i, j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          by_cases hki : k = i
          · subst hki
            have hui : u k = 1 := by
              change (Pi.single k (1 : ZMod 2) : Word (Fin n)) k +
                (Pi.single j (1 : ZMod 2) : Word (Fin n)) k = 1
              simp [Pi.single_eq_of_ne (Ne.symm hji)]
            simp [hui]
          · by_cases hkj : k = j
            · subst hkj
              have huj : u k = 1 := by
                change (Pi.single i (1 : ZMod 2) : Word (Fin n)) k +
                  (Pi.single k (1 : ZMod 2) : Word (Fin n)) k = 1
                simp [Pi.single_eq_of_ne hji]
              simp [huj]
            · have huk : u k = 0 := by
                change (Pi.single i (1 : ZMod 2) : Word (Fin n)) k +
                  (Pi.single j (1 : ZMod 2) : Word (Fin n)) k = 0
                simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
              simp [huk, hki, hkj]
        rw [hfilt, Finset.card_pair (Ne.symm hji)]
      have h3 := hdual u huC hune
      omega

lemma distance_repeatWord {r n : ℕ} (x y : Word (Fin n)) :
    distance (repeatWord r x) (repeatWord r y) = r * distance x y := by
  unfold distance repeatWord
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin r, ∑ j : Fin n, if x j = y j then 0 else 1) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma part2 {k n r : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : 0 < r) (hG : Function.Injective (encode G)) :
    let C := LinearMap.range (encode G)
    let D := LinearMap.range (encode (juxtapose r G))
    Function.Injective (encode (juxtapose r G)) ∧
    (∃ e : C ≃ₗ[ZMod 2] D, (∀ x : C, (e x).val = repeatWord r x.val) ∧
      ∀ x y : C, distance (e x).val (e y).val = r * distance x.val y.val) ∧
    (∀ z : Word (Fin r × Fin n),
      recoverable D z ↔ ∃ x : Word (Fin n), recoverable C x ∧ z = repeatWord r x) ∧
    (∀ i : Fin n, recoverable C (Pi.single i 1) →
      minimalRecoverable D (repeatWord r (Pi.single i 1)) ∧
      weight (repeatWord r (Pi.single i 1)) = r) := by
  intro C D
  let i0 : Fin r := ⟨0, hr⟩
  have diag : ∀ (y : D) (p : Fin r × Fin n), y.val (i0, p.2) = y.val p := by
    intro y p
    obtain ⟨a, ha⟩ := y.property
    rw [← ha]
    rfl
  let e : C ≃ₗ[ZMod 2] D :=
    { toFun := fun x => ⟨repeatWord r x.val, by
        obtain ⟨a, ha⟩ := x.property
        exact ⟨a, by rw [← ha]; rfl⟩⟩
      invFun := fun y => ⟨fun j => y.val (i0, j), by
        obtain ⟨a, ha⟩ := y.property
        exact ⟨a, by rw [← ha]; rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (funext (diag y))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hprod : ∀ z : Word (Fin r × Fin n),
      recoverable D z ↔ ∃ x : Word (Fin n), recoverable C x ∧ z = repeatWord r x := by
    intro z
    constructor
    · rintro ⟨m, hm, w, hw⟩
      refine ⟨fun j => z (i0, j), ⟨m, hm, fun t => e.symm (w t),
        fun j => hw (i0, j)⟩, ?_⟩
      funext p
      change z p = z (i0, p.2)
      rw [← hw, ← hw]
      exact Finset.prod_congr rfl fun t _ => (diag (w t) p).symm
    · rintro ⟨x, ⟨m, hm, w, hw⟩, rfl⟩
      exact ⟨m, hm, fun t => e (w t), fun p => hw p.2⟩
  refine ⟨?_, ⟨e, fun _ => rfl, fun x y => distance_repeatWord x.val y.val⟩, hprod, ?_⟩
  · intro a b hab
    exact hG (funext fun j => congrFun hab (i0, j))
  · intro i hi
    refine ⟨⟨(hprod _).mpr ⟨Pi.single i 1, hi, rfl⟩, ?_, ?_⟩, ?_⟩
    · intro h0
      have : repeatWord r (Pi.single i (1 : ZMod 2)) (i0, i) = 0 := congrFun h0 (i0, i)
      simp [repeatWord] at this
    · intro y hyrec hyne hsub
      rcases (hprod y).mp hyrec with ⟨x, _, rfl⟩
      rcases exists_eq_one_of_ne_zero hyne with ⟨p, hp⟩
      have hp1 : repeatWord r (Pi.single i (1 : ZMod 2)) p = 1 := hsub p hp
      have hpi : p.2 = i := by
        by_contra hne
        simp [repeatWord, Pi.single_eq_of_ne hne] at hp1
      have hxi : x i = 1 := by
        change x p.2 = 1 at hp
        rwa [hpi] at hp
      have hx : x = Pi.single i 1 := by
        apply word_ext_eq_one
        intro j
        constructor
        · intro hxj
          have h1 : repeatWord r (Pi.single i (1 : ZMod 2)) (i0, j) = 1 := hsub (i0, j) hxj
          exact h1
        · intro h1
          by_cases hji : j = i
          · subst hji; exact hxi
          · simp [Pi.single_eq_of_ne hji] at h1
      rw [hx]
    · unfold weight
      change distance (repeatWord r (Pi.single i 1)) (repeatWord r (0 : Word (Fin n))) = r
      rw [distance_repeatWord]
      have h1 : distance (Pi.single i 1) (0 : Word (Fin n)) = 1 := by
        unfold distance
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · simp
      rw [h1, mul_one]

lemma part3 {k N r : ℕ} (H : Matrix (Fin k) (Fin N) (ZMod 2))
    (_hr : 0 < r) (hH : Function.Injective (encode H)) :
    let D := LinearMap.range (encode H)
    ((∀ j : Fin N, ∃ c ∈ D, c j = 1) ∧
      ∀ x : Word (Fin N), minimalRecoverable D x → weight x = r) ↔
    ∃ (n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)) (σ : Fin r × Fin n ≃ Fin N),
      Function.Injective (encode G) ∧
      minimalForm (LinearMap.range (encode G)) ∧
      ∀ row p, H row (σ p) = juxtapose r G row p := by
  classical
  intro D
  constructor
  · rintro ⟨hnozero, hwt⟩
    let col : Fin N → Word (Fin k) := fun j row => H row j
    let S : Finset (Word (Fin k)) := Finset.univ.image col
    let n : ℕ := S.card
    have hcardS : Fintype.card (Fin n) = Fintype.card {v // v ∈ S} := by
      simp [n]
    let eS : Fin n ≃ {v // v ∈ S} := Fintype.equivOfCardEq hcardS
    let G : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun row b => (eS b).val row
    have hmemS : ∀ j : Fin N, col j ∈ S := fun j =>
      Finset.mem_image_of_mem col (Finset.mem_univ j)
    have hGinj : Function.Injective (encode G) := by
      intro a1 a2 hab
      apply hH
      funext j
      let b : Fin n := eS.symm ⟨col j, hmemS j⟩
      have hGb : ∀ row, G row b = H row j := fun row => by
        change (eS (eS.symm ⟨col j, hmemS j⟩)).val row = H row j
        simp [col]
      have h1 : encode H a1 j = encode G a1 b := by
        change (∑ row, a1 row * H row j) = ∑ row, a1 row * G row b
        exact Finset.sum_congr rfl fun row _ => by rw [hGb row]
      have h2 : encode H a2 j = encode G a2 b := by
        change (∑ row, a2 row * H row j) = ∑ row, a2 row * G row b
        exact Finset.sum_congr rfl fun row _ => by rw [hGb row]
      rw [h1, h2, hab]
    have hGmin : minimalForm (LinearMap.range (encode G)) := by
      rw [minimalForm_iff_cols]
      constructor
      · intro b
        have hmem : (eS b).val ∈ S := (eS b).property
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have hnz : col j ≠ 0 := (exists_mem_range_eq_one_iff H j).mp (hnozero j)
        change (fun row => (eS b).val row) ≠ 0
        rw [← hj]
        exact hnz
      · intro b1 b2 hb
        apply eS.injective
        apply Subtype.ext
        exact hb
    let fiber : Fin n → Finset (Fin N) := fun b =>
      Finset.univ.filter (fun j => col j = (eS b).val)
    have hfiber_card : ∀ b : Fin n, (fiber b).card = r := by
      intro b
      rcases Finset.mem_image.mp (eS b).property with ⟨j0, _, hj0⟩
      let x : Word (Fin N) := fun j => if col j = col j0 then 1 else 0
      have hx_min : minimalRecoverable D x := by
        rw [minimalRecoverable_iff]
        refine ⟨j0, hnozero j0, ?_⟩
        intro j
        rw [colEq_range_iff H j0 j]
        by_cases h : col j = col j0
        · simp [x, col, h]
        · simp [x, col, h]
      have hx_wt : weight x = r := hwt x hx_min
      rw [weight_eq_card_filter] at hx_wt
      have hfilt : Finset.univ.filter (fun j => x j ≠ 0) = fiber b := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber]
        rw [← hj0]
        by_cases h : col j = col j0 <;> simp [x, h]
      rw [← hfilt]
      exact hx_wt
    have hphi_ex : ∀ b : Fin n, Nonempty (Fin r ≃ {j : Fin N // j ∈ fiber b}) := by
      intro b
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simp [hfiber_card b]
    let φ : ∀ b : Fin n, Fin r ≃ {j : Fin N // j ∈ fiber b} :=
      fun b => Classical.choice (hphi_ex b)
    let σ : Fin r × Fin n ≃ Fin N :=
      { toFun := fun p => (φ p.2 p.1).val
        invFun := fun j =>
          let b : Fin n := eS.symm ⟨col j, hmemS j⟩
          have hj : j ∈ fiber b := by
            simp [fiber, b]
          ((φ b).symm ⟨j, hj⟩, b)
        left_inv := fun ⟨a, b⟩ => by
          let j := (φ b a).val
          have hjmem : j ∈ fiber b := (φ b a).property
          have hcolj : col j = (eS b).val := (Finset.mem_filter.mp hjmem).2
          have hb : eS.symm ⟨col j, hmemS j⟩ = b := by
            apply eS.injective
            apply Subtype.ext
            simp [hcolj]
          change ((φ (eS.symm ⟨col j, hmemS j⟩)).symm ⟨j, _⟩, eS.symm ⟨col j, hmemS j⟩) = (a, b)
          apply Prod.ext
          · have hstep : ∀ (b' : Fin n) (hb' : b' = b) (pf' : j ∈ fiber b'),
                (φ b').symm ⟨j, pf'⟩ = a := by
              intro b' hb' pf'
              subst hb'
              exact (φ b').symm_apply_apply a
            exact hstep _ hb _
          · exact hb
        right_inv := fun j => by
          dsimp
          set b : Fin n := eS.symm ⟨col j, hmemS j⟩
          have hj : j ∈ fiber b := by simp [fiber, b]
          exact congrArg Subtype.val ((φ b).apply_symm_apply ⟨j, hj⟩) }
    refine ⟨n, G, σ, hGinj, hGmin, ?_⟩
    intro row ⟨a, b⟩
    have hmem : σ (a, b) ∈ fiber b := (φ b a).property
    have hcol : col (σ (a, b)) = (eS b).val := (Finset.mem_filter.mp hmem).2
    exact congrFun hcol row
  · rintro ⟨n, G, σ, _, hGmin, hHσ⟩
    have hGcols := (minimalForm_iff_cols G).mp hGmin
    constructor
    · intro j
      rw [exists_mem_range_eq_one_iff]
      have hnz : (fun row => G row (σ.symm j).2) ≠ 0 := hGcols.1 (σ.symm j).2
      have hcol : (fun row => H row j) = fun row => G row (σ.symm j).2 := by
        funext row
        have h := hHσ row (σ.symm j)
        simpa [juxtapose] using h
      rw [hcol]
      exact hnz
    · intro x hxmin
      rcases (minimalRecoverable_iff D x).mp hxmin with ⟨j0, _, hx⟩
      let p0 := σ.symm j0
      have hx_iff : ∀ p : Fin r × Fin n, x (σ p) = 1 ↔ p.2 = p0.2 := by
        intro p
        rw [hx (σ p), colEq_range_iff H j0 (σ p)]
        have h1 : (fun row => H row (σ p)) = fun row => G row p.2 :=
          funext fun row => hHσ row p
        have h2 : (fun row => H row j0) = fun row => G row p0.2 :=
          funext fun row => by
            have h := hHσ row p0
            simpa [p0, juxtapose] using h
        rw [h1, h2]
        constructor
        · exact fun h => hGcols.2 h
        · intro h; rw [h]
      unfold weight distance
      rw [← Equiv.sum_comp σ]
      have hsum : (∑ p : Fin r × Fin n, if x (σ p) = (0 : Word (Fin N)) (σ p) then 0 else 1) =
          ∑ p : Fin r × Fin n, if p.2 = p0.2 then 1 else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : p.2 = p0.2
        · have h1 : x (σ p) = 1 := (hx_iff p).mpr h
          simp [h, h1]
        · have h0 : x (σ p) = 0 := zmod2_eq_zero_of_ne_one (fun h1 => h ((hx_iff p).mp h1))
          simp [h, h0]
      rw [hsum, Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq']

end OMA.P_mo_265118_c3

theorem OMA.solution : type_of% @OMA.S_mo_265118_c3.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n G C
    refine ⟨OMA.P_mo_265118_c3.recoverable_single_iff C,
      OMA.P_mo_265118_c3.minimalForm_iff_cols G,
      OMA.P_mo_265118_c3.minimalForm_iff_dual C,
      OMA.P_mo_265118_c3.minimalRecoverable_iff C⟩
  · intro k n r G hr hG
    exact OMA.P_mo_265118_c3.part2 G hr hG
  · intro k N r H hr hH
    exact OMA.P_mo_265118_c3.part3 H hr hH
