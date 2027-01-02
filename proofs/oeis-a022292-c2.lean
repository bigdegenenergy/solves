import OMAStatements.S_oeis_a022292_c2

open OMA.S_oeis_a022292_c2

private def color (i : ℕ) : ℕ := if i % 2 = 0 then 1 else 2

private theorem color_ne (i : ℕ) : color i ≠ color (i+1) := by
  unfold color
  split <;> split <;> omega

private theorem start_succ (K : ℕ → ℕ) (i : ℕ) :
    runStart K (i+1) = runStart K i + K i := Finset.sum_range_succ _ _

private theorem start_mono (K : ℕ → ℕ) : Monotone (runStart K) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; omega

private theorem start_lo {K : ℕ → ℕ} (h : ∀ i, 1 ≤ K i) (i : ℕ) : i ≤ runStart K i := by
  induction i with
  | zero => omega
  | succ i ih => rw [start_succ]; have := h i; omega

private theorem start_hi {K : ℕ → ℕ} (h : ∀ i, K i ≤ 2) (i : ℕ) :
    runStart K i ≤ 2*i := by
  induction i with
  | zero => simp [runStart]
  | succ i ih => rw [start_succ]; have := h i; omega

private theorem start_congr {K J : ℕ → ℕ} {i : ℕ}
    (h : ∀ t < i, K t = J t) : runStart K i = runStart J i :=
  Finset.sum_congr rfl fun t ht => h t (Finset.mem_range.mp ht)

private noncomputable def slot (K : ℕ → ℕ) (j : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, j < runStart K (i+1) then Nat.find h else 0

private theorem slot_spec {K : ℕ → ℕ} (h : ∀ i, 1 ≤ K i) (j : ℕ) :
    runStart K (slot K j) ≤ j ∧ j < runStart K (slot K j+1) := by
  classical
  have ex : ∃ i, j < runStart K (i+1) := ⟨j, by have := start_lo h (j+1); omega⟩
  unfold slot
  rw [dif_pos ex]
  refine ⟨?_, Nat.find_spec ex⟩
  cases e : Nat.find ex with
  | zero => simp [runStart]
  | succ i =>
    have hn := Nat.find_min ex (show i < Nat.find ex by omega)
    exact Nat.le_of_not_gt hn

private theorem slot_eq {K : ℕ → ℕ} (h : ∀ i, 1 ≤ K i) {i j : ℕ}
    (hl : runStart K i ≤ j) (hr : j < runStart K (i+1)) : slot K j = i := by
  obtain ⟨a,b⟩ := slot_spec h j
  rcases lt_trichotomy (slot K j) i with lt | eq | gt
  · have := start_mono K (show slot K j+1 ≤ i by omega)
    omega
  · exact eq
  · have := start_mono K (show i+1 ≤ slot K j by omega)
    omega

private theorem first_two {K : ℕ → ℕ} (h : IsKolakoski K) : K 0 = 1 ∧ K 1 = 2 := by
  have p : ∀ i, 1 ≤ K i := fun i => by rcases h.1 i with a|a <;> omega
  have a := h.2 0 0 (by simp [runStart]) (by change 0 < runStart K 1; have := start_lo p 1; omega)
  change K 0 = 1 at a
  have b : runStart K 1 = 1 := by rw [start_succ]; simpa [runStart] using a
  exact ⟨a, h.2 1 1 (by omega) (by change 1 < runStart K 2; have := start_lo p 2; omega)⟩

private theorem start_extra {K : ℕ → ℕ} (p : ∀ i, 1 ≤ K i) (b : K 1 = 2)
    {n : ℕ} (hn : 2 ≤ n) : n+1 ≤ runStart K n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [start_succ]
    by_cases e : n = 1
    · subst n
      have := start_lo p 1
      omega
    · have := ih (by omega)
      have := p n
      omega

private noncomputable def gen (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else
    color (slot (fun t => if h : t < n then gen t else 1) n)
termination_by n

private theorem gen_vals (n : ℕ) : gen n = 1 ∨ gen n = 2 := by
  rw [gen]
  unfold color
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split <;> decide

private theorem gen_lo (n : ℕ) : 1 ≤ gen n := by rcases gen_vals n with a|a <;> omega

private theorem gen_one : gen 1 = 2 := by rw [gen]; simp

private theorem gen_zero : gen 0 = 1 := by rw [gen]; simp

private theorem gen_ok : IsKolakoski gen := by
  refine ⟨gen_vals, fun i j hl hr => ?_⟩
  change gen j = color i
  by_cases hj : j < 2
  · have s : runStart gen 1 = 1 := by rw [start_succ, gen_zero]; simp [runStart]
    have t : runStart gen 2 = 3 := by rw [start_succ, s, gen_one]
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · have : i = 0 := by have := start_lo gen_lo i; omega
      simp [this, color, gen_zero]
    · have : i = 1 := by
        have := start_lo gen_lo i
        by_contra he
        have : i = 0 := by omega
        subst i
        change 1 < runStart gen 1 at hr
        omega
      simp [this, color, gen_one]
  · have hi : i < j := by
      by_contra hn
      have := start_mono gen (show j ≤ i by omega)
      have := start_extra gen_lo gen_one (show 2 ≤ j by omega)
      omega
    let J := fun t => if t < j then gen t else 1
    have eqs (n : ℕ) (hn : n ≤ j) : runStart J n = runStart gen n :=
      start_congr fun t ht => if_pos (by omega)
    have hslot : slot J j = i := by
      apply slot_eq (fun t => by dsimp [J]; split; exact gen_lo t; omega)
      · rwa [eqs i (by omega)]
      · rwa [eqs (i+1) (by omega)]
    rw [gen, if_neg (by omega), if_neg (by omega)]
    change color (slot J j) = color i
    rw [hslot]

private theorem gen_unique (K : ℕ → ℕ) (h : IsKolakoski K) : K = gen := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨a,b⟩ := first_two h
    by_cases hj : j < 2
    · rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
      · exact a.trans gen_zero.symm
      · exact b.trans gen_one.symm
    · have p : ∀ i, 1 ≤ K i := fun i => by rcases h.1 i with e|e <;> omega
      let i := slot K j
      obtain ⟨hl,hr⟩ := slot_spec p j
      change runStart K i ≤ j at hl
      change j < runStart K (i+1) at hr
      have hi : i < j := by
        by_contra hn
        have := start_mono K (show j ≤ i by omega)
        have := start_extra p b (show 2 ≤ j by omega)
        omega
      have eqs (n : ℕ) (hn : n ≤ j) : runStart K n = runStart gen n :=
        start_congr fun t ht => ih t (by omega)
      exact (h.2 i j hl hr).trans
        (gen_ok.2 i j (by rwa [← eqs i (by omega)])
          (by rwa [← eqs (i+1) (by omega)])).symm

private def ones (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun j => K j = 1).card

private theorem ones_succ (K : ℕ → ℕ) (m : ℕ) :
    ones K (m+1) = ones K m + if K m = 1 then 1 else 0 := by
  unfold ones
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem start_ones {K : ℕ → ℕ} (h : IsKolakoski K) (m : ℕ) :
    runStart K m + ones K m = 2*m := by
  induction m with
  | zero => simp [runStart, ones]
  | succ m ih =>
    rw [start_succ, ones_succ]
    rcases h.1 m with a|a <;> simp [a] <;> omega

private theorem gap {K : ℕ → ℕ} (h : IsKolakoski K) (N : ℕ) :
    ∃ m, N ≤ m ∧ m ≤ 4*N+20 ∧ Even m ∧ ¬ Balanced K m := by
  by_contra! bad
  let L := 2*((N+1)/2)
  let R := 4*N+20
  have lN : N ≤ L := by dsimp [L]; omega
  have lR : L ≤ R := by dsimp [L,R]; omega
  have lpar : L % 2 = 0 := by dsimp [L]; omega
  have rpar : R % 2 = 0 := by dsimp [R]; omega
  have p (i : ℕ) : 1 ≤ K i := by rcases h.1 i with a|a <;> omega
  have q (i : ℕ) : K i ≤ 2 := by rcases h.1 i with a|a <;> omega
  have bal (x : ℕ) (a : L ≤ x) (b : x ≤ R) (c : x % 2 = 0) : 2*ones K x = x :=
    bad x (by omega) b ⟨x/2, by omega⟩
  have pair (x : ℕ) (a : L ≤ x) (b : x+2 ≤ R) (c : x % 2 = 0) : K x ≠ K (x+1) := by
    have b₁ := bal x a (by omega) c
    have b₂ := bal (x+2) (by omega) b (by omega)
    rw [show x+2 = (x+1)+1 by omega, ones_succ, ones_succ] at b₂
    intro e
    rw [← e] at b₂
    split at b₂ <;> omega
  have double (i : ℕ) (a : L ≤ runStart K i) (b : runStart K i+2 ≤ R)
      (c : K i = 2) : runStart K i % 2 = 1 := by
    have e := start_succ K i
    have h₁ := h.2 i (runStart K i) (by omega) (by omega)
    have h₂ := h.2 i (runStart K i+1) (by omega) (by omega)
    by_contra hn
    exact pair _ a b (by omega) (h₁.trans h₂.symm)
  have no212 (i : ℕ) (a : L ≤ i) (b : i+3 ≤ 2*N+10)
      (u : K i = 2) (v : K (i+1) = 1) (w : K (i+2) = 2) : False := by
    have z := start_hi q (i+3)
    have e₀ := start_succ K i
    have e₁ := start_succ K (i+1)
    have e₂ := start_succ K (i+2)
    change runStart K (i+2) = runStart K (i+1) + K (i+1) at e₁
    change runStart K (i+3) = runStart K (i+2) + K (i+2) at e₂
    have f₀ := double i (by have := start_lo p i; omega) (by dsimp [R]; omega) u
    have f₂ := double (i+2) (by have := start_lo p (i+2); omega) (by dsimp [R]; omega) w
    omega
  have monoRun (i : ℕ) (a : i % 2 = 0) (b : L+1 ≤ runStart K i)
      (c : runStart K i ≤ 2*N+8) : K i = 2 := by
    rcases h.1 i with e|e
    · have ip : 0 < i := by
        by_contra hn
        have : i = 0 := by omega
        subst i
        simp [runStart] at b
      let j := runStart K i
      have iprev : i-1+1 = i := by omega
      have ep := start_succ K (i-1)
      rw [iprev] at ep
      have en := start_succ K i
      have enn := start_succ K (i+1)
      have v₁ := h.2 (i-1) (j-1) (by dsimp [j]; have := p (i-1); omega)
        (by rw [iprev]; dsimp [j]; omega)
      have v₂ := h.2 i j (by rfl) (by dsimp [j]; omega)
      have v₃ := h.2 (i+1) (j+1) (by dsimp [j]; omega)
        (by dsimp [j]; have := p (i+1); omega)
      simp [a, show (i-1)%2 ≠ 0 by omega, show (i+1)%2 ≠ 0 by omega] at v₁ v₂ v₃
      exact (no212 (j-1) (by dsimp [j]; omega) (by dsimp [j]; omega) v₁
        (by rwa [show j-1+1 = j by dsimp [j]; omega])
        (by rwa [show j-1+2 = j+1 by dsimp [j]; omega])).elim
    · exact e
  let s := slot K L
  let i := 2*((s+2)/2)
  obtain ⟨sl,sr⟩ := slot_spec p L
  change runStart K s ≤ L at sl
  change L < runStart K (s+1) at sr
  have il : s+1 ≤ i := by dsimp [i]; omega
  have iu : i ≤ s+2 := by dsimp [i]; omega
  have ie : i % 2 = 0 := by dsimp [i]; omega
  have bl : L+1 ≤ runStart K i := by have := start_mono K il; omega
  have bu : runStart K (i+2) ≤ 2*N+8 := by
    have hm := start_mono K iu
    have e₁ := start_succ K s
    have e₂ := start_succ K (s+1)
    have e₃ := start_succ K i
    have e₄ := start_succ K (i+1)
    change runStart K (s+2) = runStart K (s+1) + K (s+1) at e₂
    change runStart K (i+2) = runStart K (i+1) + K (i+1) at e₄
    have := q s
    have := q (s+1)
    have := q i
    have := q (i+1)
    dsimp [L] at *
    omega
  have u := monoRun i ie bl (by have := start_mono K (show i ≤ i+2 by omega); omega)
  have w := monoRun (i+2) (by omega) (by have := start_mono K (show i ≤ i+2 by omega); omega) bu
  have dl := double i (by omega)
    (by have := start_mono K (show i ≤ i+2 by omega); dsimp [R]; omega) u
  have dr := double (i+2) (by have := start_mono K (show i ≤ i+2 by omega); omega)
    (by dsimp [R]; omega) w
  have e₁ := start_succ K i
  have e₂ := start_succ K (i+1)
  change runStart K (i+2) = runStart K (i+1) + K (i+1) at e₂
  have v : K (i+1) = 2 := by have := p (i+1); have := q (i+1); omega
  let k := slot K i
  obtain ⟨kl,kr⟩ := slot_spec p i
  change runStart K k ≤ i at kl
  change i < runStart K (k+1) at kr
  have ek := start_succ K k
  have ek' := start_succ K (k+1)
  have hk := h.2 k i kl kr
  change K i = color k at hk
  have hb := h.2 (k+1) (runStart K (k+1)) (by omega) (by have := p (k+1); omega)
  change K (runStart K (k+1)) = color (k+1) at hb
  have z : runStart K (k+1) = i+1 ∨ runStart K (k+1) = i+2 := by have := q k; omega
  rcases z with z|z <;> rw [z] at hb
  · exact color_ne k (hk.symm.trans (u.trans (v.symm.trans hb)))
  · exact color_ne k (hk.symm.trans (u.trans (w.symm.trans hb)))

private theorem small {K : ℕ → ℕ} (h : IsKolakoski K) (m : ℕ) (hm : m < 15) :
    Balanced K m ↔ m ∈ ({0,2,4,6,8,10,14} : Finset ℕ) := by
  obtain ⟨h₀,h₁⟩ := first_two h
  have s₀ : runStart K 0 = 0 := by simp [runStart]
  have s₁ : runStart K 1 = 1 := by rw [start_succ, s₀, h₀]
  have step (i j a b v : ℕ) (sa : runStart K i = a)
      (sb : runStart K (i+1) = b) (hl : a ≤ j) (hr : j < b)
      (hv : color i = v) : K j = v := (h.2 i j (by omega) (by omega)).trans hv
  have s₂ : runStart K 2 = 3 := by rw [start_succ, s₁, h₁]
  have h₂ := step 1 2 1 3 2 s₁ s₂ (by decide) (by decide) rfl
  have s₃ : runStart K 3 = 5 := by rw [start_succ, s₂, h₂]
  have h₃ := step 2 3 3 5 1 s₂ s₃ (by decide) (by decide) rfl
  have h₄ := step 2 4 3 5 1 s₂ s₃ (by decide) (by decide) rfl
  have s₄ : runStart K 4 = 6 := by rw [start_succ, s₃, h₃]
  have h₅ := step 3 5 5 6 2 s₃ s₄ (by decide) (by decide) rfl
  have s₅ : runStart K 5 = 7 := by rw [start_succ, s₄, h₄]
  have h₆ := step 4 6 6 7 1 s₄ s₅ (by decide) (by decide) rfl
  have s₆ : runStart K 6 = 9 := by rw [start_succ, s₅, h₅]
  have h₇ := step 5 7 7 9 2 s₅ s₆ (by decide) (by decide) rfl
  have h₈ := step 5 8 7 9 2 s₅ s₆ (by decide) (by decide) rfl
  have s₇ : runStart K 7 = 10 := by rw [start_succ, s₆, h₆]
  have h₉ := step 6 9 9 10 1 s₆ s₇ (by decide) (by decide) rfl
  have s₈ : runStart K 8 = 12 := by rw [start_succ, s₇, h₇]
  have h₁₀ := step 7 10 10 12 2 s₇ s₈ (by decide) (by decide) rfl
  have h₁₁ := step 7 11 10 12 2 s₇ s₈ (by decide) (by decide) rfl
  have s₉ : runStart K 9 = 14 := by rw [start_succ, s₈, h₈]
  have h₁₂ := step 8 12 12 14 1 s₈ s₉ (by decide) (by decide) rfl
  have h₁₃ := step 8 13 12 14 1 s₈ s₉ (by decide) (by decide) rfl
  change 2 * ones K m = m ↔ _
  have z : ones K 0 = 0 := by simp [ones]
  interval_cases m <;> norm_num [show ∀ n, ones K (n+1) =
    ones K n + if K n = 1 then 1 else 0 from ones_succ K, z,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃]

theorem OMA.solution : type_of% @OMA.S_oeis_a022292_c2.main := by
  refine ⟨⟨gen, gen_ok, gen_unique⟩, fun K h => ⟨fun m => ?_, gap h, small h⟩⟩
  change 2 * ones K m = m ↔ _
  have := start_ones h m
  omega
