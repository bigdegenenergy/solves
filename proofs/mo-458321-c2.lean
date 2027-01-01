import OMAStatements.S_mo_458321_c2

open OMA.S_mo_458321_c2

namespace Sweep458321

variable {n : ℕ} [NeZero n]

private theorem wins (x v : Fin n → ℝ) (j : Fin n) :
    x j + v j ≤ x (argmaxQuery x v) + v (argmaxQuery x v) := by
  have hm := Finset.min'_mem (Finset.univ.filter fun i => ∀ j, x j + v j ≤ x i + v i) (by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => x i + v i) Finset.univ_nonempty
    exact ⟨i, by simpa using hi⟩)
  exact (Finset.mem_filter.mp hm).2 j

private theorem stable (x y v : Fin n → ℝ) (hle : ∀ i, y i ≤ x i)
    (he : y (argmaxQuery x v) = x (argmaxQuery x v)) :
    argmaxQuery y v = argmaxQuery x v := by
  apply le_antisymm
  · unfold argmaxQuery at *
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rw [he]
    exact (add_le_add_left (hle j) _).trans (wins x v j)
  · have h₁ := wins x v (argmaxQuery y v)
    have h₂ := wins y v (argmaxQuery x v)
    rw [he] at h₂
    have h₃ := add_le_add_left (hle (argmaxQuery y v)) (v (argmaxQuery y v))
    have hh := le_antisymm h₁ (h₂.trans h₃)
    unfold argmaxQuery
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    exact (wins x v j).trans_eq hh.symm

private def box (a : Fin n → ℝ) (h : ℝ) (x : Fin n → ℝ) :=
  ∀ i, a i ≤ x i ∧ x i ≤ a i + h

private theorem sweep (p : Fin n) (a : Fin n → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (b : ℕ) (P : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (step : ∀ y, ∃ T : QueryTree n, ∀ x, Admissible x → box y h x →
      P (T.result x) x ∧ T.numQueries x ≤ b)
    (f : ℕ) :
    ∀ (k : ℕ) (s : Finset (Fin n)) (y : Fin n → ℝ),
      k + s.card ≤ f → p ∉ s →
      ∃ T : QueryTree n, ∀ x, Admissible x → x p = 1 →
        (∀ i ∈ s, a i ≤ x i ∧ x i ≤ a i + (k + 1 : ℕ) * h) →
        (∀ i ∈ s, y i = a i) →
        (∀ i ∉ s, y i ≤ x i ∧ x i ≤ y i + h) →
        P (T.result x) x ∧ T.numQueries x ≤ f + b := by
  classical
  induction f with
  | zero =>
    intro k s y hf hp
    obtain ⟨T, hT⟩ := step y
    refine ⟨T, fun x hx _ hs hy ho => ?_⟩
    have hk : k = 0 := by omega
    simpa using hT x hx (fun i => by
      by_cases hi : i ∈ s
      · simpa [hy i hi, hk] using hs i hi
      · exact ho i hi)
  | succ f ih =>
    intro k s y hf hp
    cases k with
    | zero =>
      obtain ⟨T, hT⟩ := step y
      refine ⟨T, fun x hx _ hs hy ho => ?_⟩
      obtain ⟨hr, hb⟩ := hT x hx (fun i => by
        by_cases hi : i ∈ s
        · simpa [hy i hi] using hs i hi
        · exact ho i hi)
      exact ⟨hr, by omega⟩
    | succ k =>
      let v : Fin n → ℝ := fun i =>
        if i ∈ s then -(a i + (k + 1 : ℕ) * h) else if i = p then -1 else -2
      have children : ∀ i : Fin n, ∃ T : QueryTree n, ∀ x, Admissible x → x p = 1 →
          (∀ j ∈ s, a j ≤ x j ∧ x j ≤ a j + (k + 1 + 1 : ℕ) * h) →
          (∀ j ∈ s, y j = a j) →
          (∀ j ∉ s, y j ≤ x j ∧ x j ≤ y j + h) →
          argmaxQuery x v = i → P (T.result x) x ∧ T.numQueries x ≤ f + b := by
        intro i
        by_cases hi : i ∈ s
        · have hc := Finset.card_erase_of_mem hi
          have hspos := Finset.card_pos.mpr ⟨i, hi⟩
          obtain ⟨T, hT⟩ := ih (k+1) (s.erase i)
            (Function.update y i (a i + (k+1 : ℕ) * h)) (by omega)
            (fun hm => hp (Finset.mem_of_mem_erase hm))
          refine ⟨T, fun x hx hxp hs hy ho hw => hT x hx hxp
            (fun j hj => hs j (Finset.mem_of_mem_erase hj)) ?_ ?_⟩
          · intro j hj
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            exact hy j (Finset.mem_of_mem_erase hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              rw [Function.update_self]
              have hw' := wins x v p
              rw [hw] at hw'
              simp [v, hi, hp, hxp] at hw'
              have hu := (hs i hi).2
              push_cast at hu ⊢
              exact ⟨by linarith, by linarith⟩
            · rw [Function.update_of_ne hji]
              exact ho j (fun hm => hj (Finset.mem_erase.mpr ⟨hji, hm⟩))
        · obtain ⟨T, hT⟩ := ih k s y (by omega) hp
          refine ⟨T, fun x hx hxp hs hy ho hw => hT x hx hxp (fun j hj => ?_) hy ho⟩
          have hip : i = p := by
            by_contra hne
            have hw' := wins x v p
            rw [hw] at hw'
            simp [v, hi, hp, hxp, hne] at hw'
            linarith [(hx.1 i).2]
          have hw' := wins x v j
          rw [hw, hip] at hw'
          simp [v, hj, hp, hxp] at hw'
          exact ⟨(hs j hj).1, by push_cast; linarith⟩
      choose next hnext using children
      refine ⟨.query v next, fun x hx hxp hs hy ho => ?_⟩
      obtain ⟨hr, hb⟩ := hnext (argmaxQuery x v) x hx hxp hs hy ho rfl
      exact ⟨hr, by simp only [QueryTree.numQueries]; omega⟩

private theorem rounds (p : Fin n) (hp : p.val = n - 1) (r : ℕ) :
    ∀ (a : Fin n → ℝ) (h : ℝ), 0 ≤ h → a p = 1 →
      ∃ T : QueryTree n, ∀ x, Admissible x → box a h x →
        (∀ i, |T.result x i - x i| ≤ h / (n : ℝ)^r) ∧
        T.numQueries x ≤ 2 * (n-1) * r := by
  classical
  have hn : 0 < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
  induction r with
  | zero =>
    intro a h hh ha
    refine ⟨.output a, fun x hx hb => ⟨fun i => ?_, by simp [QueryTree.numQueries]⟩⟩
    simpa [QueryTree.result, abs_le] using
      (show -h ≤ a i - x i ∧ a i - x i ≤ h from
        ⟨by linarith [(hb i).2], by linarith [(hb i).1]⟩)
  | succ r ih =>
    intro a h hh ha
    let w := h / (n : ℝ)
    let P := fun (y x : Fin n → ℝ) => ∀ i, |y i - x i| ≤ h / (n : ℝ)^(r+1)
    have hw : 0 ≤ w := div_nonneg hh hn.le
    have step (y : Fin n → ℝ) : ∃ T : QueryTree n, ∀ x, Admissible x → box y w x →
        P (T.result x) x ∧ T.numQueries x ≤ 2*(n-1)*r := by
      choose T hT using fun z hz => ih z w hw hz
      let z := Function.update y p 1
      have hz : z p = 1 := Function.update_self p 1 y
      refine ⟨T z hz, fun x hx hb => ?_⟩
      have hb' : box z w x := by
        intro i
        by_cases hi : i = p
        · subst i
          simp [hz, hx.2 p hp, hw]
        · simpa [z, Function.update_of_ne hi] using hb i
      simpa [P, w, div_div, pow_succ, mul_comm (n : ℝ)] using hT z hz x hx hb'
    let s : Finset (Fin n) := Finset.univ.erase p
    have hs : s.card = n - 1 := by simp [s, Finset.card_erase_of_mem]
    obtain ⟨T, hT⟩ := sweep p a w hw _ P step (2*(n-1)) (n-1) s a
      (by rw [hs, two_mul]) (by simp [s])
    refine ⟨T, fun x hx hb => ?_⟩
    have he : (↑(n-1+1) : ℝ) * w = h := by
      rw [show n-1+1 = n by have := NeZero.pos n; omega]
      simp [w, mul_div_cancel₀, hn.ne']
    simpa [P, Nat.mul_succ, Nat.add_comm] using hT x hx (hx.2 p hp)
      (fun i _ => by rw [he]; exact hb i) (fun _ _ => rfl) (fun i hi => by
        have : i = p := by simpa [s] using hi
        subst i
        simp [ha, hx.2 p hp, hw])

private noncomputable def seen (x : Fin n → ℝ) : QueryTree n → Finset (Fin n)
  | .output _ => ∅
  | .query v next => insert (argmaxQuery x v) (seen x (next (argmaxQuery x v)))

private theorem seen_card (x : Fin n → ℝ) (T : QueryTree n) :
    (seen x T).card ≤ T.numQueries x := by
  induction T with
  | output => simp [seen, QueryTree.numQueries]
  | query v next ih =>
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

private theorem same_result (x y : Fin n → ℝ) (T : QueryTree n)
    (hle : ∀ i, y i ≤ x i) (he : ∀ i ∈ seen x T, y i = x i) :
    T.result y = T.result x := by
  induction T with
  | output => rfl
  | query v next ih =>
    simp only [QueryTree.result]
    rw [stable x y v hle (he _ (Finset.mem_insert_self _ _))]
    exact ih _ (fun j hj => he j (Finset.mem_insert_of_mem hj))

private noncomputable def path (x : Fin n → ℝ) : (d : ℕ) → QueryTree n → Fin d → Fin n
  | 0, _ => Fin.elim0
  | _+1, .output _ => fun _ => ⟨0, NeZero.pos n⟩
  | d+1, .query v next => Fin.cons (argmaxQuery x v) (path x d (next (argmaxQuery x v)))

private theorem path_result (d : ℕ) (T : QueryTree n) (x y : Fin n → ℝ)
    (hx : T.numQueries x ≤ d) (hy : T.numQueries y ≤ d)
    (he : path x d T = path y d T) : T.result x = T.result y := by
  induction d generalizing T with
  | zero =>
    cases T with
    | output => rfl
    | query => simp [QueryTree.numQueries] at hx
  | succ d ih =>
    cases T with
    | output => rfl
    | query v next =>
      have h0 : argmaxQuery x v = argmaxQuery y v := by
        simpa [path] using congrFun he 0
      simp only [QueryTree.result, ← h0]
      apply ih
      · simpa [QueryTree.numQueries] using hx
      · simpa [QueryTree.numQueries, ← h0] using hy
      · funext j
        simpa [path, ← h0] using congrFun he j.succ

private theorem upper (n : ℕ) [NeZero n] (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : QueryTree n, Recovers T ε ∧ ∀ x, Admissible x →
      T.numQueries x ≤ 2 * (n - 1) * ⌈Real.log (1 / ε) / Real.log n⌉₊ := by
  classical
  let p : Fin n := ⟨n-1, by omega⟩
  let r := ⌈Real.log (1 / ε) / Real.log n⌉₊
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : Real.log (1 / ε) / Real.log n ≤ (r : ℝ) := Nat.le_ceil _
  have hpow : (1 / ε) ≤ (n : ℝ)^r := by
    apply (Real.strictMonoOn_log.le_iff_le
      (show 0 < 1 / ε by positivity) (show 0 < (n : ℝ)^r by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).mp hr
  have herr : 1 / (n : ℝ)^r ≤ ε := (div_le_iff₀ (by positivity)).mpr (by
    have hp := (div_le_iff₀ hε).mp hpow
    simpa [mul_comm] using hp)
  obtain ⟨T, hT⟩ := rounds p rfl r (fun i => if i = p then 1 else 0) 1 (by norm_num) (by simp)
  have hb (x : Fin n → ℝ) (hx : Admissible x) : box (fun i => if i = p then 1 else 0) 1 x := by
    intro i
    by_cases hi : i = p
    · subst i
      norm_num [hx.2 p rfl]
    · simpa [hi] using hx.1 i
  exact ⟨T, fun x hx i => ((hT x hx (hb x hx)).1 i).trans herr,
    fun x hx => (hT x hx (hb x hx)).2⟩

end Sweep458321

open Sweep458321 in
theorem OMA.solution : type_of% @OMA.S_mo_458321_c2.main := by
  classical
  refine ⟨upper, ?_, ?_⟩
  · intro n inst hn ε hε hε'
    obtain ⟨T, hT, hb⟩ := upper n hn ε hε
    refine ⟨T, hT, fun x hx => ?_⟩
    let q := Real.log (1 / ε) / Real.log n
    have hn' : 0 < (n : ℝ) := by positivity
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hq : 1 ≤ q := (le_div_iff₀ hl).mpr (by
      rw [one_mul]
      exact Real.log_le_log hn' ((le_div_iff₀ hε).mpr (by
        have h := (le_div_iff₀ hn').mp hε'
        nlinarith)))
    have hc : (⌈q⌉₊ : ℝ) ≤ 2*q := by
      have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ q)
      linarith
    have hh := hb x hx
    have hn₁ : ((n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n 1)
    rw [show 4 * (n : ℝ) * Real.log (1 / ε) / Real.log n = 4 * (n : ℝ) * q by
      dsimp [q]; ring]
    have hh' : (T.numQueries x : ℝ) ≤ 2 * ((n-1 : ℕ) : ℝ) * (⌈q⌉₊ : ℝ) := by
      exact_mod_cast hh
    calc
      _ ≤ 2 * ((n-1 : ℕ) : ℝ) * (⌈q⌉₊ : ℝ) := hh'
      _ ≤ 2 * (n : ℝ) * (2*q) := by gcongr
      _ = _ := by ring
  · intro n inst hn ε hε hsmall T d hT hd
    let p : Fin n := ⟨n-1, by omega⟩
    let x : Fin n → ℝ := fun _ => 1
    have hx : Admissible x := ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl⟩
    constructor
    · have hs : Finset.univ.erase p ⊆ seen x T := by
        intro i hi
        by_contra hm
        have hip := Finset.ne_of_mem_erase hi
        let y := Function.update x i 0
        have hyj (j : Fin n) (hj : j ≠ i) : y j = 1 := Function.update_of_ne hj _ _
        have hyi : y i = 0 := Function.update_self i 0 x
        have hy : Admissible y := by
          constructor
          · intro j
            by_cases hj : j = i
            · subst j
              simp [hyi]
            · simp [hyj j hj]
          · intro j hj
            have hjp : j = p := Fin.ext hj
            exact hyj j (by simpa [hjp] using Ne.symm hip)
        have he := same_result x y T (fun j => (hy.1 j).2)
          (fun j hj => hyj j (fun h => hm (h ▸ hj)))
        have h₁ := (abs_le.mp (hT x hx i)).1
        have h₂ := (abs_le.mp (hT y hy i)).2
        rw [he, hyi] at h₂
        change -ε ≤ T.result x i - 1 at h₁
        linarith
      have hh := (Finset.card_le_card hs).trans ((seen_card x T).trans (hd x hx))
      simpa [Finset.card_erase_of_mem] using hh
    · let m := ⌊1 / (3 * ε)⌋₊ + 1
      have hm : 1 / (3 * ε) < (m : ℝ) := by
        simpa [m] using Nat.lt_floor_add_one (1 / (3 * ε))
      let enc (a : Fin (n-1) → Fin m) (i : Fin n) : ℝ :=
        if hi : i.val < n-1 then (a ⟨i.val, hi⟩ : ℕ) * (3*ε) else 1
      have ha (a : Fin (n-1) → Fin m) : Admissible (enc a) := by
        constructor
        · intro i
          unfold enc
          split
          · rename_i hi
            have hk : (a ⟨i.val, hi⟩ : ℕ) ≤ ⌊1 / (3 * ε)⌋₊ := by
              have := (a ⟨i.val, hi⟩).isLt
              dsimp [m] at this
              omega
            have hk' : ((a ⟨i.val, hi⟩ : ℕ) : ℝ) ≤ 1 / (3 * ε) :=
              (by exact_mod_cast hk : ((a ⟨i.val, hi⟩ : ℕ) : ℝ) ≤
                (⌊1 / (3 * ε)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
            exact ⟨by positivity, (le_div_iff₀ (by positivity : 0 < 3*ε)).mp hk'⟩
          · norm_num
        · intro i hi
          simp [enc, hi]
      let code := fun a => path (enc a) d T
      have hinj : Function.Injective code := by
        intro a b he
        have hres := path_result d T (enc a) (enc b) (hd _ (ha a)) (hd _ (ha b)) he
        funext j
        let i : Fin n := ⟨j.val, by have := j.isLt; omega⟩
        have hi : i.val < n-1 := j.isLt
        have h₁ := abs_le.mp (hT (enc a) (ha a) i)
        have h₂ := abs_le.mp (hT (enc b) (ha b) i)
        rw [← hres] at h₂
        simp only [enc, dif_pos hi] at h₁ h₂
        apply Fin.ext
        by_contra hne
        have hdif : (a j : ℕ) + 1 ≤ b j ∨ (b j : ℕ) + 1 ≤ a j := by omega
        rcases hdif with h | h
        · have h' : ((a j : ℕ) : ℝ) + 1 ≤ (b j : ℕ) := by exact_mod_cast h
          nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 3*ε by positivity), h₁.1, h₁.2, h₂.1, h₂.2]
        · have h' : ((b j : ℕ) : ℝ) + 1 ≤ (a j : ℕ) := by exact_mod_cast h
          nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 3*ε by positivity), h₁.1, h₁.2, h₂.1, h₂.2]
      have hcard := Fintype.card_le_of_injective code hinj
      simp [code, Fintype.card_fun] at hcard
      calc
        _ ≤ (m : ℝ)^(n-1) := by gcongr
        _ ≤ _ := by exact_mod_cast hcard
