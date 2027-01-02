import OMAStatements.S_mo_187801_c2

open OMA.S_mo_187801_c2

private theorem mem_int {l u x : ℤ} : x ∈ interval l u ↔ l ≤ x ∧ x ≤ u := by
  simp only [interval, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hu⟩
    exact ⟨(x-l).toNat, by omega, by omega⟩

private theorem adm_shift (n : ℤ) (s : Bool) (q : Quad) (t : ℤ) :
    admissible n s (shift q t) ↔ admissible n s q := by
  have h : (shift q t).2.1^2 - 4*(shift q t).1*(shift q t).2.2 = q.2.1^2 - 4*q.1*q.2.2 := by
    dsimp [shift, value]
    ring
  change (q.1 ≠ 0 ∧ (s = true → _)) ↔ _
  rw [h]
  rfl
  
private theorem val_shift (q : Quad) (t x : ℤ) : value (shift q t) x = value q (x+t) := by
  dsimp [shift, value]
  ring

private theorem abs_factor {a b : ℤ} (hb : b ≠ 0) : |a| ≤ |a*b| := by
  rw [abs_mul]
  have h : (1 : ℤ) ≤ |b| := by have := abs_pos.mpr hb; omega
  nlinarith [mul_nonneg (abs_nonneg a) (show 0 ≤ |b|-1 by omega)]

private theorem pt_bound {n : ℤ} {b : Bool} {q : Quad} {p : ℤ × ℤ}
    (hn : n ≠ 0) (hp : point n b q p) : |p.2| ≤ |n| ∧ |value q p.1| ≤ |n| := by
  have h : (p.2-value q p.1)*(p.2+value q p.1) = n := by linarith only [hp.2, show
    (p.2-value q p.1)*(p.2+value q p.1) = p.2^2-(value q p.1)^2 by ring]
  have h₁ : |p.2-value q p.1| ≤ |n| := by
    rw [← h]
    exact abs_factor (by intro hz; simp [hz] at h; exact hn h.symm)
  have h₂ : |p.2+value q p.1| ≤ |n| := by
    rw [← h, mul_comm]
    exact abs_factor (by intro hz; simp [hz] at h; exact hn h.symm)
  rcases abs_le.mp h₁ with ⟨_, _⟩
  rcases abs_le.mp h₂ with ⟨_, _⟩
  exact ⟨abs_le.mpr (by omega), abs_le.mpr (by omega)⟩

private theorem shape {n : ℤ} (hn : 0 < |n|) (s : Bool) (c : ℤ) (hc : |c| ≤ |n|) :
    (1,-1,c) ∈ candidates n s := by
  rw [candidates, Finset.mem_filter]
  refine ⟨?_, one_ne_zero, fun _ h => ?_⟩
  · simp only [Finset.mem_product, mem_int, Int.natCast_natAbs]
    have := abs_le.mp hc
    omega
  · change ((-1 : ℤ)^2 - 4*1*c)^2 + 16*1^2*n = 0 at h
    have he : (1 : ℤ) + 8 * (2*c^2-c+2*n) = 0 := by linarith only [h, show
      ((-1 : ℤ)^2-4*1*c)^2+16*1^2*n = 1+8*(2*c^2-c+2*n) by ring]
    omega

private theorem in_win {n : ℤ} {b : Bool} {q : Quad} {x y : ℤ}
    (hx : 0 ≤ x ∧ x ≤ 8*|n|) (hy : |y| ≤ |n|) (hp : point n b q (x,y)) :
    (x,y) ∈ window n b q := by
  simp only [window, Finset.mem_filter, Finset.mem_product, mem_int, Int.natCast_natAbs]
  exact ⟨⟨hx, abs_le.mp hy⟩, hp⟩

private theorem dominate (n : ℤ) (hn : n ≠ 0) (s b : Bool) (r : Quad)
    (hr : admissible n s r) (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, point n b r p) :
    ∃ q ∈ candidates n s, S.card ≤ (window n b (shift q (-(4*|n|)))).card := by
  let m := |n|
  have hm : 0 < m := abs_pos.mpr hn
  by_cases hne : S.Nonempty
  · have hxne := hne.image Prod.fst
    let lo := (S.image Prod.fst).min' hxne
    let hi := (S.image Prod.fst).max' hxne
    have lo_mem : lo ∈ S.image Prod.fst := Finset.min'_mem _ _
    have hi_mem : hi ∈ S.image Prod.fst := Finset.max'_mem _ _
    by_cases hmid : ∃ p ∈ S, lo < p.1 ∧ p.1 < hi
    · obtain ⟨p, hp, hlo, hhi⟩ := hmid
      obtain ⟨l, hl, hxl⟩ := Finset.mem_image.mp lo_mem
      obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp hi_mem
      let q := shift r p.1
      have hq := (adm_shift n s r p.1).mpr hr
      have hc : |q.2.2| ≤ m := (pt_bound hn (hS p hp)).2
      have slope (z : ℤ × ℤ) (hz : z ∈ S) :
          |(z.1-p.1)*(q.1*(z.1-p.1)+q.2.1)| ≤ 2*m := by
        have hv := (pt_bound hn (hS z hz)).2
        have eq : (z.1-p.1)*(q.1*(z.1-p.1)+q.2.1) = value r z.1-q.2.2 := by
          have hh := val_shift r p.1 (z.1-p.1)
          rw [sub_add_cancel] at hh
          change value q (z.1-p.1) = _ at hh
          rw [← hh]
          unfold value
          ring
        rw [eq]
        exact (abs_sub _ _).trans (by omega)
      let x := l.1-p.1
      let y := u.1-p.1
      have hx : x < 0 := by dsimp [x]; omega
      have hy : 0 < y := by dsimp [y]; omega
      have hx' : |q.1*x+q.2.1| ≤ 2*m :=
        (abs_factor (by omega : x ≠ 0)).trans (by rw [mul_comm]; exact slope l hl)
      have hy' : |q.1*y+q.2.1| ≤ 2*m :=
        (abs_factor (by omega : y ≠ 0)).trans (by rw [mul_comm]; exact slope u hu)
      have ha : |q.1| ≤ 4*m := by
        apply (abs_factor (by omega : y-x ≠ 0)).trans
        rw [show q.1*(y-x) = (q.1*y+q.2.1)-(q.1*x+q.2.1) by ring]
        exact (abs_sub _ _).trans (by omega)
      have hb : |q.2.1| ≤ 2*m := by
        have ⟨hx1,hx2⟩ := abs_le.mp hx'
        have ⟨hy1,hy2⟩ := abs_le.mp hy'
        apply abs_le.mpr
        rcases le_total 0 q.1 with h|h
        · have := mul_nonpos_of_nonneg_of_nonpos h hx.le
          have := mul_nonneg h hy.le
          omega
        · have := mul_nonneg_of_nonpos_of_nonpos h hx.le
          have := mul_nonpos_of_nonpos_of_nonneg h hy.le
          omega
      refine ⟨q, ?_, ?_⟩
      · simp only [candidates, Finset.mem_filter, Finset.mem_product, mem_int, Int.natCast_natAbs]
        have := abs_le.mp ha
        have := abs_le.mp hb
        have := abs_le.mp hc
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hq⟩
      · apply Finset.card_le_card_of_injOn (fun z : ℤ × ℤ => (z.1-p.1+4*m,z.2))
        · intro z hz
          have hxz : |z.1-p.1| ≤ 2*m := by
            by_cases he : q.1*(z.1-p.1)+q.2.1 = 0
            · apply (abs_factor hq.1).trans
              rw [mul_comm, show q.1*(z.1-p.1) = -q.2.1 by omega, abs_neg]
              exact hb
            · exact (abs_factor he).trans (slope z hz)
          have := abs_le.mp hxz
          apply in_win (by omega) (pt_bound hn (hS z hz)).1
          simpa [point, val_shift, q, m, sub_eq_add_neg, add_assoc] using hS z hz
        · intro a _ c _ h
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h
          exact Prod.ext (by dsimp at h₁; omega) h₂
    · have ends (z : ℤ × ℤ) (hz : z ∈ S) : z.1 = lo ∨ z.1 = hi := by
        have hh := Finset.mem_image_of_mem Prod.fst hz
        have h₁ : lo ≤ z.1 := Finset.min'_le _ _ hh
        have h₂ : z.1 ≤ hi := Finset.le_max' _ _ hh
        by_contra h
        push_neg at h
        exact hmid ⟨z, hz, by omega, by omega⟩
      have hchoose : ∃ p ∈ S, p.2 = 0 → ∀ z ∈ S, z.2 = 0 := by
        by_cases h : ∃ z ∈ S, z.2 ≠ 0
        · obtain ⟨p,hp,hnp⟩ := h
          exact ⟨p,hp,fun h => (hnp h).elim⟩
        · obtain ⟨p,hp⟩ := hne
          exact ⟨p,hp,fun _ z hz => by by_contra he; exact h ⟨z,hz,he⟩⟩
      obtain ⟨p,hp,hzero⟩ := hchoose
      let c := value r p.1
      let f (z : ℤ × ℤ) : ℤ × ℤ := (4*m+(if z.1=lo then 0 else 1),
        if 0 ≤ z.2 then |p.2| else -|p.2|)
      refine ⟨(1,-1,c), shape hm s c (pt_bound hn (hS p hp)).2, ?_⟩
      apply Finset.card_le_card_of_injOn f
      · intro z hz
        have hshift (j : ℤ) (hj : j = 0 ∨ j = 1) :
            value (shift (1,-1,c) (-(4*|n|))) (4*m+j) = c := by
          rw [val_shift, show 4*m+j + -(4*|n|) = j by dsimp [m]; ring]
          rcases hj with rfl|rfl <;> simp [value]
        have h₁ := hS z hz
        have h₂ := hS p hp
        have hy := (pt_bound hn h₂).1
        by_cases hx : z.1=lo <;> by_cases hz' : 0 ≤ z.2
        all_goals
          simp only [f, hx, hz', if_true, if_false]
          apply in_win (by change 0 ≤ _ ∧ _ ≤ 8*m; omega) (by simpa using hy)
          simp only [point]
          refine ⟨?_, ?_⟩
          · first | exact Or.inr (abs_nonneg _) | exact Or.inl (h₁.1.resolve_right hz')
          · rw [hshift _ (by simp)]
            simpa [c, sq_abs] using h₂.2
      · intro a ha d hd hh
        have hx := congrArg Prod.fst hh
        have hy := congrArg Prod.snd hh
        have he : a.1 = d.1 := by
          have := ends a ha
          have := ends d hd
          dsimp [f] at hx
          split at hx <;> split at hx <;> omega
        have hval : a.2^2 = d.2^2 := by
          have hh₁ := (hS a ha).2
          have hh₂ := (hS d hd).2
          change a.2^2 - (value r a.1)^2 = n at hh₁
          rw [he] at hh₁
          linarith only [hh₁, hh₂]
        refine Prod.ext he ?_
        by_cases hpz : p.2 = 0
        · rw [hzero hpz a ha, hzero hpz d hd]
        · have hpos := abs_pos.mpr hpz
          dsimp [f] at hy
          have hh₀ : (a.2-d.2)*(a.2+d.2) = 0 := by nlinarith only [hval]
          rcases mul_eq_zero.mp hh₀ with h|h
          · omega
          · split at hy <;> split at hy <;> omega
  · exact ⟨(1,-1,0), shape hm s 0 (by simp), by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_187801_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn s b
    have hn0 : n ≠ 0 := by
      intro h
      exact hn 2 Nat.prime_two (by simp [h])
    let m := |n|
    let pool := (candidates n s).image (fun q => shift q (-(4*m)))
    have hm : 0 < m := abs_pos.mpr hn0
    have hpool : pool.Nonempty := ⟨_, Finset.mem_image_of_mem _ (shape hm s 0 (by simp))⟩
    obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_sup pool hpool (fun q => (window n b q).card)
    simp only [winners, Int.natCast_natAbs]
    refine ⟨⟨q, Finset.mem_filter.mpr ⟨hq, heq.symm⟩⟩, ?_⟩
    intro q hq
    change q ∈ pool.filter (fun v => (window n b v).card =
      pool.sup (fun w => (window n b w).card)) at hq
    obtain ⟨hq, hmax⟩ := Finset.mem_filter.mp hq
    obtain ⟨q₀,h₀,rfl⟩ := Finset.mem_image.mp hq
    have hqa := (adm_shift n s q₀ (-(4*m))).mpr (Finset.mem_filter.mp h₀).2
    have hbest (r : Quad) (hr : admissible n s r) (S : Finset (ℤ × ℤ))
        (hs : ∀ p ∈ S, point n b r p) :
        S.card ≤ (window n b (shift q₀ (-(4*m)))).card := by
      obtain ⟨v, hv, hc⟩ := dominate n hn0 s b r hr S hs
      have hv' : shift v (-(4*m)) ∈ pool := Finset.mem_image_of_mem _ hv
      exact hc.trans ((Finset.le_sup (f := fun w => (window n b w).card) hv').trans_eq hmax.symm)
    refine ⟨hqa, ?_, hbest⟩
    intro p
    refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => ?_⟩
    by_contra hh
    have hle := hbest _ hqa (insert p (window n b (shift q₀ (-(4*m))))) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hp
      · exact (Finset.mem_filter.mp hz).2)
    rw [Finset.card_insert_of_notMem hh] at hle
    omega
  · refine ⟨?_, by norm_num [admissible, exampleN, exampleQ], ?_⟩
    · intro p hp hd
      have hs : Squarefree (7420738134810 : ℕ) := by
        rw [Nat.squarefree_iff_minSqFac]
        norm_num [Nat.minSqFac]
        repeat (rw [Nat.minSqFacAux]; norm_num)
      have hf := hs.natFactorization_le_one p
      have hh := Int.natAbs_dvd_natAbs.mpr hd
      have hdiv : p^4 ∣ (7420738134810 : ℕ)^2 := by
        rw [exampleN, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at hh
        exact hh
      have hle := (hp.pow_dvd_iff_le_factorization (by decide)).mp hdiv
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      omega
    · exact ⟨{(73232556, 5370211019003688), (30130868, 915048004877080), (18508132, 349681107422920), (12636840, 166733558916624),
      (11407728, 137144528726400), (10662968, 120679834908080), (9787832, 102742905503920), (7926808, 69648967788400),
      (5717692, 39204765509000), (5682192, 38792808172800), (4372584, 25260961349232), (4347300, 25031087767224),
      (4127728, 23083564025600), (3830232, 20582711431920), (3459176, 17680641384848), (3213564, 15888353662728),
      (2984200, 14304003542224), (2779692, 12961637980200), (2515844, 11323418475512), (2418032, 10741772961920),
      (1981132, 8300212077080), (1933968, 8050830721920), (1906360, 7906034547376), (1802184, 7367249857968),
      (1512568, 5926289043920), (1415332, 5458439028920), (1313916, 4977104757768), (1184228, 4368850400200),
      (1028904, 3644820805392), (916728, 3118256341200), (884632, 2965822647920), (793880, 2526787692176),
      (757308, 2344876443000), (737192, 2243082461200), (657040, 1819684490624), (614932, 1579764981080),
      (594228, 1454788621800), (527728, 996782134400), (489444, 641835167688), (460272, 0)}, by decide, by decide, by decide⟩
