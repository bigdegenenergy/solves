import OMAStatements.S_oeis_a263563_c2

open OMA.S_oeis_a263563_c2

namespace OMA.P_oeis_a263563_c2

def Read (D : ℕ → ℕ) (k p n : ℕ) : Prop :=
  k < p ∧ (∀ x, k < x → x < p → D x = 0) ∧
    ∀ i < (digs n).length, D (p+i) = (digs n).getD i 0

lemma first {n : ℕ} (h : 0 < n) : (digs n).getD 0 0 ≠ 0 := by
  have hn : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt h)
  have hl : 0 < (digs n).length := by simpa [digs, List.length_pos_iff] using hn
  have hlen : 0 < (Nat.digits 10 n).length := by simpa [digs] using hl
  unfold digs
  rw [List.getD_reverse _ hlen, Nat.sub_zero,
    List.getD_eq_getElem _ _ (by omega), ← List.getLast_eq_getElem hn]
  exact Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt h)

lemma len_pos {n : ℕ} (h : 0 < n) : 0 < (digs n).length := by
  simpa [digs, List.length_pos_iff, Nat.digits_ne_nil_iff_ne_zero] using Nat.ne_of_gt h

lemma Read.nonzero {D k p n} (h : Read D k p n) (hn : 0 < n) : D p ≠ 0 := by
  simpa using (h.2.2 0 (len_pos hn)).symm ▸ first hn

lemma word (D : ℕ → ℕ) (p l : ℕ) (hl : 0 < l) (hp : D p ≠ 0)
    (hd : ∀ i < l, D (p+i) < 10) :
    ∃ n, 0 < n ∧ (digs n).length = l ∧ ∀ i < l, (digs n).getD i 0 = D (p+i) := by
  let W := List.ofFn (fun i : Fin l => D (p+i))
  let n := Nat.ofDigits 10 W.reverse
  have hh : digs n = W := by
    unfold digs n
    rw [Nat.digits_ofDigits, List.reverse_reverse]
    · decide
    · simpa [W, List.forall_mem_ofFn_iff] using (fun i : Fin l => hd i i.isLt)
    · intro hn
      rw [List.getLast_reverse, List.head_eq_getElem]
      simpa [W] using hp
  refine ⟨n, ?_, by simp [hh, W], fun i hi => ?_⟩
  · by_contra! hn
    have := congrArg List.length hh
    simp [Nat.eq_zero_of_le_zero hn, digs, W] at this
    omega
  · rw [hh, List.getD_eq_getElem W 0 (by simpa [W])]
    simp [W]

lemma extend (D f p : ℕ → ℕ) (k : ℕ) (hd : ∀ x, D x < 10)
    (hn : ∀ x, ∃ y ≥ x, D y ≠ 0)
    (hf : ∀ i ≤ k, 0 < f i ∧ Read D i (p i) (f i))
    (hi : ∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j) :
    ∃ c, SelfDescribing c ∧ ∀ i ≤ k, c i = f i := by
  classical
  have ex (i : ℕ) : ∃ j, D (i+1+j) ≠ 0 := by
    obtain ⟨y, hy, h⟩ := hn (i+1)
    exact ⟨y-(i+1), by convert h using 2 <;> omega⟩
  let M := (Finset.range (k+1)).sup (fun i => (digs (f i)).length)
  have hm (i : ℕ) (h : i ≤ k) : (digs (f i)).length ≤ M :=
    Finset.le_sup (f := fun i => (digs (f i)).length) (Finset.mem_range.mpr (by omega))
  let s (i : ℕ) := i+1+Nat.find (ex i)
  have aux (i : ℕ) : ∃ n, 0 < n ∧ (digs n).length = M+i+1 ∧ Read D i (s i) n := by
    obtain ⟨n, hn, hlen, h⟩ := word D (s i) (M+i+1) (by omega) (Nat.find_spec (ex i)) (fun _ _ => hd _)
    refine ⟨n, hn, hlen, by dsimp [s]; omega, ?_, ?_⟩
    · intro x hx hs
      have hz := not_not.mp (Nat.find_min (ex i) (m := x-(i+1)) (by dsimp [s] at hs; omega))
      convert hz using 2 <;> omega
    · intro t ht
      exact (h t (hlen ▸ ht)).symm
  choose g hg hlen hread using aux
  let c (i : ℕ) := if i ≤ k then f i else g i
  refine ⟨c, ⟨fun i => ?_, ?_, D, fun i => ?_⟩, fun i hi => if_pos hi⟩
  · unfold c
    split
    · exact (hf _ ‹_›).1
    · exact hg _
  · intro i j h
    have hL := congrArg (fun n => (digs n).length) h
    by_cases a : i ≤ k <;> by_cases b : j ≤ k
    · exact hi i a j b (by simpa [c,a,b] using h)
    · simp [c,a,b,hlen] at hL
      have := hm i a
      omega
    · simp [c,a,b,hlen] at hL
      have := hm j b
      omega
    · simpa [c,a,b,hlen] using hL
  · have H : ∃ p, Read D i p (c i) := by
      by_cases h : i ≤ k
      · exact ⟨p i, by simpa [c,h] using (hf i h).2⟩
      · exact ⟨s i, by simpa [c,h] using hread i⟩
    obtain ⟨v, hv, hz, ht⟩ := H
    refine ⟨v-(i+1), fun t h => hz _ (by omega) (by omega), fun t h => ?_⟩
    convert ht t h using 2 <;> omega

lemma used (b D p : ℕ → ℕ) (hb : ∀ i, 0 < b i) (hi : Function.Injective b)
    (hm : ∀ c, SelfDescribing c → ¬ LexLt c b) (hr : ∀ i, Read D i (p i) (b i))
    (hd : ∀ x, D x < 10) {k q n : ℕ} (hn : 0 < n) (hlt : n < b k)
    (hprev : ∀ i < k, p i + (digs (b i)).length ≤ q)
    (hp : p k ≤ q) (hmatch : ∀ i < (digs n).length, p k+i < q →
      D (p k+i) = (digs n).getD i 0) : ∃ i < k, b i = n := by
  classical
  by_contra! h
  let E (x : ℕ) := if x < q then D x else
    if x < p k+(digs n).length then (digs n).getD (x-p k) 0 else 1
  let f (i : ℕ) := if i < k then b i else n
  have hd' (x : ℕ) : E x < 10 := by
    unfold E
    split
    · exact hd x
    split
    · rw [List.getD_eq_getElem _ _ (by omega)]
      apply Nat.digits_lt_base (m := n) (by decide : 1 < 10)
      simpa only [digs,List.mem_reverse] using
        (List.getElem_mem (l := digs n) (n := x-p k) (by omega))
    · decide
  have eventual (x : ℕ) : ∃ y ≥ x, E y ≠ 0 := by
    let y := max x (max q (p k+(digs n).length))
    have hq : q ≤ y := by dsimp [y]; omega
    have he : p k+(digs n).length ≤ y := by dsimp [y]; omega
    exact ⟨y, le_max_left _ _, by simp [E,not_lt.mpr hq,not_lt.mpr he]⟩
  have hread (i : ℕ) (hik : i ≤ k) : 0 < f i ∧ Read E i (p i) (f i) := by
    by_cases h' : i < k
    · obtain ⟨ha,hz,ht⟩ := hr i
      have H := hprev i h'
      exact ⟨by simp [f,h',hb], ha, fun x hx hx' => by simp [E, show x < q by omega, hz x hx hx'],
        fun j hj => by simp [f,h'] at hj ⊢; simpa [E, show p i+j < q by omega] using ht j hj⟩
    · have : i = k := by omega
      subst i
      refine ⟨by simpa [f], (hr k).1, fun x hx hx' => by simp [E, show x < q by omega, (hr k).2.1 x hx hx'], ?_⟩
      intro j hj
      simp [f] at hj ⊢
      by_cases hj' : p k+j < q
      · simpa [E,hj'] using hmatch j hj hj'
      · simp [E,hj',show p k+j < p k+(digs n).length by omega]
  have hinj (i : ℕ) (hik : i ≤ k) (j : ℕ) (hjk : j ≤ k) (e : f i = f j) : i = j := by
    by_cases a : i < k <;> by_cases b' : j < k
    · exact hi (by simpa [f,a,b'] using e)
    · exact (h i a (by simpa [f,a,b'] using e)).elim
    · exact (h j b' (by simpa [f,a,b'] using e.symm)).elim
    · omega
  obtain ⟨c,hc,he⟩ := extend E f p k hd' eventual hread hinj
  apply hm c hc
  refine ⟨k,fun i h => by simpa [f,h] using he i h.le,?_⟩
  have hk : c k = n := by simpa [f] using he k le_rfl
  exact hk.trans_lt hlt

lemma mask {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hl : j < (digs n).length)
    (hz : (digs n).getD j 0 ≠ 0) :
    ∃ m, 0 < m ∧ m < n ∧ (digs m).length = (digs n).length ∧
      ∀ i < (digs n).length, (digs m).getD i 0 = if i < j then (digs n).getD i 0 else 0 := by
  let L := Nat.digits 10 n
  let d := L.length-j
  have hL : L.length = (digs n).length := by simp [digs,L]
  have hd : d < L.length := by dsimp [d]; omega
  have ht : (L.drop d) ≠ [] := by simp [← List.length_pos_iff]; omega
  have hlast : (L.drop d).getLast ht ≠ 0 := by
    rw [List.getLast_drop]
    exact Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hn)
  have hx : 0 < n / 10^d := by
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10)]
    have := Nat.pow_length_le_mul_ofDigits (b := 8) ht hlast
    have : 0 < (8+2 : ℕ)^(L.drop d).length := by positivity
    change 0 < Nat.ofDigits (8+2) (L.drop d)
    omega
  let m := 10^d*(n/10^d)
  have hmd : Nat.digits 10 m = List.replicate d 0 ++ L.drop d := by
    unfold m
    rw [Nat.digits_base_pow_mul (by decide : 1 < 10) hx,
      Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10),
      Nat.digits_ofDigits 10 (by decide) _ (fun a ha => Nat.digits_lt_base (by decide : 1 < 10)
        (List.mem_of_mem_drop ha)) (fun _ => hlast)]
  have hlen : (digs m).length = (digs n).length := by
    change (Nat.digits 10 m).reverse.length = (digs n).length
    rw [List.length_reverse, hmd, ← hL]
    simp only [List.length_append,List.length_replicate,List.length_drop]
    omega
  have hv (i : ℕ) (hi : i < (digs n).length) :
      (digs m).getD i 0 = if i < j then (digs n).getD i 0 else 0 := by
    have hmi : i < (Nat.digits 10 m).length := by
      have him : i < (digs m).length := hlen.symm ▸ hi
      simpa [digs] using him
    rw [digs, digs, List.getD_reverse _ hmi, List.getD_reverse _ (by omega : i < L.length), hmd]
    simp only [List.length_append,List.length_replicate,List.length_drop]
    have he : d+(L.length-d)-1-i = L.length-1-i := by omega
    rw [he]
    by_cases h : i < j
    · rw [if_pos h, List.getD_append_right _ _ _ _ (by simp; dsimp [d]; omega),
        List.getD_eq_getElem _ _ (by simp; dsimp [d]; omega),
        List.getD_eq_getElem _ _ (by omega), List.getElem_drop]
      congr 1
      simp only [List.length_replicate]
      omega
    · rw [if_neg h, List.getD_append _ _ _ _ (by simp; dsimp [d]; omega)]
      exact List.getD_replicate 0 (by dsimp [d]; omega)
  refine ⟨m, by dsimp [m]; positivity, ?_, hlen, hv⟩
  have hle : m ≤ n := by simpa [m, Nat.mul_comm] using Nat.div_mul_le_self n (10^d)
  have hh := hv j hl
  simp only [lt_irrefl, if_false] at hh
  exact lt_of_le_of_ne hle (fun h => hz (h ▸ hh))

def Zeros (D : ℕ → ℕ) (x r : ℕ) : Prop := ∀ t < r, D (x+t) = 0

end OMA.P_oeis_a263563_c2

open OMA.P_oeis_a263563_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a263563_c2.main := by
  classical
  intro b ⟨hb, hi, D, hD⟩ hm m hmp
  by_contra! missing
  choose j hz ht using hD
  let p (i : ℕ) := i+1+j i
  have hr (i : ℕ) : Read D i (p i) (b i) := by
    refine ⟨by dsimp [p]; omega, fun x hx hxp => ?_, ht i⟩
    have H := hz i (x-(i+1)) (by dsimp [p] at hxp; omega)
    convert H using 2 <;> omega
  let e (i : ℕ) := p i+(digs (b i)).length
  have cover (x : ℕ) (hx : 0 < x) : ∃ k, k < x ∧ x < e k :=
    ⟨x-1, by omega, by have := (hr (x-1)).1; have := len_pos (hb (x-1)); dsimp [e]; omega⟩
  let F (x : ℕ) := if x = 0 then 0 else D x
  have fpos (x : ℕ) (hx : 0 < x) : F x = D x := by simp [F,show x ≠ 0 by omega]
  have hf (x : ℕ) : F x < 10 := by
    by_cases hx : x = 0
    · simp [F,hx]
    have hx' : 0 < x := by omega
    rw [fpos x hx']
    have h := hr (x-1)
    by_cases H : x < p (x-1)
    · rw [h.2.1 _ (by omega) H]; decide
    · have he : x < e (x-1) := by have := h.1; have := len_pos (hb (x-1)); dsimp [e]; omega
      have h' := h.2.2 (x-p (x-1)) (by dsimp [e] at he; omega)
      rw [show p (x-1)+(x-p (x-1)) = x by omega] at h'
      rw [h',List.getD_eq_getElem _ _ (by dsimp [e] at he; omega)]
      apply Nat.digits_lt_base (m := b (x-1)) (by decide : 1 < 10)
      simpa only [digs,List.mem_reverse] using
        (List.getElem_mem (l := digs (b (x-1))) (n := x-p (x-1)) (by dsimp [e] at he; omega))
  have hF (i : ℕ) : Read F i (p i) (b i) := by
    obtain ⟨h,hz,ht⟩ := hr i
    exact ⟨h, fun x hx hp => (fpos _ (by omega)).trans (hz x hx hp),
      fun j hj => (fpos _ (by omega)).trans (ht j hj)⟩
  have nz (x : ℕ) : ∃ q ≥ x, F q ≠ 0 :=
    ⟨p x, by have := (hF x).1; omega, (hF x).nonzero (hb x)⟩
  have force (N K : ℕ) (hK : ∀ k ≥ K, m < b k ∧ N < (digs (b k)).length)
      {q r : ℕ} (hq : F q ≠ 0) (hzu : Zeros F (q-r) r) (hrq : r ≤ q)
      (hbig : (Finset.range K).sup e ≤ q) :
      ∃ y, y < q-r ∧ Zeros F y (r+1) ∧ N < y+r+1 := by
    have hqp : 0 < q := by by_contra! h; simp [F, Nat.eq_zero_of_le_zero h] at hq
    have ex : ∃ k, q < e k := let ⟨k,_,hk⟩ := cover q hqp; ⟨k,hk⟩
    let k := Nat.find ex
    have hk : q < e k := Nat.find_spec ex
    have prev (i : ℕ) (h : i < k) : e i ≤ q := le_of_not_gt (Nat.find_min ex h)
    have hKk : K ≤ k := by
      by_contra! h
      have := Finset.le_sup (f := e) (Finset.mem_range.mpr h)
      omega
    have hkp : k < q := by
      obtain ⟨i,hi,he⟩ := cover q hqp
      exact lt_of_le_of_lt (Nat.find_min' ex he) hi
    have hpq : p k ≤ q := by
      by_contra! h
      exact hq ((hF k).2.1 q hkp h)
    have hp : p k < q := by
      by_contra! h
      have eq : p k = q := by omega
      obtain ⟨i,_,he⟩ := used b F p hb hi hm hF hf hmp (hK k hKk).1 prev hpq
        (fun t _ h => by omega)
      exact missing i he
    have hbefore : p k < q-r := by
      by_contra! h
      have eq := hzu (p k-(q-r)) (by omega)
      rw [show q-r+(p k-(q-r)) = p k by omega] at eq
      exact (hF k).nonzero (hb k) eq
    have hidx : q-p k < (digs (b k)).length := by dsimp [e] at hk; omega
    have hval := (hF k).2.2 (q-p k) hidx
    rw [show p k+(q-p k) = q by omega] at hval
    obtain ⟨n,hpn,hn,hlen,he⟩ := mask (hb k) (by omega) hidx (hval ▸ hq)
    obtain ⟨i,hik,hin⟩ := used b F p hb hi hm hF hf hpn hn prev hpq (by
      intro t ht h
      rw [hlen] at ht
      rw [he t ht,if_pos (by omega)]
      exact (hF k).2.2 t ht)
    have hli : (digs (b i)).length = (digs (b k)).length := by rw [hin,hlen]
    have hprior := prev i hik
    dsimp [e] at hprior
    let y := e i-(r+1)
    have hy : y < q-r := by dsimp [y,e]; omega
    refine ⟨y,hy,fun t ht => ?_,by dsimp [y,e]; have := (hK k hKk).2; omega⟩
    let a := y+t-p i
    have ha : a < (digs (b k)).length := by dsimp [a,y,e]; omega
    have hda := (hF i).2.2 a (hli.symm ▸ ha)
    rw [hin, he a ha]
      at hda
    have ha' : p i+a = y+t := by dsimp [a,y,e]; omega
    rw [ha'] at hda
    rw [hda]
    split
    · rename_i hh
      have hv := (hF k).2.2 a ha
      have hz := hzu (p k+a-(q-r)) (by dsimp [a,y,e] at *; omega)
      rw [show q-r+(p k+a-(q-r)) = p k+a by dsimp [a,y,e] at *; omega] at hz
      exact hv.symm.trans hz
    · rfl
  have large (N : ℕ) : ∃ K, ∀ k ≥ K, m < b k ∧ N < (digs (b k)).length := by
    obtain ⟨K,hK⟩ := (Filter.tendsto_atTop_atTop.1 hi.nat_tendsto_atTop)
      (max (m+1) (10^N))
    refine ⟨K,fun k hk => ⟨?_,?_⟩⟩
    · have := hK k hk
      omega
    · simpa [digs] using ((Nat.lt_digits_length_iff (by decide : 1 < 10) (b k)).2
        (le_trans (le_max_right _ _) (hK k hk)))
  have bounded : ∃ r A, ∀ x ≥ A, ¬ Zeros F x (r+1) := by
    by_contra! unbounded
    obtain ⟨K,hK⟩ := large 0
    let B := (Finset.range K).sup e
    obtain ⟨a,_,hex⟩ := unbounded B 0
    have ex : ∃ x, Zeros F x (B+1) := ⟨a,hex⟩
    let x := Nat.find ex
    have hx : Zeros F x (B+1) := Nat.find_spec ex
    let q := Nat.find (nz x)
    have hq : x ≤ q ∧ F q ≠ 0 := Nat.find_spec (nz x)
    have hlen : B+1 ≤ q-x := by
      by_contra! h
      exact hq.2 (by simpa [show x+(q-x)=q by omega] using hx (q-x) h)
    have hzq : Zeros F (q-(q-x)) (q-x) := by
      intro t ht
      by_contra h
      exact Nat.find_min (nz x) (m := q-(q-x)+t) (by omega) ⟨by omega,h⟩
    obtain ⟨y,hy,hyz,_⟩ := force 0 K hK hq.2 hzq (by omega) (by dsimp [B] at hlen; omega)
    exact Nat.find_min ex (by omega : y < x)
      (fun t ht => hyz t (by omega))
  let R := Nat.find (show ∃ r, ∃ A, ∀ x ≥ A, ¬ Zeros F x (r+1) from bounded)
  obtain ⟨A,hA⟩ := Nat.find_spec (show ∃ r, ∃ A, ∀ x ≥ A, ¬ Zeros F x (r+1) from bounded)
  obtain ⟨K,hK⟩ := large (A+R)
  let B := max A ((Finset.range K).sup e)
  have occur : ∃ x ≥ B, Zeros F x R := by
    by_cases h : R = 0
    · exact ⟨B,le_rfl,fun t ht => by omega⟩
    by_contra! H
    exact Nat.find_min (show ∃ r, ∃ A, ∀ x ≥ A, ¬ Zeros F x (r+1) from bounded)
      (show R-1 < R by omega) ⟨B,by simpa [show R-1+1=R by omega] using H⟩
  obtain ⟨x,hx,hz⟩ := occur
  have hq : F (x+R) ≠ 0 := by
    intro h
    apply hA x (le_trans (le_max_left _ _) hx)
    intro t ht
    by_cases h' : t < R
    · exact hz t h'
    · simpa [show t = R by omega] using h
  obtain ⟨y,_,hy,hbound⟩ := force (A+R) K hK (q := x+R) (r := R) hq (by simpa using hz)
    (by omega) (le_trans (le_max_right _ _) (by omega : B ≤ x+R))
  exact hA y (by omega) hy
