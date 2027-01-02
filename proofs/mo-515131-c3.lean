import OMAStatements.S_mo_515131_c3

/-!
Proof of `OMA.S_mo_515131_c3.main`.

Parts 1 and 2 adapt the rational-cut shrinking and minimal-hit framework of
`mo-515131-c2`: Part 1 replaces unbounded arithmetic witnesses by a single
bounded witness `B` so the output code is `Delta^0_0`-definable and the
minimal-hit and shrinking arguments use only `Sigma^0_1`-induction in `RCA_0`.
Part 2 converts any uncoded closed family to an RM-code via `BOOT` and invokes
Part 1.
-/

namespace OMA.P_mo_515131_c3

open OMA.S_mo_515131_c3

/-! Part 1: Coded F_sigma reduction in RCA_0 -/

section Part1

variable {N : Type} [LinearOrder N] (M : Arithmetic N)

omit [LinearOrder N] in
lemma term_fst : Term M M.fst := Term.fst Term.var

omit [LinearOrder N] in
lemma term_snd : Term M M.snd := Term.snd Term.var

omit [LinearOrder N] in
lemma term_comp {f g : N → N} (hf : Term M f) (hg : Term M g) :
    Term M (fun z => f (g z)) := by
  induction hf with
  | var => exact hg
  | const a => exact Term.const a
  | succ _ ih => exact Term.succ ih
  | add _ _ ih1 ih2 => exact Term.add ih1 ih2
  | mul _ _ ih1 ih2 => exact Term.mul ih1 ih2
  | pair _ _ ih1 ih2 => exact Term.pair ih1 ih2
  | fst _ ih => exact Term.fst ih
  | snd _ ih => exact Term.snd ih

lemma delta0_comp (h : RCA₀ M) {P : N → Prop} (hP : Delta0 M P) {f : N → N} (hf : Term M f) :
    Delta0 M (fun z => P (f z)) := by
  induction hP generalizing f with
  | eq h1 h2 => exact Delta0.eq (term_comp M h1 hf) (term_comp M h2 hf)
  | lt h1 h2 => exact Delta0.lt (term_comp M h1 hf) (term_comp M h2 hf)
  | le h1 h2 => exact Delta0.le (term_comp M h1 hf) (term_comp M h2 hf)
  | mem hA h1 => exact Delta0.mem hA (term_comp M h1 hf)
  | neg _ ih => exact Delta0.neg (ih hf)
  | conj _ _ ih1 ih2 => exact Delta0.conj (ih1 hf) (ih2 hf)
  | disj _ _ ih1 ih2 => exact Delta0.disj (ih1 hf) (ih2 hf)
  | imp _ _ ih1 ih2 => exact Delta0.imp (ih1 hf) (ih2 hf)
  | @bex t P ht _ ih =>
    refine Delta0.bex (term_comp M ht hf) ?_
    have hg : Term M (fun z => M.pair (f (M.fst z)) (M.snd z)) :=
      Term.pair (term_comp M hf (term_fst M)) (term_snd M)
    have hsub := ih hg
    simpa only [h.left, h.right] using hsub
  | @ball t P ht _ ih =>
    refine Delta0.ball (term_comp M ht hf) ?_
    have hg : Term M (fun z => M.pair (f (M.fst z)) (M.snd z)) :=
      Term.pair (term_comp M hf (term_fst M)) (term_snd M)
    have hsub := ih hg
    simpa only [h.left, h.right] using hsub

lemma sigma1_of_delta0 (h : RCA₀ M) {P : N → Prop} (hP : Delta0 M P) : Sigma1 M P :=
  ⟨fun z _ => P z, delta0_comp M h hP (term_fst M), fun _ => ⟨fun hp => ⟨M.zero, hp⟩, fun ⟨_, hp⟩ => hp⟩⟩

lemma rca_comp_delta0 (h : RCA₀ M) {P : N → Prop} (hP : Delta0 M P) : {z | P z} ∈ M.sets :=
  h.comp (sigma1_of_delta0 M h hP) (sigma1_of_delta0 M h (Delta0.neg hP))

def GoodBound (Q X : Set N) (n m a b B : N) : Prop :=
  ∀ t, t ≤ m → t < m → M.fst t ≤ n →
    ∃ c, c ≤ B ∧ ∃ d, d ≤ B ∧
      M.pair t (M.pair c d) ∈ X ∧ Below M Q c a ∧ Below M Q b d

def Mark (Q X : Set N) (n m a b B u v : N) : Prop :=
  ¬ GoodBound M Q X n m a b B ∨ M.pair m (M.pair u v) ∈ X ∨ v = a ∨ u = b

def Output (Q X : Set N) (n : N) : Set N :=
  {z |
    let l := M.snd (M.fst z)
    let ab := M.fst (M.snd l)
    Mark M Q X n (M.pair (M.fst (M.fst z)) (M.fst l))
      (M.fst ab) (M.snd ab) (M.snd (M.snd l))
      (M.fst (M.snd z)) (M.snd (M.snd z))}

def Hit (Q X x : Set N) (n m : N) : Prop :=
  M.fst m ≤ n ∧ ClosedAt M Q X m x

def BMiss (Q X x : Set N) (n m : N) : Prop :=
  ∃ B, ∀ t, t ≤ m → t < m → M.fst t ≤ n →
    ∃ c, c ≤ B ∧ ∃ d, d ≤ B ∧ ∃ s, s ≤ B ∧
      M.pair t (M.pair c d) ∈ X ∧ c ∈ x ∧ s ∉ x ∧ Below M Q s d

def ReadyBound (Q X x : Set N) (n r m : N) : Prop :=
  ∃ w, m ≤ r →
    M.fst w ∈ x ∧
    (∃ s, s ≤ M.snd (M.snd w) ∧ s ∉ x ∧ Below M Q s (M.fst (M.snd w))) ∧
    GoodBound M Q X n m (M.fst w) (M.fst (M.snd w)) (M.snd (M.snd w))

lemma delta0_goodBound {Q X : Set N} (hQ : Q ∈ M.sets) (hX : X ∈ M.sets) (n : N)
    {fm fa fb fB : N → N} (hm : Term M fm) (ha : Term M fa) (hb : Term M fb) (hB : Term M fB) :
    Delta0 M (fun z => GoodBound M Q X n (fm z) (fa z) (fb z) (fB z)) := by
  dsimp only [GoodBound, Below]
  have tf := term_fst M
  have ts := term_snd M
  refine Delta0.ball hm ?_
  refine Delta0.imp (Delta0.lt ts (term_comp M hm tf)) ?_
  refine Delta0.imp (Delta0.le (Term.fst ts) (Term.const n)) ?_
  refine Delta0.bex (term_comp M hB tf) ?_
  refine Delta0.bex (term_comp M hB (Term.fst tf)) ?_
  refine Delta0.conj (Delta0.mem hX (Term.pair (Term.snd (Term.fst tf))
    (Term.pair (Term.snd tf) ts))) ?_
  refine Delta0.conj (Delta0.mem hQ (Term.pair (Term.snd tf)
    (term_comp M ha (Term.fst (Term.fst tf))))) ?_
  exact Delta0.mem hQ (Term.pair (term_comp M hb (Term.fst (Term.fst tf))) ts)

lemma output_mem (h : RCA₀ M) {Q X : Set N} (hQ : Q ∈ M.sets) (hX : X ∈ M.sets) (n : N) :
    Output M Q X n ∈ M.sets := by
  apply rca_comp_delta0 M h
  dsimp only [Output, Mark]
  have tf := term_fst M
  have ts := term_snd M
  have tl : Term M (fun z => M.snd (M.fst z)) := Term.snd tf
  have tab : Term M (fun z => M.fst (M.snd (M.snd (M.fst z)))) := Term.fst (Term.snd tl)
  have tm : Term M (fun z => M.pair (M.fst (M.fst z)) (M.fst (M.snd (M.fst z)))) :=
    Term.pair (Term.fst tf) (Term.fst tl)
  have ta : Term M (fun z => M.fst (M.fst (M.snd (M.snd (M.fst z))))) := Term.fst tab
  have tb : Term M (fun z => M.snd (M.fst (M.snd (M.snd (M.fst z))))) := Term.snd tab
  have tB : Term M (fun z => M.snd (M.snd (M.snd (M.fst z)))) := Term.snd (Term.snd tl)
  have tu : Term M (fun z => M.fst (M.snd z)) := Term.fst ts
  have tv : Term M (fun z => M.snd (M.snd z)) := Term.snd ts
  refine Delta0.disj (Delta0.neg (delta0_goodBound M hQ hX n tm ta tb tB)) ?_
  refine Delta0.disj (Delta0.mem hX (Term.pair tm (Term.pair tu tv))) ?_
  exact Delta0.disj (Delta0.eq tv ta) (Delta0.eq tu tb)

lemma sigma1_bmiss {Q X x : Set N} (hQ : Q ∈ M.sets) (hX : X ∈ M.sets) (hx : x ∈ M.sets) (n : N) :
    Sigma1 M (BMiss M Q X x n) := by
  refine ⟨fun m B => ∀ t, t ≤ m → t < m → M.fst t ≤ n →
    ∃ c, c ≤ B ∧ ∃ d, d ≤ B ∧ ∃ s, s ≤ B ∧
      M.pair t (M.pair c d) ∈ X ∧ c ∈ x ∧ s ∉ x ∧ Below M Q s d, ?_, fun _ => Iff.rfl⟩
  dsimp only [Below]
  have tf := term_fst M
  have ts := term_snd M
  refine Delta0.ball tf ?_
  refine Delta0.imp (Delta0.lt ts (Term.fst tf)) ?_
  refine Delta0.imp (Delta0.le (Term.fst ts) (Term.const n)) ?_
  refine Delta0.bex (Term.snd tf) ?_
  refine Delta0.bex (Term.snd (Term.fst tf)) ?_
  refine Delta0.bex (Term.snd (Term.fst (Term.fst tf))) ?_
  refine Delta0.conj (Delta0.mem hX (Term.pair
    (Term.snd (Term.fst (Term.fst tf)))
    (Term.pair (Term.snd (Term.fst tf)) (Term.snd tf)))) ?_
  refine Delta0.conj (Delta0.mem hx (Term.snd (Term.fst tf))) ?_
  refine Delta0.conj (Delta0.neg (Delta0.mem hx ts)) ?_
  exact Delta0.mem hQ (Term.pair ts (Term.snd tf))

lemma sigma1_readyBound {Q X x : Set N} (hQ : Q ∈ M.sets) (hX : X ∈ M.sets) (hx : x ∈ M.sets)
    (n r : N) : Sigma1 M (ReadyBound M Q X x n r) := by
  refine ⟨fun m w => m ≤ r →
    M.fst w ∈ x ∧
    (∃ s, s ≤ M.snd (M.snd w) ∧ s ∉ x ∧ Below M Q s (M.fst (M.snd w))) ∧
    GoodBound M Q X n m (M.fst w) (M.fst (M.snd w)) (M.snd (M.snd w)), ?_, fun _ => Iff.rfl⟩
  have tf := term_fst M
  have ts := term_snd M
  refine Delta0.imp (Delta0.le tf (Term.const r)) ?_
  refine Delta0.conj (Delta0.mem hx (Term.fst ts)) ?_
  refine Delta0.conj ?_ ?_
  · refine Delta0.bex (Term.snd (Term.snd ts)) ?_
    refine Delta0.conj (Delta0.neg (Delta0.mem hx ts)) ?_
    exact Delta0.mem hQ (Term.pair ts (Term.fst (Term.snd (Term.snd tf))))
  · exact delta0_goodBound M hQ hX n tf (Term.fst ts)
      (Term.fst (Term.snd ts)) (Term.snd (Term.snd ts))

lemma least_hit (h : RCA₀ M) {Q X x : Set N} (hQ : Q ∈ M.sets) (hX : X ∈ M.sets)
    (hx : x ∈ M.sets) {n : N} (hex : ∃ m, Hit M Q X x n m) :
    ∃ r, Hit M Q X x n r ∧ ∀ t, t < r → ¬ Hit M Q X x n t := by
  by_contra hno
  push Not at hno
  have hall : ∀ m, BMiss M Q X x n m := by
    apply h.induction (sigma1_bmiss M hQ hX hx n)
    · exact ⟨M.zero, fun t _ ht => (not_lt_of_ge (h.bottom t) ht).elim⟩
    · intro m ⟨B, hB⟩
      have prev : ∀ t, t < m → ¬ Hit M Q X x n t := by
        intro t ht ⟨htn, hcl⟩
        obtain ⟨c, _, d, _, s, _, hcd, hc, hs, hsd⟩ := hB t ht.le ht htn
        exact hcl c d hcd hc ⟨s, hs, hsd⟩
      have hnm : ¬ Hit M Q X x n m := by
        intro hm
        obtain ⟨t, ht, hth⟩ := hno m hm
        exact prev t ht hth
      by_cases hmn : M.fst m ≤ n
      · have hnc : ¬ ClosedAt M Q X m x := fun hc => hnm ⟨hmn, hc⟩
        unfold ClosedAt Above at hnc
        push Not at hnc
        obtain ⟨c, d, hcd, hc, s, hs, hsd⟩ := hnc
        refine ⟨max B (max c (max d s)), fun t _ ht htn => ?_⟩
        rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
        · exact ⟨c, le_trans (le_max_left _ _) (le_max_right _ _),
            d, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
            s, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
            hcd, hc, hs, hsd⟩
        · obtain ⟨c', hc', d', hd', s', hs', h1, h2, h3, h4⟩ := hB t htm.le htm htn
          exact ⟨c', le_trans hc' (le_max_left _ _),
            d', le_trans hd' (le_max_left _ _),
            s', le_trans hs' (le_max_left _ _), h1, h2, h3, h4⟩
      · refine ⟨B, fun t _ ht htn => ?_⟩
        rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
        · exact (hmn htn).elim
        · exact hB t htm.le htm htn
  obtain ⟨m, hm⟩ := hex
  obtain ⟨B, hB⟩ := hall (M.succ m)
  obtain ⟨c, _, d, _, s, _, hcd, hc, hs, hsd⟩ :=
    hB m ((h.step m m).mpr le_rfl).le ((h.step m m).mpr le_rfl) hm.1
  exact hm.2 c d hcd hc ⟨s, hs, hsd⟩

omit [LinearOrder N] in
lemma bounds {Q x : Set N} (hq : RationalOrder M Q) (hx : RealCut M Q x) :
    ∃ a b, a ∈ x ∧ Above M Q x b := by
  obtain ⟨a, ha⟩ := hx.2.1
  obtain ⟨t, ht⟩ := hx.2.2.1
  obtain ⟨_, b, _, hb⟩ := hq.2.2.2.2.2 t
  exact ⟨a, b, ha, t, ht, hb⟩

omit [LinearOrder N] in
lemma shrink {Q x : Set N} (hq : RationalOrder M Q) (hx : RealCut M Q x)
    {a b c d : N} (ha : a ∈ x) (hb : Above M Q x b)
    (hc : c ∈ x) (hd : Above M Q x d) :
    ∃ u v, u ∈ x ∧ Above M Q x v ∧ Below M Q a u ∧ Below M Q c u ∧
      Below M Q v b ∧ Below M Q v d := by
  have tr := hq.2.2.1
  have tri := hq.2.2.2.1
  have up := hx.2.2.2.2
  have down : ∀ w, Above M Q x w → ∃ v, Above M Q x v ∧ Below M Q v w := by
    rintro w ⟨t, ht, tw⟩
    obtain ⟨v, tv, vw⟩ := hq.2.2.2.2.1 t w tw
    exact ⟨v, ⟨t, ht, tv⟩, vw⟩
  have h₁ : ∃ u ∈ x, Below M Q a u ∧ Below M Q c u := by
    rcases tri a c with ac | rfl | ca
    · obtain ⟨u, hu, cu⟩ := up c hc
      exact ⟨u, hu, tr _ _ _ ac cu, cu⟩
    · obtain ⟨u, hu, au⟩ := up a ha
      exact ⟨u, hu, au, au⟩
    · obtain ⟨u, hu, au⟩ := up a ha
      exact ⟨u, hu, au, tr _ _ _ ca au⟩
  obtain ⟨u, hu, au, cu⟩ := h₁
  rcases tri b d with bd | rfl | db
  · obtain ⟨v, hv, vb⟩ := down b hb
    exact ⟨u, v, hu, hv, au, cu, vb, tr _ _ _ vb bd⟩
  · obtain ⟨v, hv, vb⟩ := down b hb
    exact ⟨u, v, hu, hv, au, cu, vb, vb⟩
  · obtain ⟨v, hv, vd⟩ := down d hd
    exact ⟨u, v, hu, hv, au, cu, tr _ _ _ vd db, vd⟩

lemma prepare_bound (h : RCA₀ M) {Q X x : Set N} (hq : RationalOrder M Q) (hX : X ∈ M.sets)
    (hx : RealCut M Q x) {n r : N} (firstHit : ∀ t, t < r → ¬ Hit M Q X x n t) :
    ∃ a b B, a ∈ x ∧ Above M Q x b ∧ GoodBound M Q X n r a b B := by
  have hready : ReadyBound M Q X x n r r := by
    apply h.induction (sigma1_readyBound M hq.1 hX hx.1 n r)
    · obtain ⟨a, b, ha, s, hs, hsb⟩ := bounds M hq hx
      refine ⟨M.pair a (M.pair b s), fun _ => ?_⟩
      simp only [h.left, h.right]
      exact ⟨ha, ⟨s, le_rfl, hs, hsb⟩, fun t _ ht => (not_lt_of_ge (h.bottom t) ht).elim⟩
    · intro m ⟨w, hw⟩
      by_cases hmr : M.succ m ≤ r
      · have mr : m < r := lt_of_lt_of_le ((h.step m m).mpr le_rfl) hmr
        obtain ⟨ha, ⟨s, hsB, hs, hsb⟩, hg⟩ := hw mr.le
        by_cases hm : M.fst m ≤ n
        · have miss : ¬ ClosedAt M Q X m x := fun hm' => firstHit m mr ⟨hm, hm'⟩
          unfold ClosedAt at miss
          push Not at miss
          obtain ⟨c, d, hcd, hc, hd⟩ := miss
          obtain ⟨u, v, hu, ⟨s', hs', hs'v⟩, au, cu, vb, vd⟩ :=
            shrink M hq hx ha ⟨s, hs, hsb⟩ hc hd
          let B' := max (M.snd (M.snd w)) (max s' (max c d))
          refine ⟨M.pair u (M.pair v B'), fun _ => ?_⟩
          simp only [h.left, h.right]
          refine ⟨hu, ⟨s', le_trans (le_max_left _ _) (le_max_right _ _), hs', hs'v⟩, ?_⟩
          intro t _ ht htn
          rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
          · exact ⟨c, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
              d, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
              hcd, cu, vd⟩
          · obtain ⟨e, he, f, hf, hef, ea, bf⟩ := hg t htm.le htm htn
            exact ⟨e, le_trans he (le_max_left _ _), f, le_trans hf (le_max_left _ _),
              hef, hq.2.2.1 _ _ _ ea au, hq.2.2.1 _ _ _ vb bf⟩
        · refine ⟨w, fun _ => ⟨ha, ⟨s, hsB, hs, hsb⟩, fun t _ ht htn => ?_⟩⟩
          rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
          · exact (hm htn).elim
          · exact hg t htm.le htm htn
      · exact ⟨M.zero, fun hbad => (hmr hbad).elim⟩
  obtain ⟨w, hw⟩ := hready
  obtain ⟨ha, ⟨s, _, hs, hsb⟩, hg⟩ := hw le_rfl
  exact ⟨M.fst w, M.fst (M.snd w), M.snd (M.snd w), ha, ⟨s, hs, hsb⟩, hg⟩

lemma output_iff (h : RCA₀ M) {Q X x : Set N} {n : N} (i k a b B : N) :
    ClosedAt M Q (Output M Q X n) (M.pair i (M.pair k (M.pair (M.pair a b) B))) x ↔
      ∀ u v, Mark M Q X n (M.pair i k) a b B u v → u ∈ x → ¬ Above M Q x v := by
  simp only [ClosedAt, Output, Set.mem_ofPred_eq, h.left, h.right]

lemma survive (h : RCA₀ M) {Q X x : Set N} (hq : RationalOrder M Q) (hx : RealCut M Q x)
    {n i : N} (hy : SigmaAt M Q (Output M Q X n) i x) :
    ∃ k, ClosedAt M Q X (M.pair i k) x ∧ ∀ t, t < M.pair i k → ¬ Hit M Q X x n t := by
  obtain ⟨l, hl⟩ := hy
  rw [← h.unpack l, ← h.unpack (M.snd l), ← h.unpack (M.fst (M.snd l))] at hl
  have hs := (output_iff M h _ _ _ _ _).mp hl
  let a := M.fst (M.fst (M.snd l))
  let b := M.snd (M.fst (M.snd l))
  let B := M.snd (M.snd l)
  obtain ⟨u, v, hu, hv⟩ := bounds M hq hx
  have hg : GoodBound M Q X n (M.pair i (M.fst l)) a b B := by
    by_contra bad
    exact hs u v (.inl bad) hu hv
  have ha : ¬ Above M Q x a := hs u a (.inr (.inr (.inl rfl))) hu
  have hb : b ∉ x := fun hh => hs b v (.inr (.inr (.inr rfl))) hh hv
  refine ⟨M.fst l, fun c d he => hs c d (.inr (.inl he)), ?_⟩
  rintro t ht ⟨htn, htx⟩
  obtain ⟨c, _, d, _, he, ca, bd⟩ := hg t ht.le ht htn
  have hc : c ∈ x := by
    by_contra hcx
    exact ha ⟨c, hcx, ca⟩
  exact htx c d he hc ⟨b, hb, bd⟩

lemma coded (h : RCA₀ M) : CodedReduction M := by
  intro Q hq n X hX cover
  refine ⟨Output M Q X n, output_mem M h hq.1 hX n, ?_, ?_⟩
  · intro i _ x hx hy
    obtain ⟨k, hk, _⟩ := survive M h hq hx hy
    exact ⟨k, hk⟩
  · intro x hx
    obtain ⟨i, hin, k, hk⟩ := cover x hx
    have hex : ∃ m, Hit M Q X x n m := ⟨M.pair i k, by rwa [h.left], hk⟩
    obtain ⟨r, hr, minimal⟩ := least_hit M h hq.1 hX hx.1 hex
    obtain ⟨a, b, B, ha, hb, hg⟩ := prepare_bound M h hq hX hx minimal
    refine ⟨M.fst r, ⟨hr.1, M.pair (M.snd r) (M.pair (M.pair a b) B), ?_⟩, ?_⟩
    · apply (output_iff M h _ _ _ _ _).mpr
      rw [h.unpack]
      intro u v hm hu hv
      rcases hm with bad | he | rfl | rfl
      · exact bad hg
      · exact hr.2 u v he hu hv
      · obtain ⟨t, ht, htv⟩ := hv
        exact ht (hx.2.2.2.1 _ _ htv ha)
      · obtain ⟨t, ht, htu⟩ := hb
        exact ht (hx.2.2.2.1 _ _ htu hu)
    · rintro j ⟨hjn, hj⟩
      obtain ⟨l, hl, early⟩ := survive M h hq hx hj
      rcases lt_trichotomy (M.pair j l) r with hlt | heq | hgt
      · exact (minimal _ hlt ⟨by rwa [h.left], hl⟩).elim
      · rw [← heq, h.left]
      · exact (early r hgt hr).elim

end Part1

/-! Part 2: Uncoded F_sigma reduction in RCA_0 + (exists^2) + BOOT -/

section Part2

variable {N : Type} [LinearOrder N] (M : HigherArithmetic N)

def RealCutCore (Q y : Set N) : Prop :=
  (∃ a, a ∈ y) ∧ (∃ b, b ∉ y) ∧
  (∀ a b, Below M.toArithmetic Q a b → b ∈ y → a ∈ y) ∧
  (∀ a, a ∈ y → ∃ b, b ∈ y ∧ Below M.toArithmetic Q a b)

lemma famArith_realCutCore {Q : Set N} (hQ : Q ∈ M.sets) :
    FamArith M (fun (_ : N) y => RealCutCore M Q y) := by
  dsimp only [RealCutCore, Below]
  have tf := term_fst M.toArithmetic
  have ts := term_snd M.toArithmetic
  refine FamArith.conj ?_ (FamArith.conj ?_ (FamArith.conj ?_ ?_))
  · exact FamArith.exN (FamArith.memSelf ts)
  · exact FamArith.exN (FamArith.neg (FamArith.memSelf ts))
  · refine FamArith.allN (FamArith.allN ?_)
    exact FamArith.imp (FamArith.memParam hQ (Term.pair (Term.snd tf) ts))
      (FamArith.imp (FamArith.memSelf ts) (FamArith.memSelf (Term.snd tf)))
  · refine FamArith.allN (FamArith.imp (FamArith.memSelf ts) ?_)
    refine FamArith.exN (FamArith.conj (FamArith.memSelf ts) ?_)
    exact FamArith.memParam hQ (Term.pair (Term.snd tf) ts)

lemma famArith_above {Q : Set N} (hQ : Q ∈ M.sets) {fb : N → N} (hb : Term M.toArithmetic fb) :
    FamArith M (fun z y => Above M.toArithmetic Q y (fb z)) := by
  dsimp only [Above, Below]
  have tf := term_fst M.toArithmetic
  have ts := term_snd M.toArithmetic
  refine FamArith.exN (FamArith.conj (FamArith.neg (FamArith.memSelf ts)) ?_)
  exact FamArith.memParam hQ (Term.pair ts (term_comp M.toArithmetic hb tf))

lemma famArith_closedAt {Q Y : Set N} (hQ : Q ∈ M.sets) (hY : Y ∈ M.sets) :
    FamArith M (fun z y => ClosedAt M.toArithmetic Q Y z y) := by
  dsimp only [ClosedAt]
  have tf := term_fst M.toArithmetic
  have ts := term_snd M.toArithmetic
  refine FamArith.allN (FamArith.allN ?_)
  refine FamArith.imp
    (FamArith.memParam hY (Term.pair (Term.fst tf) (Term.pair (Term.snd tf) ts))) ?_
  refine FamArith.imp (FamArith.memSelf (Term.snd tf)) ?_
  exact FamArith.neg (famArith_above M hQ ts)

omit [LinearOrder N] in
lemma closedAt_isClosedCut {Q Y : Set N} (m : N) :
    IsClosedCut M Q {y | ClosedAt M.toArithmetic Q Y m y} := by
  intro x _ hx
  unfold ClosedAt at hx
  simp only [Set.mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨a, b, hab, ha, hb⟩ := hx
  exact ⟨a, b, ha, hb, fun y _ hay hby hy => hy a b hab hay hby⟩

lemma uncoded_boot (h : RCA₀_BOOT M) : UncodedReduction M := by
  intro Q hq n F hF hclosed hcover
  have tf := term_fst M.toArithmetic
  have ts := term_snd M.toArithmetic
  have hPbad : FamArith M (fun z y =>
      RealCutCore M Q y ∧
      M.fst (M.snd z) ∈ y ∧
      Above M.toArithmetic Q y (M.snd (M.snd z)) ∧
      y ∈ F (M.fst z)) := by
    refine FamArith.conj (famArith_realCutCore M hq.1) ?_
    refine FamArith.conj (FamArith.memSelf (Term.fst ts)) ?_
    refine FamArith.conj (famArith_above M hq.1 (Term.snd ts)) ?_
    exact FamArith.memFam hF tf
  let Fbad : N → Set (Set N) := fun z => {y |
    RealCutCore M Q y ∧
    M.fst (M.snd z) ∈ y ∧
    Above M.toArithmetic Q y (M.snd (M.snd z)) ∧
    y ∈ F (M.fst z)}
  have hFbad : Fbad ∈ M.families := h.famComp hPbad
  let Xbad : Set N := {z | ∃ y ∈ M.sets, y ∈ Fbad z}
  have hXbad : Xbad ∈ M.sets := h.boot Fbad hFbad
  let Xcode : Set N := {z | z ∉ Xbad}
  have hXcode : Xcode ∈ M.sets :=
    rca_comp_delta0 M.toArithmetic h.rca (Delta0.neg (Delta0.mem hXbad Term.var))
  have hiff : ∀ m, M.fst m ≤ n → ∀ x, RealCut M.toArithmetic Q x →
      (x ∈ F m ↔ ClosedAt M.toArithmetic Q Xcode m x) := by
    intro m hm x hx
    constructor
    · intro hxm a b hab hax hxb
      apply hab
      refine ⟨x, hx.1, ?_⟩
      show RealCutCore M Q x ∧ _
      simp only [h.rca.left, h.rca.right]
      exact ⟨hx.2, hax, hxb, hxm⟩
    · intro hcl
      by_contra hnx
      have hcm : IsClosedCut M Q (F m) := by
        rw [← h.rca.unpack m]
        exact hclosed (M.fst m) hm (M.snd m)
      obtain ⟨a, b, hax, hxb, havoid⟩ := hcm x hx hnx
      have hab : M.pair m (M.pair a b) ∈ Xcode := by
        rintro ⟨y, hyM, hycore, hay, hyb, hym⟩
        simp only [h.rca.left, h.rca.right] at hay hyb hym
        exact havoid y ⟨hyM, hycore⟩ hay hyb hym
      exact hcl a b hab hax hxb
  have hcovCode : ∀ x, RealCut M.toArithmetic Q x → ∃ i, i ≤ n ∧ SigmaAt M.toArithmetic Q Xcode i x := by
    intro x hx
    obtain ⟨i, hin, k, hxk⟩ := hcover x hx
    refine ⟨i, hin, k, (hiff (M.pair i k) (by rwa [h.rca.left]) x hx).mp hxk⟩
  obtain ⟨Ycode, hYcode, href, huniq⟩ := coded M.toArithmetic h.rca Q hq n Xcode hXcode hcovCode
  let G : N → Set (Set N) := fun z => {y | ClosedAt M.toArithmetic Q Ycode z y}
  refine ⟨G, h.famComp (famArith_closedAt M hq.1 hYcode), ?_, ?_, ?_⟩
  · intro i _ l
    exact closedAt_isClosedCut M (M.pair i l)
  · intro i hin x hx ⟨l, hl⟩
    obtain ⟨k, hk⟩ := href i hin x hx ⟨l, hl⟩
    exact ⟨k, (hiff (M.pair i k) (by rwa [h.rca.left]) x hx).mpr hk⟩
  · intro x hx
    exact huniq x hx

end Part2

end OMA.P_mo_515131_c3

theorem OMA.solution : type_of% @OMA.S_mo_515131_c3.main :=
  ⟨fun _ _ M h => OMA.P_mo_515131_c3.coded M h,
   fun _ _ M h => OMA.P_mo_515131_c3.uncoded_boot M h⟩
