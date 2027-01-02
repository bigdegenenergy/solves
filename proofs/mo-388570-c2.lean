import OMAStatements.S_mo_388570_c2

open OMA.S_mo_388570_c2

namespace Reduction

variable {V W A : Type}

def enc : List V → List (V ⊕ V)
  | [] => []
  | v :: l => .inl v :: .inr v :: enc l

def out : Option V → Option (V ⊕ V) := Option.map Sum.inr

theorem decode_enc (l : List V) : decode (enc l) = l := by
  induction l <;> simp_all [enc, decode]

theorem enc_mem (x : V ⊕ V) (l : List V) :
    x ∈ enc l ↔ (Sum.elim id id x) ∈ l := by
  induction l <;> cases x <;> simp_all [enc, eq_comm]

theorem enc_nd (l : List V) : (enc l).Nodup ↔ l.Nodup := by
  induction l <;> simp_all [enc, enc_mem]

theorem enc_walk [DecidableEq V] [Zero W] (G : Net V W) (a : Option V) (l : List V) :
    Walks (splitNet G).link (out a) (enc l) ↔ Walks G.link a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih =>
    cases a <;> simp [enc, Walks, splitNet, splitTable, out, ← ih (some v)]

theorem enc_weight [AddZeroClass W] (G : Net V W) (a : Option V) (l : List V) :
    weight (splitTable G.cost 0 (fun _ _ => 0)) (out a) (enc l) =
      weight G.cost a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih =>
    cases a <;> simp [enc, weight, splitTable, out, ← ih (some v)]

theorem walk_shape [DecidableEq V] [Zero W] (G : Net V W) (p : List (V ⊕ V))
    (a : Option V) (h : Walks (splitNet G).link (out a) p) : ∃ l, p = enc l := by
  cases p with
  | nil => exact ⟨[], rfl⟩
  | cons x p =>
    cases x with
    | inr v => cases a <;> simp [out, Walks, splitNet, splitTable] at h
    | inl v =>
      have hv : Walks (splitNet G).link (some (.inl v)) p := h.2
      cases p with
      | nil => simp [Walks, splitNet, splitTable] at hv
      | cons y p =>
        cases y with
        | inl w => simp [Walks, splitNet, splitTable] at hv
        | inr w =>
          have e : v = w := by simpa [Walks, splitNet, splitTable] using hv.1
          subst w
          obtain ⟨l, rfl⟩ := walk_shape G p (some v) hv.2
          exact ⟨v :: l, rfl⟩
termination_by p.length

theorem bridge_mem (v : V) (l : List V) (a : Option V) (h : v ∈ l) :
    (some (.inl v), some (.inr v)) ∈ arcs (out a) (enc l) := by
  induction l generalizing a with
  | nil => simp at h
  | cons w l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [enc, arcs]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih (some w) h))

theorem arc_endpoints (l : List V) (a x y : Option V) (h : (x,y) ∈ arcs a l) :
    (∀ v, x = some v → a = some v ∨ v ∈ l) ∧
    (∀ v, y = some v → v ∈ l) := by
  induction l generalizing a with
  | nil => simp [arcs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons v l ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨fun _ e => Or.inl e, fun _ e => List.mem_cons.mpr (Or.inl (Option.some.inj e).symm)⟩
    · obtain ⟨hx, hy⟩ := ih (some v) h
      constructor
      · intro w hw
        rcases hx w hw with e | e
        · exact Or.inr (List.mem_cons.mpr (Or.inl (by simpa using e.symm)))
        · exact Or.inr (List.mem_cons_of_mem _ e)
      · exact fun w hw => List.mem_cons_of_mem _ (hy w hw)

theorem direct_arc (l : List V) (a : Option V) :
    (none, none) ∈ arcs a l ↔ a = none ∧ l = [] := by
  induction l generalizing a <;> simp_all [arcs, eq_comm]

theorem pair_iff [DecidableEq V] [Zero W] (G : Net V W) (p q : List V) :
    ArcPair (splitNet G) (enc p, enc q) ↔ NodePair G (p,q) := by
  change (Walks _ (out none) _ ∧ Walks _ (out none) _ ∧ _ ∧ _) ∧ _ ↔ _
  simp only [enc_walk, enc_nd, NodePair, SimplePair]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    refine ⟨fun v hp hq => h (bridge_mem v p none hp) (bridge_mem v q none hq), ?_⟩
    by_contra he
    push_neg at he
    rcases he with ⟨rfl, rfl⟩
    exact h (a := (none, none)) (by simp [enc, arcs]) (by simp [enc, arcs])
  · rintro ⟨h, hn⟩ ⟨x,y⟩ hp hq
    have ep := arc_endpoints (enc p) none x y hp
    have eq := arc_endpoints (enc q) none x y hq
    cases x with
    | some v =>
      exact h (by simpa [enc_mem] using ep.1 v rfl) (by simpa [enc_mem] using eq.1 v rfl)
    | none =>
      cases y with
      | some v => exact h (enc_mem v p |>.mp (ep.2 v rfl)) (enc_mem v q |>.mp (eq.2 v rfl))
      | none =>
        have hp' : p = [] := by cases p <;> simpa [enc] using (direct_arc _ _ |>.mp hp).2
        have hq' : q = [] := by cases q <;> simpa [enc] using (direct_arc _ _ |>.mp hq).2
        exact hn.elim (fun e => e hp') (fun e => e hq')

theorem sum_enc [DecidableEq V] [AddZeroClass W] (G : Net V W) (p q : List V) :
    total (splitNet G) (enc p, enc q) = total G (p,q) := by
  unfold total
  exact congrArg₂ (· + ·) (enc_weight G none p) (enc_weight G none q)

theorem approximation (V W : Type) [Fintype V] [DecidableEq V] [AddCommMonoid W]
    [LinearOrder W] [IsOrderedAddMonoid W] [CanonicallyOrderedAdd W]
    (s : Net (V ⊕ V) W → Option (Routes (V ⊕ V)))
    (hs : ∀ H, Solves (ArcPair H) (total H) id (s H)) (G : Net V W) :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
      Solves (NodePair G) (peak G) (fun b => b + b) (approx s G) := by
  refine ⟨by rw [Fintype.card_sum, two_mul], ?_⟩
  have hs' := hs (splitNet G)
  unfold approx
  cases e : s (splitNet G) with
  | none =>
    rw [e] at hs'
    intro ⟨⟨p,q⟩, h⟩
    exact hs' ⟨_, (pair_iff G p q).mpr h⟩
  | some r =>
    rw [e] at hs'
    obtain ⟨⟨hp,hq,_,_⟩, _⟩ := hs'.1
    rcases r with ⟨p,q⟩
    obtain ⟨p', rfl⟩ := walk_shape G p none hp
    obtain ⟨q', rfl⟩ := walk_shape G q none hq
    simp only [Option.map_some, decode_enc, Solves]
    refine ⟨(pair_iff G p' q').mp hs'.1, ?_⟩
    rintro ⟨a,b⟩ hab
    have hh := hs'.2 _ ((pair_iff G a b).mpr hab)
    change total (splitNet G) (enc p', enc q') ≤ total (splitNet G) (enc a, enc b) at hh
    rw [sum_enc, sum_enc] at hh
    exact le_trans (max_le (self_le_add_right _ _) (self_le_add_left _ _))
      (le_trans hh (add_le_add (le_max_left _ _) (le_max_right _ _)))

theorem threshold_delay (G : Net V ℕ) (T : ℕ) :
    Threshold G T ↔ ∃ r, Limited (asDelay G) T r := by
  simp only [Threshold, Limited, peak, max_le_iff]
  rfl

def liftV (a : Option V) : Option (V ⊕ Bool) := a.map Sum.inl

def liftP (l : List V) : List (V ⊕ Bool) := l.map Sum.inl

theorem lift_walk [Fintype V] (G : Net V ℕ) (k : ℕ) (a : Option V) (l : List V) :
    Walks (gapNet G k).link (liftV a) (liftP l) ↔ Walks G.link a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih =>
    cases a <;> simp [liftP, liftV, Walks, gapNet, extendTable, old, ← ih (some v)]

theorem lift_weight (f : Table V ℕ) (extra : ℕ) (a : Option V) (l : List V) :
    weight (extendTable f extra) (liftV a) (liftP l) = weight f a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih =>
    cases a <;> simp [liftP, liftV, weight, extendTable, old, ← ih (some v)]

theorem ones_weight (a : Option V) (l : List V) :
    weight (fun _ _ => (1 : ℕ)) a l = l.length + 1 := by
  induction l generalizing a <;> simp_all [weight, Nat.add_comm, Nat.add_left_comm]

theorem lift_pair [Fintype V] (G : Net V ℕ) (k : ℕ) (p q : List V) :
    NodePair (gapNet G k) (liftP p, liftP q) ↔ NodePair G (p,q) := by
  have wp (l : List V) :
      Walks (gapNet G k).link none (l.map (Sum.inl : V → V ⊕ Bool)) ↔ Walks G.link none l :=
    lift_walk G k none l
  unfold NodePair SimplePair
  dsimp only [Prod.fst, Prod.snd, liftP]
  rw [wp, wp]
  simp only [List.nodup_map_iff Sum.inl_injective, List.map_eq_nil_iff]
  refine and_congr_right fun _ => and_congr ?_ (by cases p <;> cases q <;> simp)
  constructor
  · intro h v hp hq
    exact h (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
  · intro h x hp hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hq
    exact h hv (Sum.inl.inj e ▸ hw)

theorem cost_arc [Fintype V] (G : Net V ℕ) (k : ℕ) (a : Option (V ⊕ Bool))
    (l : List (V ⊕ Bool)) (v : Bool) (h : Sum.inr v ∈ l) :
    k * budget V + 1 ≤ weight (gapNet G k).cost a l := by
  induction l generalizing a with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · cases a with
      | none => simp [weight, gapNet, extendTable, old]
      | some a => cases a <;> simp [weight, gapNet, extendTable, old]
    · exact le_trans (ih (some x) h) (Nat.le_add_left _ _)

theorem exists_lift (l : List (V ⊕ Bool)) (h : ∀ v : Bool, Sum.inr v ∉ l) :
    ∃ p, l = liftP p := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨p, rfl⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases x with
    | inl v => exact ⟨v :: p, rfl⟩
    | inr v => exact (h v (by simp)).elim

theorem gap_sym [Fintype V] (G : Net V ℕ) (k : ℕ) (h : Undirected G) :
    Undirected (gapNet G k) := by
  obtain ⟨hl,hc,hd⟩ := h
  unfold SymmetricTable at hl hc
  refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> cases x <;> cases y <;>
    simp [gapNet, extendTable, old, hl, hc]

theorem gap_feasible [Fintype V] (G : Net V ℕ) (k T : ℕ) :
    ∃ r, Limited (gapNet G k) T r := by
  refine ⟨([Sum.inr false], [Sum.inr true]), ?_⟩
  simp [Limited, NodePair, SimplePair, Walks, weight, gapNet, extendTable, old, List.disjoint_left]

theorem gap_forward [Fintype V] (G : Net V ℕ) (k T : ℕ) (o : Objective)
    (h : Threshold G T) :
    ∃ r, Limited (gapNet G k) T r ∧ value o (gapNet G k) r ≤ budget V := by
  obtain ⟨⟨p,q⟩, hp, hq⟩ := h
  have hq' := max_le_iff.mp hq
  refine ⟨(liftP p, liftP q), ⟨(lift_pair G k p q).mpr hp, ?_, ?_⟩, ?_⟩
  · exact (lift_weight G.cost 0 none p).trans_le hq'.1
  · exact (lift_weight G.cost 0 none q).trans_le hq'.2
  have hpLen : p.length ≤ Fintype.card V := hp.1.2.2.1.length_le_card
  have hqLen : q.length ≤ Fintype.card V := hp.1.2.2.2.length_le_card
  have wc (l : List V) : weight (gapNet G k).cost none (liftP l) = l.length + 1 :=
    (lift_weight (fun _ _ => 1) _ none l).trans (ones_weight none l)
  cases o <;> simp only [value, total, peak, wc, budget, max_le_iff] <;> omega

theorem gap_reverse [Fintype V] (G : Net V ℕ) (k T : ℕ) (o : Objective)
    (r : Routes (V ⊕ Bool)) (hr : Limited (gapNet G k) T r)
    (hc : value o (gapNet G k) r ≤ k * budget V) : Threshold G T := by
  rcases r with ⟨p,q⟩
  have bounds : weight (gapNet G k).cost none p ≤ k * budget V ∧
      weight (gapNet G k).cost none q ≤ k * budget V := by
    cases o <;> simp only [value, total, peak, max_le_iff] at hc
    · omega
    · exact hc
  obtain ⟨p', rfl⟩ := exists_lift p (fun v hv => by have := cost_arc G k none p v hv; omega)
  obtain ⟨q', rfl⟩ := exists_lift q (fun v hv => by have := cost_arc G k none q v hv; omega)
  refine ⟨(p',q'), (lift_pair G k p' q').mp hr.1, max_le ?_ ?_⟩
  · exact (lift_weight G.cost 0 none p').symm.trans_le hr.2.1
  · exact (lift_weight G.cost 0 none q').symm.trans_le hr.2.2

end Reduction

open Reduction

theorem OMA.solution : type_of% @OMA.S_mo_388570_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intros V W _ _ _ _ _ _ s hs G _
    exact approximation V W s hs G
  · intro V _ G h
    refine ⟨⟨h.1, h.2.1, h.2.1⟩, fun T => ⟨threshold_delay G T, ?_⟩⟩
    intro o b out h
    cases out with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun ht => h ((threshold_delay G T).mp ht)
    | some r =>
      simp only [Option.isSome_some, true_iff]
      exact (threshold_delay G T).mpr ⟨r, h.1⟩
  · intro V _ G h T k hk
    have hsym := gap_sym G k h
    have hfeas := gap_feasible G k T
    have hb : budget V ≤ k * budget V := by simpa using Nat.mul_le_mul_right (budget V) hk
    refine ⟨by simp [Fintype.card_sum], hsym, hfeas, fun o => ⟨?_, ?_, ?_⟩⟩
    · exact ⟨gap_forward G k T o, fun ⟨r, hr, hc⟩ => gap_reverse G k T o r hr (hc.trans hb)⟩
    · exact ⟨fun h => let ⟨r, hr, hc⟩ := gap_forward G k T o h; ⟨r, hr, hc.trans hb⟩,
        fun ⟨r, hr, hc⟩ => gap_reverse G k T o r hr hc⟩
    · intro alg halg
      have ha := halg _ T hsym hfeas
      simp only [decideThreshold, decide_eq_true_eq]
      refine ⟨gap_reverse G k T o _ ha.1, ?_⟩
      intro ht
      obtain ⟨r, hr, hc⟩ := gap_forward G k T o ht
      exact (ha.2 r hr).trans (Nat.mul_le_mul_left k hc)
