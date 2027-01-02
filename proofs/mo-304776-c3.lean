import OMAStatements.S_mo_304776_c3

/-!
The block and walk correctness arguments and the bounds on stored counts
come from mo-304776-c2. The additional arguments bound the bit work of
the instrumented loops and show that their results give the bijections.
-/

namespace OMA.P_mo_304776_c3

open OMA.S_mo_304776_c3
variable {m l : ℕ}

/- 零宽块不占编号。正向引理需要顶点不重复，反向只需逐项扣除块宽。 -/
private theorem block_rank (w : Fin m → ℕ) {x : Fin m} {r : ℕ} (hr : r < w x)
    {xs : List (Fin m)} (hd : xs.Nodup) (hx : x ∈ xs) :
    offset w x xs + r < mass w xs ∧ locate w xs (offset w x xs + r) = some (x, r) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hx with he | hm
    · subst y
      rw [offset, if_pos rfl, zero_add, mass, locate, if_pos hr]
      exact ⟨by omega, rfl⟩
    · have hne : x ≠ y := by rintro rfl; exact hy hm
      obtain ⟨hb, hl⟩ := ih ht hm
      simp only [offset, if_neg hne, mass, locate, add_assoc]
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      exact hl

private theorem block_cover (w : Fin m → ℕ) (xs : List (Fin m)) (hd : xs.Nodup)
    (k : ℕ) (hk : k < mass w xs) :
    ∃ x r, x ∈ xs ∧ r < w x ∧ offset w x xs + r = k := by
  induction xs generalizing k with
  | nil => simp [mass] at hk
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hd
    rw [mass] at hk
    by_cases h : k < w y
    · exact ⟨y, k, List.mem_cons_self, h, by simp [offset]⟩
    obtain ⟨x, r, hm, hr, he⟩ := ih ht (k - w y) (by omega)
    have hne : x ≠ y := by rintro rfl; exact hy hm
    refine ⟨x, r, List.mem_cons_of_mem _ hm, hr, ?_⟩
    rw [offset, if_neg hne]
    omega

private theorem mass_bound (w : Fin m → ℕ) (B : ℕ) (h : ∀ x, w x ≤ B)
    (xs : List (Fin m)) : mass w xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass, List.length_cons, Nat.succ_mul, add_comm (xs.length * B)]
    exact Nat.add_le_add (h x) ih

private theorem entry_zero (G : Digraph m) (x z : Fin m) :
    entry (build G 0)[0] x z = if x = z then 1 else 0 := by
  simp [build, entry]

private theorem entry_next (G : Digraph m) (n : ℕ) (x z : Fin m) :
    entry (build G (n + 1))[n + 1] x z =
      mass (branch G (build G n)[n] x z) (List.finRange m) := by
  rw [build, Vector.getElem_push_eq]
  simp [step, entry]

private theorem mass_growth (w : Fin m → ℕ) (n : ℕ)
    (h : ∀ x, w x ≤ 2 ^ (m * n)) :
    mass w (List.finRange m) ≤ 2 ^ (m * (n + 1)) := by
  have hb := mass_bound w _ h (List.finRange m)
  rw [List.length_finRange] at hb
  rw [Nat.mul_succ, pow_add, mul_comm]
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))

private theorem entries_bound (G : Digraph m) (n : ℕ) (i : ℕ) (hi : i < n + 1)
    (x z : Fin m) : entry (build G n)[i] x z ≤ 2 ^ (m * i) := by
  induction n generalizing i x z with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [entry_zero]
    split <;> simp
  | succ n ih =>
    by_cases h : i < n + 1
    · rw [build, Vector.getElem_push_lt h]
      exact ih i h x z
    have : i = n + 1 := by omega
    subst i
    rw [entry_next]
    apply mass_growth
    intro y
    unfold branch
    split
    · exact ih n (by omega) y z
    · exact Nat.zero_le _

private theorem width_bound {a b : ℕ} (h : a ≤ 2 ^ b) : a.size ≤ b + 1 := by
  rw [Nat.size_le, pow_succ]
  have hp : 0 < 2 ^ b := by positivity
  omega

private theorem bits_bound (G : Digraph m) (n : ℕ) :
    tableBits G n ≤ (n + 1) * (m * (m * (m * n + 2))) := by
  calc
    tableBits G n ≤ ∑ _i : Fin (n + 1), ∑ _x : Fin m, ∑ _z : Fin m, (m * n + 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro z _
      have hw := width_bound (entries_bound G n i.val i.isLt x z)
      have hle := Nat.mul_le_mul_left m (Nat.le_of_lt_succ i.isLt)
      omega
    _ = _ := by simp

private theorem total_bound (G : Digraph m) (n : ℕ) :
    (total G n).size ≤ m * (n + 1) + 1 :=
  width_bound (mass_growth (starts (build G n)[n]) n fun x =>
    entries_bound G n n (by omega) x x)

private theorem ends_step (G : Digraph m) (z : Fin m) (n : ℕ) (p : Word m (n + 1)) :
    EndsAt G z (n + 1) p ↔ G (p 0) (Fin.tail p 0) = true ∧ EndsAt G z n (Fin.tail p) := by
  constructor
  · intro h
    exact ⟨h.2 0, h.1, fun i => h.2 i.succ⟩
  · rintro ⟨h, he, ha⟩
    refine ⟨he, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ j => exact ha j

/- 对游走长度归纳。一旦读到第一条边，余下的编号问题便落在前一层。 -/
private theorem path_rank (G : Digraph m) (z : Fin m) (n : ℕ) (p : Word m n)
    (hp : EndsAt G z n p) :
    rankTo G z n (build G n) p < entry (build G n)[n] (p 0) z ∧
    readTo G z n (build G n) (p 0) (rankTo G z n (build G n) p) = some p := by
  induction n with
  | zero =>
    have he : p 0 = z := hp.1
    rw [rankTo, entry_zero, if_pos he, readTo]
    refine ⟨Nat.zero_lt_one, congrArg some ?_⟩
    funext i
    exact congrArg p (Fin.ext (by omega))
  | succ n ih =>
    obtain ⟨ha, ht⟩ := (ends_step G z n p).mp hp
    obtain ⟨hb, hd⟩ := ih (Fin.tail p) ht
    have hw : rankTo G z n (build G n) (Fin.tail p) <
        branch G (build G n)[n] (p 0) z (Fin.tail p 0) := by
      rw [branch, if_pos ha]
      exact hb
    obtain ⟨hk, hl⟩ := block_rank _ hw (List.nodup_finRange m) (List.mem_finRange _)
    rw [entry_next, rankTo, readTo]
    simp only [build, Vector.getElem_push_lt (Nat.lt_succ_self n), Vector.pop_push]
    refine ⟨hk, ?_⟩
    rw [hl]
    simp only [Option.bind_some, hd, Option.map_some, Fin.cons_self_tail]

private theorem path_cover (G : Digraph m) (z : Fin m) (n : ℕ) (x : Fin m) (k : ℕ)
    (hk : k < entry (build G n)[n] x z) :
    ∃ p : Word m n, p 0 = x ∧ EndsAt G z n p ∧ rankTo G z n (build G n) p = k := by
  induction n generalizing x k with
  | zero =>
    rw [entry_zero] at hk
    split at hk
    · rename_i he
      exact ⟨fun _ => x, rfl, ⟨he, fun i => Fin.elim0 i⟩, by rw [rankTo]; omega⟩
    · omega
  | succ n ih =>
    rw [entry_next] at hk
    obtain ⟨y, r, _, hr, he⟩ := block_cover _ _ (List.nodup_finRange m) k hk
    rw [branch] at hr
    split at hr
    · rename_i ha
      obtain ⟨q, hq, hpath, hrank⟩ := ih y r hr
      refine ⟨Fin.cons (α := fun _ => Fin m) x q, Fin.cons_zero _ _, ?_, ?_⟩
      · rw [ends_step, Fin.cons_zero, Fin.tail_cons, hq]
        exact ⟨ha, hpath⟩
      · rw [rankTo, Fin.cons_zero, Fin.tail_cons, hq]
        simp only [build, Vector.getElem_push_lt (Nat.lt_succ_self n), Vector.pop_push, hrank]
        exact he
    · omega

private theorem cycle_rank (G : Digraph m) (n : ℕ) (p : Closed G n) :
    encode G n p.val < total G n ∧ decode G n (encode G n p.val) = some p.val := by
  obtain ⟨hb, hd⟩ := path_rank G (p.val 0) n p.val p.property
  have hw : rankTo G (p.val 0) n (build G n) p.val <
      starts (build G n)[n] (p.val 0) := hb
  obtain ⟨hk, hl⟩ := block_rank _ hw (List.nodup_finRange m) (List.mem_finRange _)
  refine ⟨hk, ?_⟩
  unfold decode encode
  dsimp only
  rw [hl]
  exact hd

private theorem cycle_cover (G : Digraph m) (n k : ℕ) (hk : k < total G n) :
    ∃ p : Closed G n, encode G n p.val = k := by
  unfold total at hk
  obtain ⟨x, r, _, hr, he⟩ := block_cover _ _ (List.nodup_finRange m) k hk
  obtain ⟨p, hp, hpath, hrank⟩ := path_cover G x n x r hr
  refine ⟨⟨p, by rw [hp]; exact hpath⟩, ?_⟩
  change encode G n p = k
  simp only [encode, hp, hrank]
  exact he

private theorem compact_graph (G : Digraph m) (n : ℕ) : Compact G n := by
  let f : Closed G n → Fin (total G n) := fun p =>
    ⟨encode G n p.val, (cycle_rank G n p).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      have hv : encode G n p.val = encode G n q.val := congrArg Fin.val he
      apply Subtype.ext
      apply Option.some.inj
      exact (cycle_rank G n p).2.symm.trans
        ((congrArg (decode G n) hv).trans (cycle_rank G n q).2)
    · intro k
      obtain ⟨p, hp⟩ := cycle_cover G n k.val k.isLt
      exact ⟨p, Fin.ext hp⟩
  exact ⟨bits_bound G n, total_bound G n, Equiv.ofBijective f hf,
    fun p => ⟨rfl, (cycle_rank G n p).2⟩⟩

/- 两个编号空间只要大小相同，保持自然数编号便给出了具体的互逆算法。 -/
private theorem match_graphs (G : Digraph m) (H : Digraph l) (n : ℕ)
    (hg : Compact G n) (hh : Compact H n)
    (hc : Nat.card (Closed G n) = Nat.card (Closed H n)) :
    ∃ e : Closed G n ≃ Closed H n,
      (∀ p, convertWalk G H n p.val = some (e p).val) ∧
      (∀ q, convertWalk H G n q.val = some (e.symm q).val) := by
  obtain ⟨f, hf⟩ := hg.2.2
  obtain ⟨g, hgo⟩ := hh.2.2
  have ht : total G n = total H n := by
    rwa [Nat.card_congr f, Nat.card_congr g, Nat.card_fin, Nat.card_fin] at hc
  let e := f.trans ((finCongr ht).trans g.symm)
  have equal_rank (p : Closed G n) : (g (e p)).val = (f p).val := by
    change (g (g.symm (finCongr ht (f p)))).val = _
    rw [g.apply_symm_apply]
    rfl
  refine ⟨e, ?_, ?_⟩
  · intro p
    rw [convertWalk, ← (hf p).1, ← equal_rank p]
    exact (hgo (e p)).2
  · intro q
    have he := equal_rank (e.symm q)
    rw [e.apply_symm_apply] at he
    rw [convertWalk, ← (hgo q).1, he]
    exact (hf (e.symm q)).2

private theorem arithmetic_le {a d b : ℕ} (ha : a ≤ 2 ^ b) (hd : d ≤ 2 ^ b) :
    arithmetic a d ≤ arithmeticBound b := by
  have ha' := width_bound ha
  have hd' := width_bound hd
  unfold arithmetic arithmeticBound
  omega

private theorem offset_le_mass (w : Fin m → ℕ) (x : Fin m) (xs : List (Fin m)) :
    offset w x xs ≤ mass w xs := by
  induction xs with
  | nil => simp [offset, mass]
  | cons y ys ih =>
    simp only [offset, mass]
    split <;> omega

private theorem massRun_value (c : ℕ) (w : Fin m → ℕ) (xs : List (Fin m)) :
    (massRun c w xs).1 = mass w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [massRun, mass, ih]

private theorem offsetRun_value (c : ℕ) (w : Fin m → ℕ) (x : Fin m)
    (xs : List (Fin m)) : (offsetRun c w x xs).1 = offset w x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [offsetRun, offset]
    split <;> simp_all only

private theorem locateRun_value (c : ℕ) (w : Fin m → ℕ) (xs : List (Fin m)) (r : ℕ) :
    (locateRun c w xs r).1 = locate w xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons y ys ih =>
    simp only [locateRun, locate]
    split <;> simp_all only

private theorem locate_residual (w : Fin m → ℕ) (xs : List (Fin m)) (r : ℕ)
    (y : Fin m) (s : ℕ) (h : locate w xs r = some (y, s)) : s ≤ r := by
  induction xs generalizing r with
  | nil => simp [locate] at h
  | cons x xs ih =>
    rw [locate] at h
    split at h
    · exact le_of_eq (congrArg Prod.snd (Option.some.inj h)).symm
    · exact (ih (r - w x) h).trans (Nat.sub_le _ _)

private theorem massRun_bound (c b : ℕ) (w : Fin m → ℕ) (xs : List (Fin m))
    (hm : mass w xs ≤ 2 ^ b) : (massRun c w xs).2 ≤ (xs.length + 1) * scanStep c b := by
  induction xs with
  | nil => simp [massRun, scanStep]
  | cons x xs ih =>
    rw [mass] at hm
    have ht : mass w xs ≤ 2 ^ b := by omega
    have hw : w x ≤ 2 ^ b := by omega
    have hs := ih ht
    have ha := arithmetic_le hw ht
    simp only [massRun, massRun_value, List.length_cons]
    rw [Nat.succ_mul (xs.length + 1) (scanStep c b)]
    unfold scanStep at *
    omega

private theorem offsetRun_bound (c b : ℕ) (w : Fin m → ℕ) (x : Fin m)
    (xs : List (Fin m)) (hm : mass w xs ≤ 2 ^ b) :
    (offsetRun c w x xs).2 ≤ (xs.length + 1) * scanStep c b := by
  induction xs with
  | nil => simp [offsetRun, scanStep]
  | cons y ys ih =>
    rw [mass] at hm
    have ht : mass w ys ≤ 2 ^ b := by omega
    have hw : w y ≤ 2 ^ b := by omega
    have hs := ih ht
    have ha := arithmetic_le hw ((offset_le_mass w x ys).trans ht)
    simp only [offsetRun, List.length_cons]
    rw [Nat.succ_mul (ys.length + 1) (scanStep c b)]
    split
    · unfold scanStep
      omega
    · rw [offsetRun_value]
      unfold scanStep at *
      omega

private theorem locateRun_bound (c b : ℕ) (w : Fin m → ℕ) (xs : List (Fin m))
    (r : ℕ) (hm : mass w xs ≤ 2 ^ b) (hr : r ≤ 2 ^ b) :
    (locateRun c w xs r).2 ≤ (xs.length + 1) * scanStep c b := by
  induction xs generalizing r with
  | nil => simp [locateRun, scanStep]
  | cons y ys ih =>
    rw [mass] at hm
    have ht : mass w ys ≤ 2 ^ b := by omega
    have hw : w y ≤ 2 ^ b := by omega
    have ha := arithmetic_le hr hw
    have hs := ih (r - w y) ht ((Nat.sub_le _ _).trans hr)
    simp only [locateRun, List.length_cons]
    rw [Nat.succ_mul (ys.length + 1) (scanStep c b)]
    split <;> unfold scanStep at * <;> omega

private theorem stepRun_value (G : Digraph m) (c : ℕ) (a : Layer m) :
    (stepRun G c a).1 = step G a := by
  apply Vector.ext
  intro x hx
  apply Vector.ext
  intro z hz
  simp [stepRun, step, massRun_value]

private theorem stepRun_bound (G : Digraph m) (c b : ℕ) (a : Layer m)
    (h : ∀ x z, mass (branch G a x z) (List.finRange m) ≤ 2 ^ b) :
    (stepRun G c a).2 ≤ c + m * m * ((m + 1) * scanStep c b) := by
  simp only [stepRun, Vector.getElem_ofFn]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _x : Fin m, ∑ _z : Fin m, ((m + 1) * scanStep c b) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro z _
      simpa only [List.length_finRange] using
        massRun_bound c b (branch G a x z) (List.finRange m) (h x z)
    _ = _ := by simp [Nat.mul_assoc]

private theorem buildRun_value (G : Digraph m) (c n : ℕ) :
    (buildRun G c n).1 = build G n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [buildRun, stepRun_value, ih, build]

private theorem branch_mass_bound (G : Digraph m) (k b : ℕ) (x z : Fin m)
    (hb : m * (k + 1) ≤ b) :
    mass (branch G (build G k)[k] x z) (List.finRange m) ≤ 2 ^ b := by
  rw [← entry_next]
  exact (entries_bound G (k + 1) (k + 1) (by omega) x z).trans (Nat.pow_le_pow_right (by decide) hb)

private theorem total_pow_bound (G : Digraph m) (n : ℕ) :
    total G n ≤ 2 ^ (m * (n + 1)) :=
  mass_growth (starts (build G n)[n]) n fun x => entries_bound G n n (by omega) x x

private theorem buildRun_bound (G : Digraph m) (c b n : ℕ) (hb : m * n ≤ b) :
    (buildRun G c n).2 ≤ (n + 1) * (c + m * m * ((m + 1) * scanStep c b)) := by
  induction n with
  | zero => simp [buildRun]
  | succ n ih =>
    have hprev : m * n ≤ b := (Nat.mul_le_mul_left m (by omega : n ≤ n + 1)).trans hb
    have ht := ih hprev
    have ha := stepRun_bound G c b (build G n)[n] fun x z =>
      branch_mass_bound G n b x z hb
    simp only [buildRun, buildRun_value]
    rw [Nat.succ_mul (n + 1) (c + m * m * ((m + 1) * scanStep c b))]
    omega

private theorem rankRun_value (G : Digraph m) (c : ℕ) (z : Fin m) (n : ℕ)
    (t : Table m n) (p : Word m n) :
    (rankRun G c z n t p).1 = rankTo G z n t p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rankRun, rankTo, offsetRun_value, ih]

private theorem readRun_value (G : Digraph m) (c : ℕ) (z : Fin m) (n : ℕ)
    (t : Table m n) (x : Fin m) (r : ℕ) :
    (readRun G c z n t x r).1 = readTo G z n t x r := by
  induction n generalizing x r with
  | zero => rfl
  | succ n ih =>
    simp only [readRun, readTo, locateRun_value]
    split <;> simp_all only [Option.bind_none, Option.bind_some]

private theorem rankRun_bound (G : Digraph m) (c b : ℕ) (z : Fin m) (n : ℕ)
    (hb : m * n ≤ b) (p : Word m n) (hp : EndsAt G z n p) :
    (rankRun G c z n (build G n) p).2 ≤
      (n + 1) * (c + (m + 1) * scanStep c b + arithmeticBound b) := by
  induction n with
  | zero =>
    simp only [rankRun, zero_add, one_mul]
    omega
  | succ n ih =>
    obtain ⟨_, htail⟩ := (ends_step G z n p).mp hp
    have hprev : m * n ≤ b := (Nat.mul_le_mul_left m (by omega : n ≤ n + 1)).trans hb
    have ht := ih hprev (Fin.tail p) htail
    let w := branch G (build G n)[n] (p 0) z
    have hm : mass w (List.finRange m) ≤ 2 ^ b := branch_mass_bound G n b (p 0) z hb
    have ho := offsetRun_bound c b w (Fin.tail p 0) (List.finRange m) hm
    rw [List.length_finRange] at ho
    have hoff := (offset_le_mass w (Fin.tail p 0) (List.finRange m)).trans hm
    have hentry := (entries_bound G n n (by omega) (Fin.tail p 0) z).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hprev)
    have hrank := (path_rank G z n (Fin.tail p) htail).1
    have ha := arithmetic_le hoff (Nat.le_of_lt hrank |>.trans hentry)
    simp only [rankRun, build, Vector.getElem_push_lt (Nat.lt_succ_self n),
      Vector.pop_push, offsetRun_value, rankRun_value]
    rw [Nat.succ_mul (n + 1) (c + (m + 1) * scanStep c b + arithmeticBound b)]
    change _ + (offsetRun c w (Fin.tail p 0) (List.finRange m)).2 + c +
      arithmetic (offset w (Fin.tail p 0) (List.finRange m))
        (rankTo G z n (build G n) (Fin.tail p)) ≤ _
    omega

private theorem readRun_bound (G : Digraph m) (c b : ℕ) (z : Fin m) (n : ℕ)
    (hb : m * n ≤ b) (x : Fin m) (r : ℕ) (hr : r ≤ 2 ^ b) :
    (readRun G c z n (build G n) x r).2 ≤
      (n + 1) * (c + (m + 1) * scanStep c b + arithmeticBound b) := by
  induction n generalizing x r with
  | zero =>
    simp only [readRun, zero_add, one_mul]
    omega
  | succ n ih =>
    have hprev : m * n ≤ b := (Nat.mul_le_mul_left m (by omega : n ≤ n + 1)).trans hb
    let w := branch G (build G n)[n] x z
    have hm : mass w (List.finRange m) ≤ 2 ^ b := branch_mass_bound G n b x z hb
    have hl := locateRun_bound c b w (List.finRange m) r hm hr
    rw [List.length_finRange] at hl
    simp only [readRun, build, Vector.getElem_push_lt (Nat.lt_succ_self n),
      Vector.pop_push, locateRun_value]
    rw [Nat.succ_mul (n + 1) (c + (m + 1) * scanStep c b + arithmeticBound b)]
    change (match locate w (List.finRange m) r with
      | none => (none, (locateRun c w (List.finRange m) r).2 + c)
      | some (y, s) =>
        let q := readRun G c z n (build G n) y s
        (q.1.map (Fin.cons (α := fun _ => Fin m) x),
          q.2 + (locateRun c w (List.finRange m) r).2 + c)).2 ≤ _
    split
    · omega
    · rename_i y s he
      have hs := (locate_residual w (List.finRange m) r y s he).trans hr
      have hq := ih hprev y s hs
      dsimp only
      omega

private theorem build_overhead_bound (G : Digraph m) (n : ℕ) :
    (buildRun G (overhead m n) n).2 ≤ buildBound m n := by
  have hb := Nat.mul_le_mul_left m (Nat.le_succ n)
  exact buildRun_bound G (overhead m n) (m * (n + 1)) n hb

private theorem countRun_value (G : Digraph m) (c n : ℕ) :
    (countRun G c n).1 = total G n := by
  simp only [countRun, buildRun_value, massRun_value, total]

private theorem encodeRun_value (G : Digraph m) (c n : ℕ) (p : Word m n) :
    (encodeRun G c n p).1 = encode G n p := by
  simp only [encodeRun, buildRun_value, offsetRun_value, rankRun_value, encode]

private theorem decodeRun_value (G : Digraph m) (c n r : ℕ) :
    (decodeRun G c n r).1 = decode G n r := by
  simp only [decodeRun, buildRun_value, locateRun_value, decode]
  split <;> simp_all only [Option.bind_none, Option.bind_some, readRun_value]

private theorem count_overhead_bound (G : Digraph m) (n : ℕ) :
    (countRun G (overhead m n) n).2 ≤ graphBound m n := by
  have ht := build_overhead_bound G n
  have ha := massRun_bound (overhead m n) (m * (n + 1)) (starts (build G n)[n])
    (List.finRange m) (total_pow_bound G n)
  rw [List.length_finRange] at ha
  change _ ≤ scanBound m n at ha
  simp only [countRun, buildRun_value, graphBound]
  rw [Nat.succ_mul (n + 1) (queryStep m n)]
  unfold queryStep
  omega

private theorem encode_overhead_bound (G : Digraph m) (n : ℕ) (p : Closed G n) :
    (encodeRun G (overhead m n) n p.val).2 ≤ graphBound m n := by
  let w := starts (build G n)[n]
  have hm : mass w (List.finRange m) ≤ 2 ^ (m * (n + 1)) := total_pow_bound G n
  have ht := build_overhead_bound G n
  have ho := offsetRun_bound (overhead m n) (m * (n + 1)) w (p.val 0) (List.finRange m) hm
  rw [List.length_finRange] at ho
  change _ ≤ scanBound m n at ho
  have hb := Nat.mul_le_mul_left m (Nat.le_succ n)
  have hr := rankRun_bound G (overhead m n) (m * (n + 1)) (p.val 0) n hb p.val p.property
  change _ ≤ (n + 1) * queryStep m n at hr
  have htotal := total_pow_bound G n
  have hk := (cycle_rank G n p).1
  change offset w (p.val 0) (List.finRange m) + rankTo G (p.val 0) n (build G n) p.val <
    total G n at hk
  have ha : arithmetic (offset w (p.val 0) (List.finRange m))
      (rankTo G (p.val 0) n (build G n) p.val) ≤ arithmeticBound (m * (n + 1)) :=
    arithmetic_le (by omega) (by omega)
  simp only [encodeRun, buildRun_value, offsetRun_value, rankRun_value, graphBound]
  change _ + _ + (offsetRun (overhead m n) w (p.val 0) (List.finRange m)).2 +
    overhead m n + arithmetic (offset w (p.val 0) (List.finRange m))
      (rankTo G (p.val 0) n (build G n) p.val) ≤ _
  rw [Nat.succ_mul (n + 1) (queryStep m n)]
  unfold queryStep at *
  omega

private theorem decode_overhead_bound (G : Digraph m) (n r : ℕ) (hr : r < total G n) :
    (decodeRun G (overhead m n) n r).2 ≤ graphBound m n := by
  let w := starts (build G n)[n]
  have hm : mass w (List.finRange m) ≤ 2 ^ (m * (n + 1)) := total_pow_bound G n
  have hR := (Nat.le_of_lt hr).trans (total_pow_bound G n)
  have ht := build_overhead_bound G n
  have hl := locateRun_bound (overhead m n) (m * (n + 1)) w (List.finRange m) r hm hR
  rw [List.length_finRange] at hl
  change _ ≤ scanBound m n at hl
  have hb := Nat.mul_le_mul_left m (Nat.le_succ n)
  simp only [decodeRun, buildRun_value, locateRun_value, graphBound]
  rw [Nat.succ_mul (n + 1) (queryStep m n)]
  change (match locate w (List.finRange m) r with
    | none => (none, (buildRun G (overhead m n) n).2 +
        (locateRun (overhead m n) w (List.finRange m) r).2 + overhead m n)
    | some (x, s) =>
      let q := readRun G (overhead m n) x n (build G n) x s
      (q.1, (buildRun G (overhead m n) n).2 + q.2 +
        (locateRun (overhead m n) w (List.finRange m) r).2 + overhead m n)).2 ≤ _
  split
  · unfold queryStep
    omega
  · rename_i x s he
    have hs := (locate_residual w (List.finRange m) r x s he).trans hR
    have hq := readRun_bound G (overhead m n) (m * (n + 1)) x n hb x s hs
    change _ ≤ (n + 1) * queryStep m n at hq
    dsimp only
    unfold queryStep at *
    omega

private theorem efficient_graph (G : Digraph m) (n : ℕ) : Efficient G n :=
  ⟨buildRun_value G _ n, build_overhead_bound G n, countRun_value G _ n,
    count_overhead_bound G n, fun p => ⟨encodeRun_value G _ n p.val,
      encode_overhead_bound G n p⟩, fun r hr =>
        ⟨decodeRun_value G _ n r, decode_overhead_bound G n r hr⟩⟩

private theorem compare_iff (G : Digraph m) (H : Digraph l) (n : ℕ) :
    (compareRun G H n).1 = true ↔ total G n = total H n := by
  simp [compareRun, countRun_value]

private theorem compare_bound (G : Digraph m) (H : Digraph l) (n : ℕ) :
    (compareRun G H n).2 ≤ pairBound m l n := by
  have hG := count_overhead_bound G n
  have hH := count_overhead_bound H n
  have hm : m * (n + 1) ≤ (m + l) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hl : l * (n + 1) ≤ (m + l) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have ha := arithmetic_le
    ((total_pow_bound G n).trans (Nat.pow_le_pow_right (by decide) hm))
    ((total_pow_bound H n).trans (Nat.pow_le_pow_right (by decide) hl))
  simp only [compareRun, countRun_value, pairBound]
  omega

private theorem convert_spec (G : Digraph m) (H : Digraph l) (n : ℕ)
    (h : total G n = total H n) (p : Closed G n) :
    (convertRun G H n p.val).1 = convertWalk G H n p.val ∧
    (convertRun G H n p.val).2 ≤ pairBound m l n := by
  have hr := (cycle_rank G n p).1
  rw [h] at hr
  have hG := encode_overhead_bound G n p
  have hH := decode_overhead_bound H n _ hr
  constructor
  · simp only [convertRun, encodeRun_value, decodeRun_value, convertWalk]
  · simp only [convertRun, encodeRun_value, pairBound]
    omega

theorem solve : type_of% @OMA.S_mo_304776_c3.main := by
  intro m l G H n _
  have hg := compact_graph G n
  have hh := compact_graph H n
  obtain ⟨f, _⟩ := hg.2.2
  obtain ⟨g, _⟩ := hh.2.2
  have hc : Nat.card (Closed G n) = Nat.card (Closed H n) ↔ total G n = total H n := by
    rw [Nat.card_congr f, Nat.card_congr g, Nat.card_fin, Nat.card_fin]
  refine ⟨hg, hh, efficient_graph G n, efficient_graph H n,
    (compare_iff G H n).trans hc.symm, compare_bound G H n, ?_⟩
  intro he
  have h := (compare_iff G H n).mp he
  obtain ⟨e, hf, hr⟩ := match_graphs G H n hg hh (hc.mpr h)
  refine ⟨e, ?_, ?_⟩
  · intro p
    obtain ⟨hval, htime⟩ := convert_spec G H n h p
    exact ⟨hval.trans (hf p), htime⟩
  · intro q
    obtain ⟨hval, htime⟩ := convert_spec H G n h.symm q
    exact ⟨hval.trans (hr q), htime⟩

end OMA.P_mo_304776_c3

theorem OMA.solution : type_of% @OMA.S_mo_304776_c3.main :=
  OMA.P_mo_304776_c3.solve
