import OMAStatements.S_oeis_a339753_c2

open OMA.S_oeis_a339753_c2

namespace OMA.P_oeis_a339753_c2

theorem scan_append (a b : List Nat) (i k : Nat) :
    scan (a ++ b) i k = scan a i k ++ scan b (i+a.length) (k+a.sum) := by
  induction a generalizing i k with
  | nil => simp [scan]
  | cons m ms ih =>
    simp only [List.cons_append, scan, ih, List.length_cons, List.sum_cons]
    rw [show i + 1 + ms.length = i + (ms.length + 1) by omega,
        show k + m + ms.sum = k + (m + ms.sum) by omega]
    split <;> rfl

def Lo (ms : List Nat) (L : Nat) : Prop := ∀ j ≤ ms.length, (ms.take j).sum ≤ j + L
def Hi (ms : List Nat) (H : Nat) : Prop := ∀ j ≤ ms.length, j ≤ (ms.take j).sum + H

theorem skip_lo (ms : List Nat) (i k : Nat)
    (h : ∀ j ≤ ms.length, 2 + k + (ms.take j).sum ≤ i + j) : scan ms i k = [] := by
  induction ms generalizing i k with
  | nil => rfl
  | cons m ms ih =>
    have h1 := h 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at h1
    have hn : ¬ (k < i ∧ i ≤ k + m) := by omega
    simp only [scan, if_neg hn]
    apply ih
    intro j hj
    have := h (j+1) (by simpa using hj)
    simp only [List.take_succ_cons, List.sum_cons] at this
    omega

theorem skip_hi (ms : List Nat) (i k : Nat)
    (h : ∀ j ≤ ms.length, i + j ≤ k + (ms.take j).sum) : scan ms i k = [] := by
  induction ms generalizing i k with
  | nil => rfl
  | cons m ms ih =>
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil] at h0
    have hn : ¬ (k < i ∧ i ≤ k + m) := by omega
    simp only [scan, if_neg hn]
    apply ih
    intro j hj
    have := h (j+1) (by simpa using hj)
    simp only [List.take_succ_cons, List.sum_cons] at this
    omega

theorem sum_shift (ms : List Nat) (p : Nat) :
    (ms.map (p + ·)).sum = ms.sum + p * ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]; omega

theorem take_shift (ms : List Nat) (p j : Nat) (hj : j ≤ ms.length) :
    ((ms.map (p + ·)).take j).sum = (ms.take j).sum + p * j := by
  rw [← List.map_take, sum_shift, List.length_take, Nat.min_eq_left hj]

theorem take_le (ms : List Nat) (j : Nat) : (ms.take j).sum ≤ ms.sum := by
  conv_rhs => rw [← List.take_append_drop j ms, List.sum_append]
  omega

theorem lo_shift (ms : List Nat) (p : Nat) (hp : p ≠ 0) :
    Lo (ms.map (p + ·)) (ms.sum + p * ms.length - ms.length) := by
  intro j hj
  rw [List.length_map] at hj
  rw [take_shift _ _ _ hj]
  have h1 := take_le ms j
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have h2 := Nat.mul_le_mul_left q hj
  simp only [Nat.succ_mul]
  omega

theorem hi_shift (ms : List Nat) (p : Nat) (hp : p ≠ 0) : Hi (ms.map (p + ·)) 0 := by
  intro j hj
  rw [List.length_map] at hj
  rw [take_shift _ _ _ hj]
  have := Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hp)
  omega

theorem lo_append {a b : List Nat} {x y z : Nat} (ha : Lo a x) (hb : Lo b y)
    (h1 : x ≤ z) (h2 : a.sum + y ≤ a.length + z) : Lo (a ++ b) z := by
  intro j hj
  rw [List.length_append] at hj
  rcases Nat.le_total j a.length with h | h
  · rw [List.take_append_of_le_length h]
    have := ha j h
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.take_length_add_append, List.sum_append]
    have := hb t (by omega)
    omega

theorem hi_append {a b : List Nat} {x y z : Nat} (ha : Hi a x) (hb : Hi b y)
    (h1 : x ≤ z) (h2 : a.length + y ≤ a.sum + z) : Hi (a ++ b) z := by
  intro j hj
  rw [List.length_append] at hj
  rcases Nat.le_total j a.length with h | h
  · rw [List.take_append_of_le_length h]
    have := ha j h
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.take_length_add_append, List.sum_append]
    have := hb t (by omega)
    omega

structure Seg where
  n : Nat
  t : Nat
  lo : Nat
  hi : Nat
  hits : Nat → Nat → Nat → List Nat

def quiet (s : Seg) (p i k : Nat) : Bool :=
  match p with
  | 0 => Nat.ble (2 + k + s.lo) i || Nat.ble (i + s.hi) k
  | q+1 => Nat.ble (2 + k + (s.t + q * s.n)) i || Nat.ble i k

def Seg.run (s : Seg) (p i k : Nat) : List Nat :=
  match quiet s p i k with
  | true => []
  | false => s.hits p i k

def leaf : Seg := ⟨1, 0, 0, 1, fun p i k =>
  match Nat.ble (k+1) i && Nat.ble i (k+p) with
  | true => [i]
  | false => []⟩

def cat (a b : Seg) : Seg :=
  ⟨a.n + b.n, a.t + b.t, a.lo + ((a.t + b.lo - a.n) - a.lo),
    a.hi + ((a.n + b.hi - a.t) - a.hi),
    fun p i k => a.run p i k ++ b.run p (i + a.n) (k + (a.t + p * a.n))⟩

def pre (q : Nat) (a : Seg) : Seg :=
  match q with
  | 0 => a
  | r+1 => ⟨a.n, a.t + (r+1) * a.n, a.t + r * a.n, 0, fun p i k => a.hits (p + (r+1)) i k⟩

structure Valid (s : Seg) (ms : List Nat) : Prop where
  n : s.n = ms.length
  t : s.t = ms.sum
  lo : Lo ms s.lo
  hi : Hi ms s.hi
  hits : ∀ p i k, s.hits p i k = scan (ms.map (p + ·)) i k

theorem Valid.run {s ms} (h : Valid s ms) (p i k : Nat) :
    s.run p i k = scan (ms.map (p + ·)) i k := by
  unfold Seg.run
  split
  · rename_i hq
    symm
    cases p with
    | zero =>
      simp only [quiet, Bool.or_eq_true, Nat.ble_eq] at hq
      simp only [Nat.zero_add, List.map_id']
      rcases hq with hq | hq
      · apply skip_lo
        intro j hj
        have := h.lo j hj
        omega
      · apply skip_hi
        intro j hj
        have := h.hi j hj
        omega
    | succ q =>
      simp only [quiet, Bool.or_eq_true, Nat.ble_eq] at hq
      rcases hq with hq | hq
      · apply skip_lo
        intro j hj
        have h1 := lo_shift ms (q+1) (by omega) j hj
        rw [h.t, h.n] at hq
        rw [Nat.succ_mul] at h1
        omega
      · apply skip_hi
        intro j hj
        have h1 := hi_shift ms (q+1) (by omega) j hj
        omega
  · exact h.hits p i k

theorem leaf_valid : Valid leaf [0] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro j _
    cases j <;> simp [leaf]
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    simp only [leaf]
    omega
  · intro p i k
    by_cases h : k < i ∧ i ≤ k + p
    · have h1 : Nat.ble (k+1) i = true := Nat.ble_eq.mpr h.1
      have h2 : Nat.ble i (k+p) = true := Nat.ble_eq.mpr h.2
      simp [leaf, scan, h1, h2, h]
    · have h1 : (Nat.ble (k+1) i && Nat.ble i (k+p)) = false := by
        rw [Bool.eq_false_iff]
        intro hh
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hh
        exact h hh
      simp only [leaf, h1, List.map_cons, List.map_nil, scan, Nat.add_zero, if_neg h]

theorem cat_valid {a b ms ns} (ha : Valid a ms) (hb : Valid b ns) :
    Valid (cat a b) (ms ++ ns) := by
  have h1 := ha.n
  have h2 := ha.t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [cat, ha.n, hb.n]
  · simp [cat, ha.t, hb.t]
  · exact lo_append ha.lo hb.lo (by simp only [cat]; omega) (by simp only [cat]; omega)
  · exact hi_append ha.hi hb.hi (by simp only [cat]; omega) (by simp only [cat]; omega)
  · intro p i k
    rw [List.map_append, scan_append, sum_shift, List.length_map]
    simp only [cat, ha.run, hb.run, h1, h2]

theorem pre_valid {a ms} (q : Nat) (ha : Valid a ms) :
    Valid (pre q a) (ms.map (q + ·)) := by
  cases q with
  | zero => simpa only [pre, Nat.zero_add, List.map_id'] using ha
  | succ r =>
    refine ⟨?_, ?_, ?_, hi_shift ms (r+1) (by omega), ?_⟩
    · simp [pre, ha.n]
    · rw [sum_shift]; simp only [pre, ha.n, ha.t]
    · have h := lo_shift ms (r+1) (by omega)
      have e : ms.sum + (r+1) * ms.length - ms.length = (pre (r+1) a).lo := by
        simp only [pre, ha.n, ha.t, Nat.succ_mul]; omega
      rwa [e] at h
    · intro p i k
      simp only [pre, ha.hits, List.map_map, Function.comp_def, Nat.add_assoc]

def seg (c : Char) : Book → Seg
  | .blank => leaf
  | .join a b => cat (seg c a) (seg c b)
  | .prepend w a => pre (w.count c) (seg c a)

def counts (c : Char) (b : Book) : List Nat := b.names.map (·.count c)

theorem seg_valid (c : Char) (b : Book) : Valid (seg c b) (counts c b) := by
  induction b with
  | blank => exact leaf_valid
  | join a b ha hb =>
    simpa only [seg, counts, Book.names, List.map_append] using cat_valid ha hb
  | prepend w a ha =>
    simpa only [seg, counts, Book.names, List.map_map, Function.comp_def,
      List.count_append] using pre_valid (w.count c) ha

def base (c : Char) : List Nat := (seg c english).run 0 0 0

theorem base_eq (c : Char) : base c = scan (counts c english) 0 0 := by
  have := (seg_valid c english).run 0 0 0
  simp only [Nat.zero_add, List.map_id'] at this
  exact this

theorem sum_big (c : Char) (h : 10^18 + (seg c english).hi ≤ (seg c english).t) :
    10^18 + (seg c english).hi ≤ (counts c english).sum :=
  le_of_le_of_eq h (seg_valid c english).t

def size : Book → Nat
  | .blank => 1
  | .join a b => size a + size b
  | .prepend _ a => size a

theorem size_eq (b : Book) : b.names.length = size b := by
  induction b with
  | blank => rfl
  | join a b ha hb => simp [Book.names, size, ha, hb]
  | prepend w a ha => simp [Book.names, size, ha]

theorem size_group (w : List Char) (b : Book) : size (group w b) = 1000 * size b := by
  simp only [group, belowHundred, units, nine, size]
  omega

theorem length_eng : english.names.length = 10^18 := by
  rw [size_eq]
  simp only [english, size_group, size]
  decide

def baseTerms : Finset Nat := (alphabet.flatMap base).toFinset

def tailHits (higher : List (List Char)) (c : Char) : List Nat :=
  scan ((continuation higher).map (·.count c)) (10^18) (counts c english).sum

theorem split_positions (a b : List (List Char)) (c : Char) :
    scan ((a ++ b).map (·.count c)) 0 0 =
      scan (a.map (·.count c)) 0 0 ++
      scan (b.map (·.count c)) a.length (a.map (·.count c)).sum := by
  rw [List.map_append, scan_append, List.length_map, Nat.zero_add, Nat.zero_add]

theorem positions_eq (higher : List (List Char)) (c : Char) :
    positions higher c = base c ++ tailHits higher c := by
  rw [base_eq]
  unfold tailHits
  rw [← length_eng]
  exact split_positions english.names (continuation higher) c

theorem scan_range (ms : List Nat) (i k n : Nat)
    (h : n ∈ scan ms i k) : i ≤ n ∧ n < i + ms.length := by
  induction ms generalizing i k with
  | nil => simp [scan] at h
  | cons m ms ih =>
    simp only [scan] at h
    simp only [List.length_cons]
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih _ _ h
        omega
    · have := ih _ _ h
      omega

theorem terms_below (higher : List (List Char)) (n : Nat) (h : n < 10^18) :
    n ∈ terms higher ↔ n ∈ baseTerms := by
  simp only [terms, baseTerms, List.mem_toFinset, List.mem_flatMap, positions_eq, List.mem_append]
  constructor
  · rintro ⟨c, hc, hb | ht⟩
    · exact ⟨c, hc, hb⟩
    · have hh := (scan_range _ _ _ _ ht).1
      omega
  · rintro ⟨c, hc, hb⟩
    exact ⟨c, hc, Or.inl hb⟩

theorem all_base_below (n : Nat) (h : n ∈ baseTerms) : n < 10^18 := by
  simp only [baseTerms, List.mem_toFinset, List.mem_flatMap] at h
  obtain ⟨c, _, hc⟩ := h
  rw [base_eq] at hc
  have := (scan_range _ _ _ _ hc).2
  rw [counts, List.length_map, length_eng] at this
  omega

theorem filter_low (higher : List (List Char)) (b : Nat) (hb : b < 10^18) :
    (terms higher).filter (· < b) = baseTerms.filter (· < b) := by
  apply Finset.ext
  intro n
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨(terms_below _ _ (lt_trans h.2 hb)).mp h.1, h.2⟩,
    fun h => ⟨(terms_below _ _ (lt_trans h.2 hb)).mpr h.1, h.2⟩⟩

theorem filter_high (higher : List (List Char)) (b : Nat) :
    (terms higher).filter (fun n => b ≤ n ∧ n < 10^18) = baseTerms.filter (b ≤ ·) := by
  apply Finset.ext
  intro n
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨(terms_below _ _ h.2.2).mp h.1, h.2.1⟩,
    fun h => ⟨(terms_below _ _ (all_base_below n h.1)).mpr h.1, h.2, all_base_below n h.1⟩⟩

theorem cut_lt : 1001001001001998 < 10^18 := by norm_num

theorem tail_none (c : Char) (H : Nat) (hH : Hi (counts c english) H)
    (hs : english.names.length ≤ (counts c english).sum)
    (higher : List (List Char)) (i k : Nat) (h : i + H ≤ k) :
    scan ((continuation higher).map (·.count c)) i k = [] := by
  induction higher generalizing i k with
  | nil => rfl
  | cons w ws ih =>
    have e : (continuation (w :: ws)).map (·.count c) =
        (counts c english).map (w.count c + ·) ++ (continuation ws).map (·.count c) := by
      simp only [continuation, counts, List.flatMap_cons, List.map_append, List.map_map,
        Function.comp_def, List.count_append]
    have hl : (counts c english).length = english.names.length := by
      rw [counts, List.length_map]
    rw [e, scan_append, sum_shift, List.length_map]
    rw [skip_hi, List.nil_append]
    · apply ih
      rw [hl]
      omega
    · intro j hj
      rw [List.length_map] at hj
      rw [take_shift _ _ _ hj]
      have := hH j hj
      omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem a_sum : 10^18 + (seg 'a' english).hi ≤ (seg 'a' english).t := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_a : base 'a' = [1001001001001998, 1001001001001999] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_b : base 'b' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_c : base 'c' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_d : base 'd' = [198, 199] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_e : base 'e' = [1] ++ [3] ++ [11] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_f : base 'f' = [5556, 5557] ++ [6956, 6957] ++ [15756] ++ [17155] ++ [43568, 43569] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_g : base 'g' = [8888888888] ++ List.range' 9486799989 10 ++ List.range' 9498399989 10 ++ [9882536171, 9882536172] ++ List.range' 9986799989 10 ++ List.range' 9998399989 10 ++ [18888888888] ++ List.range' 19486799989 10 ++ List.range' 19498399989 10 ++ [19882536171, 19882536172] ++ List.range' 19986799989 10 ++ List.range' 19998399989 10 ++ [28888888888] ++ List.range' 29486799989 10 ++ List.range' 29498399989 10 ++ [29882536171, 29882536172] ++ List.range' 29986799989 10 ++ List.range' 29998399989 10 ++ [38888888888] ++ List.range' 39486799989 10 ++ List.range' 39498399989 10 ++ [39882536171, 39882536172] ++ List.range' 39986799989 10 ++ List.range' 39998399989 10 ++ [48888888888] ++ List.range' 49486799989 10 ++ List.range' 49498399989 10 ++ [49882536171, 49882536172] ++ List.range' 49986799989 10 ++ List.range' 49998399989 10 ++ [58888888888] ++ List.range' 59486799989 10 ++ List.range' 59498399989 10 ++ [59882536171, 59882536172] ++ List.range' 59986799989 10 ++ List.range' 59998399989 10 ++ [68888888888] ++ List.range' 69486799989 10 ++ List.range' 69498399989 10 ++ [69882536171, 69882536172] ++ List.range' 69986799989 10 ++ List.range' 69998399989 10 ++ [78888888888] ++ List.range' 79486799989 10 ++ List.range' 79498399989 10 ++ [79882536171, 79882536172] ++ List.range' 79986799989 10 ++ List.range' 79998399989 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_h : base 'h' = List.range' 243 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_i : base 'i' = [559] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_j : base 'j' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_k : base 'k' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_l : base 'l' = [1921566, 1921567] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_m : base 'm' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_n : base 'n' = [1] ++ [29] ++ [31] ++ [108, 109] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_o : base 'o' = [1, 2] ++ [249, 250, 251] ++ [1174] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_p : base 'p' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_q : base 'q' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_r : base 'r' = [240, 241] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_s : base 's' = [1716] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_t : base 't' = [23, 24] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_u : base 'u' = [453, 454] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_v : base 'v' = [735759] ++ [1105805, 1105806, 1105807] ++ [1107784, 1107785] ++ [1584503, 1584504] ++ [1707940, 1707941] ++ [2217709, 2217710] ++ [2568701, 2568702] ++ List.range' 3541279 7 ++ [4512596, 4512597] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_w : base 'w' = [28263827, 28263828] ++ [242463827, 242463828] ++ [528263827, 528263828] ++ [2222222222] ++ [10028263827, 10028263828] ++ [10242463827, 10242463828] ++ [10528263827, 10528263828] ++ [12222222222] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_x : base 'x' = [6666666666] ++ List.range' 9628399986 11 ++ [16666666666] ++ List.range' 19628399986 11 ++ [26666666666] ++ List.range' 29628399986 11 ++ [36666666666] ++ List.range' 39628399986 11 ++ [46666666666] ++ List.range' 49628399986 11 ++ [56666666666] ++ List.range' 59628399986 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_y : base 'y' = [24998, 24999] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_z : base 'z' = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem rest_data : (baseTerms.filter (· < 1001001001001998)).card = 493 ∧
    baseTerms.filter (1001001001001998 ≤ ·) = {1001001001001998,1001001001001999} := by
  simp only [baseTerms, alphabet, List.flatMap_cons, List.flatMap_nil, hits_a, hits_b, hits_c, hits_d, hits_e, hits_f, hits_g, hits_h, hits_i, hits_j, hits_k, hits_l, hits_m, hits_n, hits_o, hits_p, hits_q, hits_r, hits_s, hits_t, hits_u, hits_v, hits_w, hits_x, hits_y, hits_z]
  decide +kernel

theorem pos_a (higher : List (List Char)) :
    positions higher 'a' = [1001001001001998, 1001001001001999] := by
  have hh := sum_big 'a' a_sum
  have hl : english.names.length ≤ (counts 'a' english).sum :=
    le_trans (le_of_eq length_eng) (le_trans (Nat.le_add_right _ _) hh)
  have ht : tailHits higher 'a' = [] :=
    tail_none 'a' _ (seg_valid 'a' english).hi hl higher _ _ hh
  exact (positions_eq higher 'a').trans
    ((congrArg₂ (· ++ ·) hits_a ht).trans (List.append_nil _))

end OMA.P_oeis_a339753_c2

open OMA.P_oeis_a339753_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a339753_c2.main :=
  ⟨length_eng, fun higher => ⟨pos_a higher,
    (congrArg Finset.card (filter_low higher _ cut_lt)).trans rest_data.1,
    (filter_high higher _).trans rest_data.2⟩⟩
