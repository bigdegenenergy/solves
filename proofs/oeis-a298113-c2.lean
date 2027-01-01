import OMAStatements.S_oeis_a298113_c2

-- ID: oeis-a298113-c2
-- UTC: 2027-01-01T13:36:02Z
-- Source: 87de0e044374ad0359200de0dc4978c7a5ea6369
-- Main: 4f6e96879e667663f90b3e8cb7be1a2e83bf47de
-- Model: GPT-6

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298113_c2.main := by
  rintro a b ⟨a0,a1,b0,b1,b2,eqn,ma,mb,cover⟩
  have formula (i : ℕ) (hi : 2 ≤ i) :
      a i + b (i-1) = 2*b i + 4*i := by
    have e := eqn i hi
    rw [a1,a0] at e
    push_cast at e
    omega
  have count (m : ℕ) : ∃ i j : ℕ, m = i+j ∧
      (∀ t, a t ≤ m ↔ t < i) ∧ (∀ t, b t ≤ m ↔ t < j) := by
    induction m with
    | zero =>
      refine ⟨0,0,rfl,?_,?_⟩
      · intro t
        have := ma.monotone (Nat.zero_le t)
        omega
      · intro t
        have := mb.monotone (Nat.zero_le t)
        omega
    | succ m ih =>
      obtain ⟨i,j,h,ha,hb⟩ := ih
      by_cases hm : m+1 ∈ Set.range a
      · have hn := mt (cover _ (Nat.succ_pos m)).mp (not_not.mpr hm)
        obtain ⟨u,hu⟩ := hm
        have hi : u = i := by
          have := ha u
          have hi := ha i
          by_contra he
          have := ma (show i < u by omega)
          omega
        subst u
        refine ⟨i+1,j,by omega,?_,?_⟩
        · intro t
          rw [← hu, ma.le_iff_le]
          omega
        · intro t
          have ne : b t ≠ m+1 := fun e => hn ⟨t,e⟩
          have := hb t
          omega
      · obtain ⟨u,hu⟩ := (cover _ (Nat.succ_pos m)).mpr hm
        have hj : u = j := by
          have := hb u
          have hj := hb j
          by_contra he
          have := mb (show j < u by omega)
          omega
        subst u
        refine ⟨i,j+1,by omega,?_,?_⟩
        · intro t
          have ne : a t ≠ m+1 := fun e => hm ⟨t,e⟩
          have := ha t
          omega
        · intro t
          change b j = m+1 at hu
          rw [← hu, mb.le_iff_le]
          omega
  let r := Real.sqrt 5 - 2
  have hr : 0 < r ∧ r < 1/4 := by
    dsimp [r]
    constructor
    · linarith [show (2:ℝ) < Real.sqrt 5 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
    · linarith [show Real.sqrt 5 < (9:ℝ)/4 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have rid (x : ℝ) : r * ((4+r)*x) = x := by
    dsimp [r]
    linear_combination x * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have bounds (n : ℕ) (hn : 2 ≤ n) :
      (1:ℝ)/2 < b n - (1+r)*(n:ℝ) ∧ (b n : ℝ) - (1+r)*n < 3 ∧
      (5+r)*n + 1 < (a n : ℝ) ∧ (a n : ℝ) < (5+r)*n + 4 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have f := formula n hn
      by_cases small : n = 2
      · subst n
        have h2 : a 2 = 14 := by norm_num at f; omega
        rw [b2,h2]
        push_cast
        refine ⟨?_,?_,?_,?_⟩ <;> linarith [hr.1,hr.2]
      obtain ⟨k,l,he,ha,hb⟩ := count (b n)
      have hl : l = n+1 := by
        have := hb n
        have h := hb (n+1)
        have := mb (show n < n+1 by omega)
        omega
      have hk : 2 ≤ k := by
        have := ha 1
        have := mb.monotone (Nat.zero_le n)
        omega
      let j := k-1
      have kj : k = j+1 := by unfold j; omega
      have low : a j < b n := by
        have := (ha j).mpr (by omega)
        have ne : a j ≠ b n := fun e =>
          (cover (b n) (by have := mb.monotone (Nat.zero_le n); omega)).mp ⟨n,rfl⟩ ⟨j,e⟩
        omega
      have kn : k < n := by
        by_contra h
        have fj := formula j (by omega)
        have := mb (show j-1 < j by omega)
        have := mb.monotone (Nat.zero_le j)
        omega
      have bn : (b n : ℝ) = (k:ℝ) + n + 1 := by
        exact_mod_cast (show b n = k+n+1 by omega)
      have lo : (1:ℝ)/2 < (b n : ℝ) - (1+r)*n := by
        have hka := (ih k kn hk).2.2.2
        have hgt : (b n : ℝ)+1 ≤ a k := by
          exact_mod_cast (show b n + 1 ≤ a k by have := ha k; omega)
        have hnk : (n:ℝ) < (4+r)*k + 2 := by linarith only [hgt,hka,bn]
        have mul := mul_lt_mul_of_pos_left hnk hr.1
        rw [mul_add, rid] at mul
        linarith only [bn,mul,hr.2]
      have prev := mb (show n-1 < n by omega)
      have base := mb.monotone (show 0 ≤ n-1 by omega)
      have skipped (m : ℕ) (hm : b (n-1) < m) (hm' : m < b n) :
          ∃ t, 2 ≤ t ∧ t < k ∧ a t = m := by
        have mem : m ∈ Set.range a := by
          by_contra h
          obtain ⟨i,hi⟩ := (cover m (by omega)).mpr h
          have := mb.lt_iff_lt.mp (show b (n-1) < b i by omega)
          have := mb.lt_iff_lt.mp (show b i < b n by omega)
          omega
        obtain ⟨t,ht⟩ := mem
        exact ⟨t, ma.lt_iff_lt.mp (show a 1 < a t by omega), (ha t).mp (by omega), ht⟩
      have gap : b n ≤ b (n-1)+2 := by
        by_contra h
        obtain ⟨t,ht,htk,et⟩ := skipped (b (n-1)+1) (by omega) (by omega)
        obtain ⟨u,hu,huk,eu⟩ := skipped (b (n-1)+2) (by omega) (by omega)
        have tu := ma.lt_iff_lt.mp (show a t < a u by omega)
        have ht' := (ih t (by omega) ht).2.2.2
        have hu' := (ih u (by omega) hu).2.2.1
        have tu' : (t:ℝ)+1 ≤ u := by exact_mod_cast tu
        have eau : (a u : ℝ) = a t + 1 := by exact_mod_cast (show a u = a t + 1 by omega)
        have mm := mul_le_mul_of_nonneg_left tu' (show 0 ≤ 5+r by linarith [hr.1])
        linarith only [mm,ht',hu',eau,hr.1]
      have ub : (b n : ℝ) - (1+r)*n < 3 ∧ (a n : ℝ) < (5+r)*n + 4 := by
        have fr : (a n : ℝ) + b (n-1) = 2*b n + 4*(n:ℝ) := by exact_mod_cast f
        by_cases hj : 2 ≤ j
        · have aj := (ih j (by omega) hj).2.2.1
          have bj : (a j : ℝ)+1 ≤ b n := by exact_mod_cast low
          have kj' : (k:ℝ) = j+1 := by exact_mod_cast kj
          have hnj : (4+r)*j < (n:ℝ) := by linarith only [aj,bj,kj',bn]
          have mul := mul_lt_mul_of_pos_left hnj hr.1
          rw [rid] at mul
          have gr : (b n : ℝ) ≤ b (n-1)+2 := by exact_mod_cast gap
          constructor <;> linarith only [mul,kj',bn,fr,gr]
        · have hstep : b n = b (n-1)+1 := by
            by_contra h
            obtain ⟨t,ht,htk,_⟩ := skipped (b (n-1)+1) (by omega) (by omega)
            omega
          have step : (b n : ℝ) = b (n-1)+1 := by exact_mod_cast hstep
          have hkk : (k:ℝ) = 2 := by exact_mod_cast (show k = 2 by omega)
          have pos := mul_pos hr.1 (show (0:ℝ) < n by positivity)
          constructor <;> linarith only [step,fr,hkk,bn,pos]
      refine ⟨lo,ub.1,?_,ub.2⟩
      have fa : b n + 1 + 4*(n:ℝ) ≤ (a n : ℝ) := by
        exact_mod_cast (show b n + 1 + 4*n ≤ a n by omega)
      linarith only [lo,fa]
  intro n hn
  by_cases h : n = 1
  · subst n
    rw [b1]
    push_cast
    dsimp [r] at hr
    constructor <;> linarith [hr.1,hr.2]
  obtain ⟨h1,h2,_⟩ := bounds n (by omega)
  dsimp [r] at *
  constructor <;> linarith
