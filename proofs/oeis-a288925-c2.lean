import OMAStatements.S_oeis_a288925_c2

open OMA.S_oeis_a288925_c2

namespace A288925

inductive Token
  | seed | b | c | j | f | k

open Token

def encode : Token → List Bool
  | seed => [false, false]
  | b => [true, false, false, false]
  | c => [false, false, false, true, true, false, false, false]
  | j => [true, false, false, false, false, true, false, false, false]
  | f => [true, true, false, false, false]
  | k => [false, false, false, true, true, false, false, false, false, false, false, false]

def substitute : Token → List Token
  | seed => [b]
  | b => [c]
  | c => [j, f]
  | j => [k, f]
  | f => [b, f]
  | k => [j, f, b, b]

def render (xs : List Token) : List Bool := xs.flatMap encode
def morph (xs : List Token) : List Token := xs.flatMap substitute

theorem step_encode (t : Token) (tail : List Bool) :
    step (encode t ++ tail) = render (substitute t) ++ step tail := by
  cases t <;> rfl

theorem step_render (xs : List Token) : step (render xs) = render (morph xs) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change step (encode t ++ render xs) = render (substitute t ++ morph xs)
    rw [step_encode, ih]
    simp [render, List.flatMap_append]

def evolve : ℕ → List Token → List Token
  | 0, xs => xs
  | n + 1, xs => morph (evolve n xs)

theorem evolve_append (n : ℕ) (xs ys : List Token) :
    evolve n (xs ++ ys) = evolve n xs ++ evolve n ys := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evolve, morph, ih, List.flatMap_append]

theorem render_evolve (n : ℕ) : render (evolve n [seed]) = w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change render (morph (evolve n [seed])) = step (w n)
    rw [← step_render, ih]

def size (n : ℕ) (xs : List Token) : ℤ := (render (evolve n xs)).length

theorem size_append (n : ℕ) (xs ys : List Token) :
    size n (xs ++ ys) = size n xs + size n ys := by
  simp [size, evolve_append, render, List.flatMap_append]

def Recurrence (xs : List Token) : Prop :=
  size 5 xs = size 4 xs + size 3 xs + 3 * size 1 xs - 2 * size 0 xs

theorem recurrence_append (xs ys : List Token)
    (hx : Recurrence xs) (hy : Recurrence ys) : Recurrence (xs ++ ys) := by
  unfold Recurrence at *
  simp only [size_append]
  omega

set_option maxRecDepth 4096 in
theorem recurrence (xs : List Token) : Recurrence xs := by
  induction xs with
  | nil => unfold Recurrence; decide
  | cons t xs ih =>
    change Recurrence ([t] ++ xs)
    apply recurrence_append _ _ _ ih
    cases t <;> unfold Recurrence <;> decide

theorem length_recurrence (n : ℕ) :
    ((w (n + 5)).length : ℤ) =
      (w (n + 4)).length + (w (n + 3)).length + 3 * (w (n + 1)).length -
        2 * (w n).length := by
  simp only [← render_evolve]
  exact recurrence (evolve n [seed])

theorem initial_and_recurrence (n : ℕ) : a n = ((w n).length : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | n + 5 =>
      rw [a, ih (n + 4) (by omega), ih (n + 3) (by omega),
        ih (n + 1) (by omega), ih n (by omega), length_recurrence]

end A288925

theorem OMA.solution : type_of% @OMA.S_oeis_a288925_c2.main :=
  ⟨A288925.length_recurrence, A288925.initial_and_recurrence⟩

