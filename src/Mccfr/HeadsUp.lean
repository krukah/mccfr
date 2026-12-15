import Mathlib
import Style

/-- Exactly two players, as in heads-up poker: where two-player zero-sum results need it. -/
def
  HeadsUp
    (P : Type*)
    [Fintype P]
  :
    Prop
  :=
    Fintype.card P = 2

namespace HeadsUp

variable
  {P : Type*}
  [Fintype P]

/-- One player distinct from a third is the other. -/
theorem
  eq_of_ne_of_ne
    (heads  : HeadsUp P)
    {first  : P}
    {second : P}
    {third  : P}
    (left   : first ≠ third)
    (right  : third ≠ second)
  :
    first = second
  :=
    by
    have pair := Fintype.equivFinOfCardEq heads
    have fin  : ∀ a b c : Fin 2, a ≠ c → c ≠ b → a = b := by decide
    exact pair.injective (fin _ _ _ (pair.injective.ne left) (pair.injective.ne right))

end HeadsUp
