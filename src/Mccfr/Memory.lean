import Mccfr.Table

/-- What CFR accumulates at every infoset: regret, and strategy weight. Rust: `Profile`. -/
structure
  Memory
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
  where
    regret : Table I
    weight : Table I

namespace Memory

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Nothing accumulated yet: CFR's start. -/
instance
  :
    Zero (Memory I)
  where
    zero := { regret := 0, weight := 0 }

@[simp]
theorem
  regret_zero
  :
    (0 : Memory I).regret = 0
  :=
    rfl

@[simp]
theorem
  weight_zero
  :
    (0 : Memory I).weight = 0
  :=
    rfl

end Memory
