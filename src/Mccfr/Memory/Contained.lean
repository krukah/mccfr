import Mccfr.Memory
import Mccfr.Regret.Potential
namespace Memory

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Every infoset's potential is within Blackwell's bound after `epochs` of gains bounded by `2 bound`. -/
def
  Contained
    (memory : Memory I)
    (bound  : ℝ)
    (epochs : ℕ)
  :
    Prop
  :=
    ∀ info, Regret.potential (memory.regret info) ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * epochs)

end Memory
