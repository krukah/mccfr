import Mccfr.Extensive
import Mccfr.Memory
import Mccfr.Strategy.Reach
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- `memory`'s weight is the first `epochs` strategies' policies, each weighted by its epoch's weight and its own
reach: the weighted average strategy of [Brown & Sandholm 2019a]. -/
def
  Scaled
    (extensive  : Extensive I)
    (memory     : Memory I)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (epochs     : ℕ)
  :
    Prop
  :=
    ∀ info,
    memory.weight info =
    ∑ t ∈ Finset.range epochs, (weights t * (strategies t).reach (extensive.past info)) • (strategies t info).density

end Extensive
