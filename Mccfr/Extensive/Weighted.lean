import Mccfr.Extensive
import Mccfr.Memory
import Mccfr.Strategy.Reach
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]

/-- `memory`'s weight is the first `epochs` strategies' policies, each weighted by its own reach. -/
def
  Weighted
    (extensive  : Extensive Info)
    (memory     : Memory Info)
    (strategies : ℕ → Strategy Info)
    (epochs     : ℕ)
  :
    Prop
  :=
    ∀ info,
    memory.weight info =
    ∑ t ∈ Finset.range epochs, (strategies t).reach (extensive.past info) • (strategies t info).density

end Extensive
