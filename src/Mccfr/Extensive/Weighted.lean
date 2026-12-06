import Mccfr.Extensive.Scaled
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- `memory`'s weight is the first `epochs` strategies' policies, each weighted by its own reach. -/
def
  Weighted
    (extensive  : Extensive I)
    (memory     : Memory I)
    (strategies : ℕ → Strategy I)
    (epochs     : ℕ)
  :
    Prop
  :=
    ∀ info,
    memory.weight info =
    ∑ t ∈ Finset.range epochs, (strategies t).reach (extensive.past info) • (strategies t info).density

/-- Weighting by reach alone gives every epoch the weight one. -/
theorem
  Weighted.scaled
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    (weighted   : extensive.Weighted memory strategies epochs)
  :
    extensive.Scaled memory strategies (fun _ => 1) epochs
  :=
    by
    intro info
    simpa using weighted info

end Extensive
