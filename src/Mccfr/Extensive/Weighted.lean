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

/-- `memory`'s weight is the first `epochs` strategies' policies, each weighted by its own reach: `Scaled` with every
weight one. -/
abbrev
  Weighted
    (extensive  : Extensive I)
    (memory     : Memory I)
    (strategies : ℕ → Strategy I)
    (epochs     : ℕ)
  :
    Prop
  :=
    extensive.Scaled memory strategies (fun _ => 1) epochs

end Extensive
