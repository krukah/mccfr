import Mccfr.Extensive.AccumulatesWeighted
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- `memory`'s weight is the first `epochs` strategies' policies, each weighted by its own reach:
`AccumulatesWeighted` with every weight one. -/
abbrev
  Accumulates
    (memory     : Memory I)
    (strategies : ℕ → Strategy I)
    (epochs     : ℕ)
  :
    Prop
  :=
    extensive.AccumulatesWeighted memory strategies (fun _ => 1) epochs

end Extensive
