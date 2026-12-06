import Mccfr.Strategy.Reach
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [DecidableEq P]
  [Fintype E]
  [Fintype P]
  [Info I E P]

/-- Summed reach of `history` under the first `epochs` strategies. -/
noncomputable def
  cumReach
    (strategies : ℕ → Strategy I)
    (epochs     : ℕ)
    (history    : History I)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, (strategies t).reach history

end Strategy
