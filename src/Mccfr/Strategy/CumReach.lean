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

/-- Summed reach of `choices` under the first `epochs` strategies. -/
noncomputable def
  cumReach
    (strategies : ℕ → Strategy I)
    (epochs     : ℕ)
    (choices    : List (Choice I))
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, (strategies t).reach choices

end Strategy
