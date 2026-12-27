import Mccfr.Strategy.Reach
namespace Strategy

variable
  [Info I E P]

/-- How much likelier `strategy` is than `proposal` to make every choice in `history`. -/
noncomputable def
  ratio
    (strategy : Strategy I)
    (proposal : Strategy I)
    (history  : History I)
  :
    ℝ
  :=
    strategy.reach history / proposal.reach history

variable
  (strategy : Strategy I)
  (proposal : Strategy I)

theorem
  ratio_nil
  :
    strategy.ratio proposal [] = 1
  :=
    div_self one_ne_zero

theorem
  ratio_cons
    (info    : I)
    (edge    : Menu info)
    (history : History I)
  :
    strategy.ratio proposal (⟨info, edge⟩ :: history) =
    strategy.ratio proposal history * ((strategy info).density edge / (proposal info).density edge)
  :=
    (mul_div_mul_comm _ _ _ _).trans (mul_comm _ _)

theorem
  ratio_nonneg
    (history : History I)
  :
    0 ≤ strategy.ratio proposal history
  :=
    div_nonneg (strategy.reach_nonneg history) (proposal.reach_nonneg history)

end Strategy
