import Mccfr.Normal.Reward.Game
import Mccfr.Extensive.Weighted.Average
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Simultaneous regret-matching self-play: each epoch's mixed strategies, as vanilla CFR plays them on the tree. -/
noncomputable def
  solve
    (reward : Reward Row Col)
    (epoch  : ℕ)
  :
    Simplex Row × Simplex Col
  :=
    (Turn.policy Turn.rows (reward.extensive.played epoch),
     Turn.policy Turn.cols (reward.extensive.played epoch))

/-- Neither player has moved before its infoset, so every epoch reaches it. -/
theorem
  reach_past_extensive
    (reward   : Reward Row Col)
    (strategy : Strategy (Turn Row Col))
    (turn     : Turn Row Col)
  :
    strategy.reach (reward.extensive.past turn) = 1
  :=
    strategy.reach_nil

end Normal.Reward
