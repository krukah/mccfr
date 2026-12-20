import Mccfr.Normal.Reward.Game
import Mccfr.Extensive.Accumulates.Nash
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
  selfPlay
    (reward : Reward Row Col)
    (epoch  : ℕ)
  :
    Simplex Row × Simplex Col
  :=
    (Turn.policy Turn.rows (reward.extensive.played epoch),
     Turn.policy Turn.cols (reward.extensive.played epoch))

end Normal.Reward
