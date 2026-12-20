import Mccfr.Normal.Reward.Convergence

namespace Normal

/-- **Headline.** In a matrix game, the average of regret-matching self-play is `ε`-Nash, `ε = O(1 / √epochs)`.

[Freund & Schapire 1999]. For rewards within `bound`, `ε` is the two players' regret bounds over `epochs`. -/
theorem
  self_play_nash
    {Row     : Type*}
    {Col     : Type*}
    {bound   : ℝ}
    [Fintype Row]
    [Fintype Col]
    [Nonempty Row]
    [Nonempty Col]
    (reward  : Normal.Reward Row Col)
    (bounded : reward.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    let ε   := (Regret.blackwell Row (2 * bound) epochs + Regret.blackwell Col (2 * bound) epochs) / epochs
    let row := (reward.averageStrategy epochs).1
    let col := (reward.averageStrategy epochs).2
    reward.IsNash ε row col
  :=
    Normal.Reward.isNash_selfPlay reward bounded epochs

end Normal
