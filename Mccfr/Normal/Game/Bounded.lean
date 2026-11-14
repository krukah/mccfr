import Mccfr.Normal.Game.Flip
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- Every payoff lies within `bound` of zero. -/
def
  Bounded
    (game  : Game Hero Vill)
    (bound : ℝ)
  :
    Prop
  :=
    ∀ h v, |game.payoff h v| ≤ bound

theorem
  Bounded.keep
    {game    : Game Hero Vill}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.keep.Bounded bound
  :=
    by
    exact bounded

theorem
  Bounded.flip
    {game    : Game Hero Vill}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.flip.Bounded bound
  :=
    by
    intro vill hero
    simp only [
      Game.flip,
      abs_neg
    ]
    exact bounded hero vill

/-- Two hero edges' payoffs differ by at most twice `bound`. -/
theorem
  Bounded.abs_sub_le
    {game    : Game Hero Vill}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
    (edge    : Hero)
    (edge'   : Hero)
    (vill    : Vill)
  :
    |game.payoff edge vill - game.payoff edge' vill| ≤ 2 * bound
  :=
    by
    have former := abs_le.mp (bounded edge vill)
    have latter := abs_le.mp (bounded edge' vill)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Normal.Game
