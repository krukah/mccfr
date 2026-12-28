import Mccfr.Horizon.Limited
import Mccfr.Horizon.Placed
import Mccfr.Trunk.Limited.Value
namespace Horizon

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [Finite H]
  [NeZero D]
  {origin : I → Option H}

/-- When every pick is sure, a depth-limited game [Brown et al. 2018] is worth exactly what the whole game is: each
player plays its strategy above the horizon, and past it the continuation it picked. -/
theorem
  value_limited_of_pure
    (horizon       : Horizon I S H)
    (placed        : horizon.Placed origin)
    (continuations : Fin D → Strategy I)
    (strategy      : Strategy (Depth I H D))
    (plan          : P × H → Fin D)
    (sure          : ∀ seat, Depth.picked strategy seat = Simplex.pure (plan seat))
    (player        : P)
  :
    (horizon.limited continuations).game.value strategy player =
    horizon.whole.game.value ((Depth.played strategy).resume continuations origin plan) player
  :=
    by
    have := Fintype.ofFinite H
    rw [
      limited,
      horizon.trunk.value_limited continuations strategy player placed.1 placed.2,
      funext sure,
      Simplex.pi_pure,
      Simplex.mean_pure
    ]
    rfl

/-- A strategy of the whole game, played above the horizon and picked at it, is worth in the depth-limited game what
it is worth in the whole game. -/
theorem
  value_limited_follow
    (horizon       : Horizon I S H)
    (placed        : horizon.Placed origin)
    (continuations : Fin D → Strategy I)
    (index         : Fin D)
    (player        : P)
  :
    (horizon.limited continuations).game.value (Depth.follow (continuations index) index) player =
    horizon.whole.game.value (continuations index) player
  :=
    by
    rw [
      horizon.value_limited_of_pure placed continuations _ _ (Depth.picked_follow _ index),
      Depth.played_follow,
      Strategy.resume_const
    ]

end Horizon
