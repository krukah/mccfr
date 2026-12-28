import Mccfr.Depth.Choose
import Mccfr.Game.Value
import Mccfr.Simplex.Map
import Mccfr.Strategy.Combine
import Mccfr.Trunk.Whole
namespace Trunk

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- The depth-limited game of [Brown et al. 2018]: the same tree down to the horizon, where every player picks one of
`continuations` in secret, and is then paid what the `rest` of the game is worth when each follows its pick. Chance
never deals a continuation, so nothing is played after one. -/
noncomputable def
  limited
    (continuations : Fin D → Strategy I)
    (rest          : S → Game I)
    (label         : S → P → H)
    (trunk         : Trunk I S)
  :
    Game (Depth I H D)
  :=
    match trunk with
    | leaf reward     => .leaf reward
    | roll odds child => .roll (odds.map Sum.inl)
      (Sum.elim (fun e => (child e).limited continuations rest label) fun _ => .leaf 0)
    | move info child => .move (Depth.play info) fun a =>
      (child (Depth.edges.symm a)).limited continuations rest label
    | stop state      => Depth.choose (label state)
      (fun picked => (rest state).value (Strategy.combine fun player => continuations (picked player)))
      Finset.univ.toList fun _ => 0

/-- What a payment of nothing, every leaf above the horizon and every value past it satisfy, every leaf of the
depth-limited game does: it stays zero-sum, and within its bound. -/
theorem
  leaves_limited
    {pays          : (P → ℝ) → Prop}
    (continuations : Fin D → Strategy I)
    (rest          : S → Game I)
    (label         : S → P → H)
    (zero          : pays 0)
    (value         : ∀ (strategy : Strategy I) (rest : Game I), rest.Leaves pays → pays (rest.value strategy))
    (trunk         : Trunk I S)
    (leaves        : (trunk.whole rest).Leaves pays)
  :
    (trunk.limited continuations rest label).Leaves pays
  :=
    by
    induction trunk with
    | leaf _ =>
      exact leaves
    | roll _ _ previous =>
      exact Sum.rec (fun e => previous e (leaves e)) fun _ => zero
    | move _ _ previous =>
      exact fun a => previous _ (leaves _)
    | stop state =>
      exact Depth.leaves_choose (label state) (fun _ => value _ (rest state) leaves) _ _

end Trunk
