import Mccfr.Game.Leaves
import Mccfr.Sprout.Game
import Mccfr.Sprout.Trim
namespace Sprout

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}
  [DecidableEq J]
  [Fintype O]

/-- Every leaf past an off-tree action pays as `pays` asks. -/
def
  Strays
    (pays   : (P → ℝ) → Prop)
    (sprout : Sprout told offer)
  :
    Prop
  :=
    match sprout with
    | leaf _             => True
    | roll _ child       => ∀ e, (child e).Strays pays
    | move _ child extra => (∀ a, (child a).Strays pays) ∧ ∀ o, (extra o).game.Leaves pays

/-- What every leaf of the blueprint's game satisfies, and every leaf past an off-tree action, every leaf of the grafted
game does: it stays zero-sum, and within its bound. -/
theorem
  leaves_game
    {pays   : (P → ℝ) → Prop}
    (zero   : pays 0)
    (sprout : Sprout told offer)
    (trim   : sprout.trim.Leaves pays)
    (strays : sprout.Strays pays)
  :
    sprout.game.Leaves pays
  :=
    by
    induction sprout with
    | leaf _ =>
      exact trim
    | roll _ _ previous =>
      exact Sum.rec (fun e => previous e (trim e) (strays e)) fun _ => zero
    | move _ child extra previous _ =>
      exact fun edge => Sum.rec
        (motive := fun side => Game.Leaves pays (Sum.elim (fun a => (child a).game) (fun o => (extra o).game) side))
        (fun a => previous a (trim a) (strays.1 a)) strays.2 (Nest.split.symm edge)

end Sprout
