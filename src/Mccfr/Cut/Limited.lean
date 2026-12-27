import Mccfr.Cut
import Mccfr.Cut.Choose
import Mccfr.Game.Value
import Mccfr.Simplex.Map
import Mccfr.Strategy.Combine
namespace Cut

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- The depth-limited game of [Brown et al. 2018]: the same tree down to the horizon, where every player picks one of
`continuations` in secret, and is then paid what the rest of the game is worth when each follows its pick. Chance
never deals a continuation, so nothing is played after one. -/
noncomputable def
  limited
    (continuations : Fin D → Strategy I)
    (cut           : Cut I H)
  :
    Game (Depth I H D)
  :=
    match cut with
    | leaf reward     => .leaf reward
    | roll odds child => .roll (odds.map Sum.inl)
      (Sum.elim (fun e => (child e).limited continuations) fun _ => .leaf 0)
    | move info child => .move (Depth.play info) fun a => (child (Depth.edges.symm a)).limited continuations
    | stop label rest =>
      choose label (fun picked => rest.value (Strategy.combine fun player => continuations (picked player)))
        Finset.univ.toList fun _ => 0

end Cut
