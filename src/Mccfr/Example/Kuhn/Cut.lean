import Mccfr.Cut
import Mccfr.Example.Kuhn.Game
namespace Example.Kuhn

/-- One deal, cut after player 0's first action: there each player knows its card, and whether player 0 bet. -/
def
  opening
    (mine : Fin 3)
    (hers : Fin 3)
  :
    Cut Spot (Fin 3 × Bool)
  :=
    .move ⟨0, mine, false⟩ fun edge =>
      if (actions _).symm edge
      then
        .stop (fun player => (if player = 0 then mine else hers, true))
          (branch ⟨1, hers, true⟩
            (.leaf (Game.paid 0 1))
            (showdown 2 mine hers))
      else
        .stop (fun player => (if player = 0 then mine else hers, false))
          (branch ⟨1, hers, false⟩
            (showdown 1 mine hers)
            (branch ⟨0, mine, true⟩
              (.leaf (Game.paid 0 (-1)))
              (showdown 2 mine hers)))

/-- Kuhn poker, cut after player 0's first action. -/
noncomputable def
  cut
  :
    Cut Spot (Fin 3 × Bool)
  :=
    .roll deal (Sum.elim (fun cards => opening cards.1 cards.2) (fun _ => .leaf (Game.paid 0 0)))

/-- Forgetting where Kuhn poker was cut gives Kuhn poker. -/
theorem
  whole_cut
  :
    cut.whole = game
  :=
    congrArg (Game.roll deal) (funext (Sum.rec
      (fun _ => congrArg (Game.move _) (funext fun _ => apply_ite Cut.whole _ _ _)) fun _ => rfl))

end Example.Kuhn
