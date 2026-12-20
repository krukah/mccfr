import Mccfr.Example.Kuhn
import Mccfr.Game.Recall
namespace Example.Kuhn

/-- A decision at `spot`: one subtree after a pass, another after a bet. -/
def
  branch
    (spot   : Spot)
    (passed : Game Spot)
    (betted : Game Spot)
  :
    Game Spot
  :=
    .move spot fun edge =>
      if (actions spot).symm edge
      then betted
      else passed

variable
  {spot   : Spot}
  {passed : Game Spot}
  {betted : Game Spot}

/-- A decision recalls when its player has seen its past, and each subtree recalls the action too. -/
theorem
  recalls_branch
    {past  : InfosetPast Spot}
    {seen  : Fin 2 → List (Choice Spot)}
    (known : seen spot.player = past spot)
    (left  : passed.Recalls past (Function.update seen spot.player (⟨spot, pass spot⟩ :: past spot)))
    (right : betted.Recalls past (Function.update seen spot.player (⟨spot, bet  spot⟩ :: past spot)))
  :
    (branch spot passed betted).Recalls past seen
  :=
    ⟨known, (actions spot).forall_congr_right.mp (Bool.forall_bool.mpr ⟨left, right⟩)⟩

end Example.Kuhn
