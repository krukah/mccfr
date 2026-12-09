import Mccfr.Example.Leduc
import Mccfr.Game.Recall
import Mccfr.Game.Leaves
namespace Example.Leduc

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

/-- A decision recalls when its player has seen its past, and each subtree recalls the action too. -/
theorem
  recalls_branch
    {spot   : Spot}
    {passed : Game Spot}
    {betted : Game Spot}
    {past   : Past Spot}
    {seen   : Fin 2 → List (Choice Spot)}
  :
    (branch spot passed betted).Recalls past seen ↔
    seen spot.player = past spot ∧
    passed.Recalls past (Function.update seen spot.player (⟨spot, pass spot⟩ :: past spot)) ∧
    betted.Recalls past (Function.update seen spot.player (⟨spot, bet  spot⟩ :: past spot))
  :=
    Iff.rfl.and ((actions spot).forall_congr_right.symm.trans Bool.forall_bool)

/-- Every leaf of a decision pays as asked when every leaf of each subtree does. -/
theorem
  leaves_branch
    {spot   : Spot}
    {passed : Game Spot}
    {betted : Game Spot}
    {pays   : (Fin 2 → ℝ) → Prop}
  :
    (branch spot passed betted).Leaves pays ↔ passed.Leaves pays ∧ betted.Leaves pays
  :=
    (actions spot).forall_congr_right.symm.trans Bool.forall_bool

end Example.Leduc
