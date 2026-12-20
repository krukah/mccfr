import Mccfr.Example.Leduc
import Mccfr.Game.Recall
import Mccfr.Game.Leaves
namespace Example.Leduc

/-- A decision at `spot`: what follows each action. -/
def
  branch
    (spot : Spot)
    (next : Fin 3 → Game Spot)
  :
    Game Spot
  :=
    .move spot fun edge => next (Sum.elim (fun _ => 1) id edge.1)

/-- A decision recalls when its player has seen its past, and each subtree the round allows recalls the action too. -/
theorem
  recalls_branch
    {spot : Spot}
    {next : Fin 3 → Game Spot}
    {past : InfosetPast Spot}
    {seen : Fin 2 → List (Choice Spot)}
  :
    (branch spot next).Recalls past seen ↔
    seen spot.player = past spot ∧
    ∀ action ∈ legal spot.bets,
      (next action).Recalls past (Function.update seen spot.player (⟨spot, act spot action⟩ :: past spot))
  :=
    Iff.rfl.and (forall_menu (claim := fun action edge =>
      (next action).Recalls past (Function.update seen spot.player (⟨spot, edge⟩ :: past spot))))

/-- Every leaf of a decision pays as asked when every leaf of each subtree the round allows does. -/
theorem
  leaves_branch
    {spot : Spot}
    {next : Fin 3 → Game Spot}
    {pays : (Fin 2 → ℝ) → Prop}
  :
    (branch spot next).Leaves pays ↔ ∀ action ∈ legal spot.bets, (next action).Leaves pays
  :=
    forall_menu (claim := fun action _ => (next action).Leaves pays)

end Example.Leduc
