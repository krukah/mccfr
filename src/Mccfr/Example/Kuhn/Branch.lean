import Mccfr.Example.Kuhn
import Mccfr.Game.Value
import Mccfr.Game.Leaves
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

/-- A decision is worth each subtree's value, weighted by its action's probability. -/
theorem
  value_branch
    (strategy : Strategy Spot)
    (player   : Fin 2)
  :
    (branch spot passed betted).value strategy player =
    (strategy spot).density (pass spot) * passed.value strategy player +
    (strategy spot).density (bet  spot) * betted.value strategy player
  :=
    by
    simp only [
      branch,
      Game.value
    ]
    rw [sum_menu]
    simp

/-- A decision's leaves are its two subtrees'. -/
theorem
  leaves_branch
    {pays  : (Fin 2 → ℝ) → Prop}
    (left  : passed.Leaves pays)
    (right : betted.Leaves pays)
  :
    (branch spot passed betted).Leaves pays
  :=
    by
    have each : ∀ edge : Menu spot, (if (actions spot).symm edge then betted else passed).Leaves pays := by
      intro edge
      split_ifs
      · exact right
      · exact left
    exact each

/-- A decision recalls when its player has seen its past, and each subtree recalls the action too. -/
theorem
  recalls_branch
    {past  : Past Spot}
    {seen  : Fin 2 → List (Choice Spot)}
    (known : seen spot.player = past spot)
    (left  : passed.Recalls past (Function.update seen spot.player (⟨spot, pass spot⟩ :: past spot)))
    (right : betted.Recalls past (Function.update seen spot.player (⟨spot, bet  spot⟩ :: past spot)))
  :
    (branch spot passed betted).Recalls past seen
  :=
    ⟨known, (actions spot).forall_congr_right.mp (Bool.forall_bool.mpr ⟨left, right⟩)⟩

end Example.Kuhn
