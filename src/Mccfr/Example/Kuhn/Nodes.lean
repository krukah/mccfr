import Mccfr.Example.Kuhn.Branch
import Mccfr.Game.Nodes
namespace Example.Kuhn

theorem
  player_spot
    (spot : Spot)
  :
    Info.player spot = spot.player
  :=
    rfl

/-- A claim about every action holds if it does of a pass and of a bet. -/
theorem
  forall_menu
    {spot  : Spot}
    {claim : Menu spot → Prop}
    (left  : claim (pass spot))
    (right : claim (bet spot))
  :
    ∀ edge, claim edge
  :=
    (actions spot).forall_congr_right.mp (Bool.forall_bool.mpr ⟨left, right⟩)

/-- What holds at a decision's spot, and throughout both its subtrees, holds throughout it. -/
theorem
  nodes_branch
    {holds  : Spot → Prop}
    {spot   : Spot}
    {passed : Game Spot}
    {betted : Game Spot}
    (here   : holds spot)
    (left   : passed.Nodes holds)
    (right  : betted.Nodes holds)
  :
    (branch spot passed betted).Nodes holds
  :=
    ⟨here, forall_menu left right⟩

end Example.Kuhn
