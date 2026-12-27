import Mccfr.Example.Kuhn.Nash
import Mccfr.Example.Kuhn.Nodes
import Mccfr.Horizon.Nash
namespace Example.Kuhn

/-- What is left of Kuhn poker after player 0's first action, a bet or not. -/
def
  answer
    (state : (Fin 3 × Fin 3) × Bool)
  :
    Game Spot
  :=
    match state with
    | (cards, true)  =>
      branch ⟨1, cards.2, true⟩
        (.leaf (Game.paid 0 1))
        (showdown 2 cards.1 cards.2)
    | (cards, false) =>
      branch ⟨1, cards.2, false⟩
        (showdown 1 cards.1 cards.2)
        (branch ⟨0, cards.1, true⟩
          (.leaf (Game.paid 0 (-1)))
          (showdown 2 cards.1 cards.2))

/-- What a player did before the horizon, by what it knows there: player 0 acted once, player 1 never. -/
def
  known
    (player : Fin 2)
    (label  : Fin 3 × Bool)
  :
    History Spot
  :=
    if player = 0
    then [⟨⟨0, label.1, false⟩, actions _ label.2⟩]
    else []

/-- Kuhn poker, cut after player 0's first action: there each player knows its card, and whether player 0 bet. -/
noncomputable def
  horizon
  :
    Horizon Spot ((Fin 3 × Fin 3) × Bool) (Fin 3 × Bool)
  where
    trunk    := .roll deal (Sum.elim
      (fun cards => .move ⟨0, cards.1, false⟩ fun edge => .stop (cards, (actions _).symm edge))
      fun _ => .leaf (Game.paid 0 0))
    rest     := answer
    label    := fun state player => (if player = 0 then state.1.1 else state.1.2, state.2)
    past     := past
    known    := known
    perfect  := Sum.forall.mpr ⟨fun cards =>
      ⟨by simp [past], forall_menu
        (funext (Fin.forall_fin_two.mpr ⟨by simp [player_spot, known, past], by simp [player_spot, known]⟩))
        (funext (Fin.forall_fin_two.mpr ⟨by simp [player_spot, known, past], by simp [player_spot, known]⟩))⟩,
      fun _ => trivial⟩
    recalled := Prod.forall.mpr fun cards => Bool.forall_bool.mpr
      ⟨recalls_branch
        (by simp [known, past])
        trivial
        (recalls_branch
          (by simp [known, past])
          trivial
          trivial),
      recalls_branch
        (by simp [known, past])
        trivial
        trivial⟩

/-- Forgetting where Kuhn poker was cut gives Kuhn poker. -/
theorem
  whole_horizon
  :
    horizon.whole.game = game
  :=
    congrArg (Game.roll deal) (funext (Sum.rec
      (fun _ => congrArg (Game.move _) (funext (forall_menu rfl rfl))) fun _ => rfl))

/-- What each infoset's player knew at the horizon: nothing before it, and past it its card and what player 0 did. -/
def
  origin
    (spot : Spot)
  :
    Option (Fin 3 × Bool)
  :=
    if spot.player = 0
    then if spot.facing then some (spot.card, false) else none
    else some (spot.card, spot.facing)

/-- An infoset's spot tells what its player knew at the horizon. -/
theorem
  placed_horizon
  :
    horizon.Placed origin
  :=
    ⟨Sum.forall.mpr ⟨fun _ => ⟨rfl, fun _ => trivial⟩, fun _ => trivial⟩,
      Prod.forall.mpr fun _ => Bool.forall_bool.mpr
        ⟨nodes_branch rfl trivial (nodes_branch rfl trivial trivial), nodes_branch rfl trivial trivial⟩⟩

/-- Kuhn poker's equilibrium is one of its depth-limited game too, whatever the other continuations are. -/
theorem
  isNash_limited_nash
    {D             : ℕ}
    [NeZero D]
    {continuations : Fin D → Strategy Spot}
    {index         : Fin D}
    (same          : continuations index = nash)
  :
    (horizon.limited continuations).IsNash 0 (Depth.follow nash index)
  :=
    by
    rw [← same]
    refine horizon.isNash_limited placed_horizon fun comparators => ?_
    simpa [
      Extensive.deviationGain,
      whole_horizon,
      extensive,
      same
    ] using isNash_nash comparators

end Example.Kuhn
