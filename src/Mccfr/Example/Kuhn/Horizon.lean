import Mccfr.Example.Kuhn.Cut
import Mccfr.Example.Kuhn.Nash
import Mccfr.Example.Kuhn.Nodes
import Mccfr.Horizon.Nash
namespace Example.Kuhn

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

/-- Every player's label at the horizon recalls what it did above it. -/
theorem
  recalls_cut
  :
    cut.PerfectRecall past known
  :=
    Sum.forall.mpr ⟨fun cards =>
      ⟨by simp [past], forall_menu
        ⟨Fin.forall_fin_two.mpr ⟨by simp [player_spot, known, past], by simp [player_spot, known]⟩,
          recalls_branch
            (by simp [player_spot, past])
            trivial
            (recalls_branch
              (by simp [player_spot, past])
              trivial
              trivial)⟩
        ⟨Fin.forall_fin_two.mpr ⟨by simp [player_spot, known, past], by simp [player_spot, known]⟩,
          recalls_branch
            (by simp [player_spot, past])
            trivial
            trivial⟩⟩,
      fun _ => trivial⟩

/-- An infoset's spot tells what its player knew at the horizon. -/
theorem
  placed_cut
  :
    cut.Placed origin
  :=
    Sum.forall.mpr ⟨fun _ =>
      ⟨rfl, forall_menu
        (nodes_branch rfl trivial (nodes_branch rfl trivial trivial))
        (nodes_branch rfl trivial trivial)⟩,
      fun _ => trivial⟩

/-- Kuhn poker with its horizon. -/
noncomputable def
  horizon
  :
    Horizon Spot (Fin 3 × Bool)
  where
    cut     := cut
    past    := past
    known   := known
    perfect := recalls_cut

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
    refine horizon.isNash_limited placed_cut fun comparators => ?_
    simpa [
      Extensive.deviationGain,
      Horizon.whole,
      horizon,
      whole_cut,
      extensive,
      same
    ] using isNash_nash comparators

end Example.Kuhn
