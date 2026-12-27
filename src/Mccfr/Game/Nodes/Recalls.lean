import Mccfr.Choice.Below
import Mccfr.Game.Nodes
import Mccfr.Game.Recall
namespace Game

variable
  [Info I E P]

/-- Under perfect recall, a player's infosets below a node all recall what it has `seen` there. -/
theorem
  nodes_of_recalls
    {past     : InfosetPast I}
    {seen     : P → History I}
    (player   : P)
    (game     : Game I)
    (recalled : game.Recalls past seen)
  :
    game.Nodes fun node => Info.player node = player → seen player <:+ past node
  :=
    by
    induction game generalizing seen with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (recalled e)
    | move info _ previous =>
      refine ⟨fun own => own ▸ recalled.1 ▸ List.suffix_refl _, fun a => (previous a (recalled.2 a)).mono ?_⟩
      intro node below own
      by_cases same : player = Info.player info
      · obtain rfl := same
        rw [recalled.1]
        exact (List.suffix_cons _ _).trans (by simpa using below own)
      · simpa [Function.update_of_ne same] using below own

end Game
