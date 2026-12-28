import Mccfr.Game.Nodes
import Mccfr.Game.Recall
namespace Game

variable
  [Info I E P]

/-- What a history holds of the choices made `inside`. -/
def
  within
    (inside  : Finset I)
    (history : History I)
  :
    History I
  :=
    history.filter fun choice => choice.1 ∈ inside

theorem
  within_cons
    {inside  : Finset I}
    {info    : I}
    (member  : info ∈ inside)
    {edge    : Menu info}
    {history : History I}
  :
    within inside (⟨info, edge⟩ :: history) = ⟨info, edge⟩ :: within inside history
  :=
    List.filter_cons_of_pos (decide_eq_true member)

/-- A game whose infosets all lie `inside` still recalls when every player forgets what it did outside. -/
theorem
  recalls_within
    {inside   : Finset I}
    {past     : InfosetPast I}
    {seen     : P → History I}
    (game     : Game I)
    (nodes    : game.Nodes fun info => info ∈ inside)
    (recalled : game.Recalls past seen)
  :
    game.Recalls (fun info => within inside (past info)) fun player => within inside (seen player)
  :=
    by
    induction game generalizing seen with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (nodes e) (recalled e)
    | move info _ previous =>
      refine ⟨congrArg (within inside) recalled.1, fun a => ?_⟩
      have moved := Function.comp_update (within inside) seen (Info.player info) (⟨info, a⟩ :: past info)
      rw [within_cons nodes.1] at moved
      exact moved ▸ previous a (nodes.2 a) (recalled.2 a)

end Game
