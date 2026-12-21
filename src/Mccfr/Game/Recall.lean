import Mccfr.InfosetPast
import Mccfr.Game
namespace Game

variable
  [Info I E P]

/-- Perfect recall: at every infoset, its player has `seen` exactly the choices in its `past`. -/
def
  Recalls
    (past : InfosetPast I)
    (seen : P → History I)
    (game : Game I)
  :
    Prop
  :=
    match game with
    | leaf _          => True
    | roll _ child    => ∀ e, (child e).Recalls past seen
    | move info child => seen (Info.player info) = past info
    ∧                    ∀ a, (child a).Recalls past (Function.update seen (Info.player info) (⟨info, a⟩ :: past info))

/-- Perfect recall from the root, where no player has seen anything yet. -/
abbrev
  PerfectRecall
    (past : InfosetPast I)
    (game : Game I)
  :
    Prop
  :=
    game.Recalls past (fun _ => [])

end Game
