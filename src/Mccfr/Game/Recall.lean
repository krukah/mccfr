import Mccfr.Game
import Mccfr.Choice
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Perfect recall: at every infoset, its player has `seen` exactly the choices in its `past`. -/
def
  Recalls
    (past : I → List (Choice I))
    (seen : P → List (Choice I))
    (game : Game I)
  :
    Prop
  :=
    match game with
    | leaf _            => True
    | chance _ child    => ∀ e,
                           (child e).Recalls past
                           seen
    | choice info child =>                  seen (Info.player info) = past info
      ∧
                           ∀ a,
                           (child a).Recalls past
                           (Function.update seen (Info.player info) (⟨info, a⟩ :: past info))

end Game
