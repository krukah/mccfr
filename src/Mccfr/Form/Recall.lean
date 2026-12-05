import Mccfr.Form
import Mccfr.Choice
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Perfect recall: at every infoset, its player has `seen` exactly the choices in its `past`. -/
def
  Recalls
    (past : I     → List (Choice I))
    (seen : Player → List (Choice I))
    (game : Form I)
  :
    Prop
  :=
    match game with
    | ending _          => True
    | chance _ child    => ∀ e,
                           (child e).Recalls past
                           seen
    | choice info child =>                  seen (Info.player info) = past info
      ∧
                           ∀ a,
                           (child a).Recalls past
                           (Function.update seen (Info.player info) (⟨info, a⟩ :: past info))

end Form
