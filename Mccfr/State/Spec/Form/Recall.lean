import Mccfr.State.Spec.Form
import Mccfr.State.Steps.Choice
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Perfect recall: at every infoset, its seat has `seen` exactly the choices in its `past`. -/
def
  Recalls
    (past : I     → List (Choice I))
    (seen : Fin 2 → List (Choice I))
    (game : Form I)
  :
    Prop
  :=
    match game with
    | ending _          => True
    | chance _ child    => ∀ e,
                           (child e).Recalls past
                           seen
    | choice info child =>                  seen (Info.seat info) = past info
      ∧
                           ∀ a,
                           (child a).Recalls past
                           (Function.update seen (Info.seat info) (⟨info, a⟩ :: past info))

end Form
