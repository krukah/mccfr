import Mccfr.State.Spec.CfrGame
import Mccfr.State.Steps.Choice
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Perfect recall: at every infoset, its seat has `seen` exactly the choices in its `past`. -/
def
  Recalls
    (past : Info  → List (Choice Info))
    (seen : Fin 2 → List (Choice Info))
    (game : CfrGame Info)
  :
    Prop
  :=
    match game with
    | ending _          => True
    | chance _ child    => ∀ e,
                           (child e).Recalls past
                           seen
    | choice info child =>                  seen (CfrInfo.seat info) = past info
      ∧
                           ∀ a,
                           (child a).Recalls past
                           (Function.update seen (CfrInfo.seat info) (⟨info, a⟩ :: past info))

end CfrGame
