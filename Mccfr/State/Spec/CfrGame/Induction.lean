import Mccfr.State.Spec.CfrGame
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Induction from one seat's side: an ending, a chance node, the seat's own choice, or another seat's. -/
@[elab_as_elim]
theorem
  seat_induction
    {motive : Fin 2 → CfrGame Info → Prop}
    (ending : ∀ {seat} payoff, motive seat (ending payoff))
    (chance : ∀ {seat} odds child, (∀ e, motive seat (child e)) → motive seat (chance odds child))
    (mine   : ∀ info child, (∀ a, motive (CfrInfo.seat info) (child a)) →
      motive (CfrInfo.seat info) (choice info child))
    (theirs : ∀ {seat} info child, CfrInfo.seat info ≠ seat → (∀ a, motive seat (child a)) →
      motive seat (choice info child))
    (seat   : Fin 2)
    (game   : CfrGame Info)
  :
    motive seat game
  :=
    by
    induction game with
    | ending payoff =>
      exact ending payoff
    | chance odds child previous =>
      exact chance odds child previous
    | choice info child previous =>
      by_cases owned : CfrInfo.seat info = seat
      · subst owned
        exact mine info child previous
      · exact theirs info child owned previous

end CfrGame
