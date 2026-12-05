import Mccfr.Form
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Induction from one seat's side: an ending, a chance node, the seat's own choice, or another seat's. -/
@[elab_as_elim]
theorem
  seat_induction
    {motive : Fin 2 → Form I → Prop}
    (ending : ∀ {seat} payoff, motive seat (ending payoff))
    (chance : ∀ {seat} odds child, (∀ e, motive seat (child e)) → motive seat (chance odds child))
    (mine   : ∀ info child, (∀ a, motive (Info.seat info) (child a)) →
      motive (Info.seat info) (choice info child))
    (theirs : ∀ {seat} info child, Info.seat info ≠ seat → (∀ a, motive seat (child a)) →
      motive seat (choice info child))
    (seat   : Fin 2)
    (game   : Form I)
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
      by_cases myturn : Info.seat info = seat
      · obtain rfl := myturn
        exact mine info child previous
      · exact theirs info child myturn previous

/-- Induction about one infoset: an ending, a chance node, a choice at `info`, the seat's own choice elsewhere,
or another seat's. -/
@[elab_as_elim]
theorem
  info_induction
    {info   : I}
    {motive : Fin 2 → Form I → Prop}
    (ending : ∀ {seat} payoff, motive seat (ending payoff))
    (chance : ∀ {seat} odds child, (∀ e, motive seat (child e)) → motive seat (chance odds child))
    (self   : ∀ child, (∀ a, motive (Info.seat info) (child a)) →
      motive (Info.seat info) (choice info child))
    (mine   : ∀ node child, info ≠ node → (∀ a, motive (Info.seat node) (child a)) →
      motive (Info.seat node) (choice node child))
    (theirs : ∀ {seat} node child, Info.seat node ≠ seat → (∀ a, motive seat (child a)) →
      motive seat (choice node child))
    (seat   : Fin 2)
    (game   : Form I)
  :
    motive seat game
  :=
    by
    induction seat, game using seat_induction with
    | ending payoff =>
      exact ending payoff
    | chance odds child previous =>
      exact chance odds child previous
    | mine node child previous =>
      by_cases same : info = node
      · obtain rfl := same
        exact self child previous
      · exact mine node child same previous
    | theirs node child distinct previous =>
      exact theirs node child distinct previous

end Form
