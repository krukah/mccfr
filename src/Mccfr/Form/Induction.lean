import Mccfr.Form
namespace Form

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Induction from one player's side: an ending, a chance node, the player's own choice, or another player's. -/
@[elab_as_elim]
theorem
  player_induction
    {motive : P → Form I → Prop}
    (ending : ∀ {player} payoff, motive player (ending payoff))
    (chance : ∀ {player} odds child, (∀ e, motive player (child e)) → motive player (chance odds child))
    (mine   : ∀ info child, (∀ a, motive (Info.player info) (child a)) →
      motive (Info.player info) (choice info child))
    (theirs : ∀ {player} info child, Info.player info ≠ player → (∀ a, motive player (child a)) →
      motive player (choice info child))
    (player : P)
    (game   : Form I)
  :
    motive player game
  :=
    by
    induction game with
    | ending payoff =>
      exact ending payoff
    | chance odds child previous =>
      exact chance odds child previous
    | choice info child previous =>
      by_cases myturn : Info.player info = player
      · obtain rfl := myturn
        exact mine info child previous
      · exact theirs info child myturn previous

/-- Induction about one infoset: an ending, a chance node, a choice at `info`, the player's own choice elsewhere,
or another player's. -/
@[elab_as_elim]
theorem
  info_induction
    {info   : I}
    {motive : P → Form I → Prop}
    (ending : ∀ {player} payoff, motive player (ending payoff))
    (chance : ∀ {player} odds child, (∀ e, motive player (child e)) → motive player (chance odds child))
    (self   : ∀ child, (∀ a, motive (Info.player info) (child a)) →
      motive (Info.player info) (choice info child))
    (mine   : ∀ node child, info ≠ node → (∀ a, motive (Info.player node) (child a)) →
      motive (Info.player node) (choice node child))
    (theirs : ∀ {player} node child, Info.player node ≠ player → (∀ a, motive player (child a)) →
      motive player (choice node child))
    (player : P)
    (game   : Form I)
  :
    motive player game
  :=
    by
    induction player, game using player_induction with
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
