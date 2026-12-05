import Mccfr.Game
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Induction from one player's side: a leaf, a chance node, the player's own choice, or another player's. -/
@[elab_as_elim]
theorem
  player_induction
    {motive : P → Game I → Prop}
    (leaf   : ∀ {player} reward, motive player (leaf reward))
    (roll   : ∀ {player} odds child, (∀ e, motive player (child e)) → motive player (roll odds child))
    (mine   : ∀ info child, (∀ a, motive (Info.player info) (child a)) →
      motive (Info.player info) (move info child))
    (them   : ∀ {player} info child, Info.player info ≠ player → (∀ a, motive player (child a)) →
      motive player (move info child))
    (player : P)
    (game   : Game I)
  :
    motive player game
  :=
    by
    induction game with
    | leaf reward =>
      exact leaf reward
    | roll odds child previous =>
      exact roll odds child previous
    | move info child previous =>
      by_cases myturn : Info.player info = player
      · obtain rfl := myturn
        exact mine info child previous
      · exact them info child myturn previous

/-- Induction about one infoset: a leaf, a chance node, a choice at `info`, the player's own choice elsewhere,
or another player's. -/
@[elab_as_elim]
theorem
  info_induction
    {info   : I}
    {motive : P → Game I → Prop}
    (leaf   : ∀ {player} reward, motive player (leaf reward))
    (roll   : ∀ {player} odds child, (∀ e, motive player (child e)) → motive player (roll odds child))
    (self   : ∀ child, (∀ a,
      motive (Info.player info) (child a)) →
      motive (Info.player info) (move info child))
    (mine   : ∀ node child, info ≠ node → (∀ a,
      motive (Info.player node) (child a)) →
      motive (Info.player node) (move node child))
    (them   : ∀ {player} node child, Info.player node ≠ player → (∀ a,
      motive player (child a)) →
      motive player (move node child))
    (player : P)
    (game   : Game I)
  :
    motive player game
  :=
    by
    induction player, game using player_induction with
    | leaf reward =>
      exact leaf reward
    | roll odds child previous =>
      exact roll odds child previous
    | mine node child previous =>
      by_cases same : info = node
      · obtain rfl := same
        exact self child previous
      · exact mine node child same previous
    | them node child distinct previous =>
      exact them node child distinct previous

end Game
