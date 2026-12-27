import Mccfr.Game.Value
namespace Game

variable
  [Info I E P]

/-- Every infoset met in `game` is one `holds` holds at. -/
def
  Nodes
    (holds : I → Prop)
    (game  : Game I)
  :
    Prop
  :=
    match game with
    | leaf _          => True
    | roll _ child    => ∀ e, (child e).Nodes holds
    | move info child => holds info ∧ ∀ a, (child a).Nodes holds

/-- Two strategies alike at every infoset of a game are worth the same there. -/
theorem
  value_congr
    {former : Strategy I}
    {latter : Strategy I}
    (player : P)
    (game   : Game I)
    (same   : game.Nodes fun info => former info = latter info)
  :
    game.value former player = game.value latter player
  :=
    by
    induction game with
    | leaf _ =>
      rfl
    | roll _ _ previous =>
      exact Finset.sum_congr rfl fun e _ => congrArg _ (previous e (same e))
    | move _ _ previous =>
      simp only [value, same.1]
      exact Finset.sum_congr rfl fun a _ => congrArg _ (previous a (same.2 a))

/-- A claim about infosets that another implies holds wherever the other does. -/
theorem
  Nodes.mono
    {former : I → Prop}
    {latter : I → Prop}
    (weaker : ∀ info, former info → latter info)
    {game   : Game I}
    (nodes  : game.Nodes former)
  :
    game.Nodes latter
  :=
    by
    induction game with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (nodes e)
    | move _ _ previous =>
      exact ⟨weaker _ nodes.1, fun a => previous a (nodes.2 a)⟩

end Game
