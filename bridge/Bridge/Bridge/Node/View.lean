import Bridge.Bridge.Node

namespace Bridge

variable
  [Info I E P]

/-- The menu an information state offers is what the node's legality allows. -/
theorem
  options_view
    (game   : Game I)
    (player : P)
  :
    (Options player (view game player) none ↔ ¬ Acts game player)
    ∧
    ∀ a, Options player (view game player) (some a) ↔ Acts game player ∧ Offers game a
  :=
    match game with
    | Game.leaf _      => by simp [Options, view, Acts]
    | Game.roll _ _    => by simp [Options, view, Acts]
    | Game.move info _ => by
      by_cases mine : Info.player info = player
      · simp [
          Options,
          view,
          Acts,
          Offers,
          mine
        ]
      · simp [
          Options,
          view,
          Acts,
          Offers,
          mine
        ]

/-- A mover sees its infoset. -/
theorem
  exists_view_of_acts
    (game   : Game I)
    {player : P}
    (moves  : Acts game player)
  :
    ∃ info, view game player = some info
  :=
    match game with
    | Game.leaf _      => absurd moves not_false
    | Game.roll _ _    => absurd moves not_false
    | Game.move info _ => by
      have mine : Info.player info = player := moves
      exact ⟨⟨info, mine⟩, by simp only [view, mine, ↓reduceDIte]⟩

/-- A player who sees an infoset at a node is at that infoset's decision node. -/
theorem
  exists_move_of_view
    (game   : Game I)
    {player : P}
    {info   : { info : I // Info.player info = player }}
    (seen   : view game player = some info)
  :
    ∃ child, game = Game.move info.1 child
  :=
    match game with
    | Game.leaf _          => absurd seen (Option.some_ne_none info).symm
    | Game.roll _ _        => absurd seen (Option.some_ne_none info).symm
    | Game.move node child => by
      by_cases mine : Info.player node = player
      · simp only [view, mine, ↓reduceDIte, Option.some.injEq] at seen
        obtain rfl := seen
        exact ⟨child, rfl⟩
      · simp only [view, mine, ↓reduceDIte] at seen
        exact absurd seen (Option.some_ne_none info).symm

end Bridge
