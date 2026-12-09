import Mccfr.Example.Leduc.Game
import Mccfr.Extensive
namespace Example.Leduc

/-- What a player holding `rank` did in the first round, as the board reports how it closed, most recent first. -/
def
  opening
    (player : Fin 2)
    (rank   : Fin 3)
  :
    Option (Option Bool × Fin 3) → History Spot
  | none                => []
  | some (none,       _) => [⟨⟨player, false, rank, none⟩, pass ⟨player, false, rank, none⟩⟩]
  | some (some false, _) =>
    if player = 0
    then [⟨⟨0, false, rank, none⟩, bet ⟨0, false, rank, none⟩⟩]
    else [⟨⟨1, true,  rank, none⟩, bet ⟨1, true,  rank, none⟩⟩]
  | some (some true,  _) =>
    if player = 0
    then [⟨⟨0, true, rank, none⟩, bet ⟨0, true, rank, none⟩⟩, ⟨⟨0, false, rank, none⟩, pass ⟨0, false, rank, none⟩⟩]
    else [⟨⟨1, false, rank, none⟩, bet ⟨1, false, rank, none⟩⟩]

/-- What each infoset's player did before: in this round, player 0 checked before it faced a raise; before it, the
first round's play. -/
def
  past
  :
    Past Spot
  :=
    fun spot =>
      if spot.player = 0 ∧ spot.facing = true
      then ⟨⟨0, false, spot.rank, spot.board⟩, pass ⟨0, false, spot.rank, spot.board⟩⟩ :: opening 0 spot.rank spot.board
      else opening spot.player spot.rank spot.board

/-- Leduc hold'em has perfect recall. -/
theorem
  recalls
  :
    game.Recalls past (fun _ => [])
  :=
    by
    simp [
      game,
      hand,
      river,
      round,
      showdown,
      recalls_branch,
      Game.Recalls,
      apply_ite (Game.Recalls past _),
      past,
      opening
    ]

/-- Leduc hold'em, with its perfect recall. -/
noncomputable def
  extensive
  :
    Extensive Spot
  where
    game     := game
    past     := past
    recalled := recalls

end Example.Leduc
