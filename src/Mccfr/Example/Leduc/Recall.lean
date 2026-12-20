import Mccfr.Example.Leduc.Game
import Mccfr.Extensive
namespace Example.Leduc

/-- The choice of `action` at `spot`. -/
abbrev
  choose
    (spot   : Spot)
    (action : Fin 3)
  :
    Choice Spot
  :=
    ⟨spot, act spot action⟩

/-- What a player holding `rank` did in the first round, as the board reports how it closed, most recent first. -/
def
  opening
    (player : Fin 2)
    (rank   : Fin 3)
  :
    Option (Option (Bool × Bool) × Fin 3) → History Spot
  | none                         => []
  | some (none,                _) => [choose ⟨player, 0, rank, none⟩ 1]
  | some (some (false, false), _) =>
    if player = 0
    then [choose ⟨0, 0, rank, none⟩ 2]
    else [choose ⟨1, 1, rank, none⟩ 1]
  | some (some (true,  false), _) =>
    if player = 0
    then [choose ⟨0, 1, rank, none⟩ 1, choose ⟨0, 0, rank, none⟩ 1]
    else [choose ⟨1, 0, rank, none⟩ 2]
  | some (some (false, true),  _) =>
    if player = 0
    then [choose ⟨0, 2, rank, none⟩ 1, choose ⟨0, 0, rank, none⟩ 2]
    else [choose ⟨1, 1, rank, none⟩ 2]
  | some (some (true,  true),  _) =>
    if player = 0
    then [choose ⟨0, 1, rank, none⟩ 2, choose ⟨0, 0, rank, none⟩ 1]
    else [choose ⟨1, 2, rank, none⟩ 1, choose ⟨1, 0, rank, none⟩ 2]

/-- What `spot`'s player did earlier in its round, before the `earlier` rounds: player 0 checked before it faces one
bet, and bet before it faces a raise; player 1 bet before it faces a raise. -/
def
  within
    (spot    : Spot)
    (earlier : History Spot)
  :
    History Spot
  :=
    if spot.player = 0 ∧ spot.bets = 1
    then choose ⟨0, 0, spot.rank, spot.board⟩ 1 :: earlier
    else
    if spot.player = 0 ∧ spot.bets = 2
    then choose ⟨0, 0, spot.rank, spot.board⟩ 2 :: earlier
    else
    if spot.player = 1 ∧ spot.bets = 2
    then choose ⟨1, 0, spot.rank, spot.board⟩ 2 :: earlier
    else earlier

/-- What each infoset's player did before: in this round, then in the first. -/
def
  past
  :
    InfosetPast Spot
  :=
    fun spot => within spot (opening spot.player spot.rank spot.board)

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
      forall_legal,
      Game.Recalls,
      apply_ite (Game.Recalls past _),
      past,
      within,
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
