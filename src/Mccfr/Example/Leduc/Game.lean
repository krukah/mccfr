import Mccfr.Game.Paid
import Mccfr.Example.Leduc.Branch
import Mccfr.Example.Leduc.Deal
import Mccfr.Example.Leduc.Strength
import Mccfr.Game.Zerosum
import Mccfr.Game.Counterfactual.Bounded
namespace Example.Leduc

/-- The stronger hand wins `stake` from the weaker; equal hands split. -/
def
  showdown
    (stake : ℝ)
    (mine  : Fin 3)
    (hers  : Fin 3)
    (board : Fin 3)
  :
    Game Spot
  :=
    .leaf (Game.paid 0
      (if strength hers board < strength mine board
       then stake
       else
       if strength mine board < strength hers board
       then -stake
       else 0))

/-- One betting round of bets of `size`, each player in for `stake`, player 0 holding rank `mine` and player 1 rank
`hers` [Southey et al. 2005]. Player 0 checks or bets. After a check, player 1 checks, which closes the round, or
bets; after a bet, the other player folds, calls, which closes the round, or raises; after the raise, the bettor
folds or calls. A fold loses what the folder put in; a close hands what each player is in for, and how the round
closed, to `closed`. -/
def
  round
    (mine   : Fin 3)
    (hers   : Fin 3)
    (board  : Option (Option (Bool × Bool) × Fin 3))
    (stake  : ℕ)
    (size   : ℕ)
    (closed : ℕ → Option (Bool × Bool) → Game Spot)
  :
    Game Spot
  :=
    branch ⟨0, 0, mine, board⟩ fun opened =>
      if opened = 1
      then
        branch ⟨1, 0, hers, board⟩ fun checked =>
          if checked = 1
          then closed stake none
          else
            branch ⟨0, 1, mine, board⟩ fun faced =>
              if faced = 0
              then .leaf (Game.paid 0 (-stake))
              else
              if faced = 1
              then closed (stake + size) (some (true, false))
              else
                branch ⟨1, 2, hers, board⟩ fun capped =>
                  if capped = 0
                  then .leaf (Game.paid 0 (stake + size : ℕ))
                  else closed (stake + 2 * size) (some (true, true))
      else
        branch ⟨1, 1, hers, board⟩ fun faced =>
          if faced = 0
          then .leaf (Game.paid 0 stake)
          else
          if faced = 1
          then closed (stake + size) (some (false, false))
          else
            branch ⟨0, 2, mine, board⟩ fun capped =>
              if capped = 0
              then .leaf (Game.paid 0 (-(stake + size : ℕ)))
              else closed (stake + 2 * size) (some (false, true))

/-- The second round, after the first closed as `line` with each player in for `stake`: chance deals the board from
the four cards left, and bets are four. Nothing is played after a card chance does not deal. -/
noncomputable def
  river
    (mine  : Card)
    (hers  : Card)
    (line  : Option (Bool × Bool))
    (stake : ℕ)
  :
    Game Spot
  :=
    .roll (deal mine hers) (Sum.elim
      (fun board =>
        if board ≠ mine ∧ board ≠ hers
        then
          round mine.1 hers.1 (some (line, board.1)) stake 4 fun total _ =>
            showdown total mine.1 hers.1 board.1
        else .leaf (Game.paid 0 0))
      (fun _ => .leaf (Game.paid 0 0)))

/-- One deal of the hole cards, played out: each player antes one chip, bets are two in the first round and four in
the second. -/
noncomputable def
  hand
    (mine : Card)
    (hers : Card)
  :
    Game Spot
  :=
    round mine.1 hers.1 none 1 2 fun total line =>
      river mine hers line total

/-- Leduc hold'em [Southey et al. 2005]: chance deals each player a hole card, then the hand is played. Nothing is
played after a card chance does not deal, nor after an action dealt as a card. -/
noncomputable def
  game
  :
    Game Spot
  :=
    .roll first (Sum.elim
      (fun mine => .roll (deal mine mine) (Sum.elim
        (fun hers =>
          if hers ≠ mine
          then hand mine hers
          else .leaf (Game.paid 0 0))
        (fun _ => .leaf (Game.paid 0 0))))
      (fun _ => .leaf (Game.paid 0 0)))

/-- Every leaf pays player 0 at most thirteen chips either way, and player 1 the opposite. -/
theorem
  leaves_game
    {pays : (Fin 2 → ℝ) → Prop}
    (each : ∀ amount : ℝ, |amount| ≤ 13 → pays (Game.paid 0 amount))
  :
    game.Leaves pays
  :=
    by
    simp [
      game,
      hand,
      river,
      round,
      leaves_branch,
      showdown,
      Game.Leaves,
      apply_ite (Game.Leaves pays),
      apply_ite (Game.paid (0 : Fin 2)),
      apply_ite pays,
      Nat.ofNat_le,
      each
    ]

/-- What one player wins the other loses. -/
theorem
  zerosum
  :
    game.Zerosum
  :=
    leaves_game fun amount _ => by simp [Game.paid]

/-- Nobody wins or loses more than thirteen chips: an ante, two bets of two and two of four. -/
theorem
  bounded
  :
    game.Bounded 13
  :=
    leaves_game fun amount small player => (Game.abs_paid 0 amount player).trans_le small

end Example.Leduc
