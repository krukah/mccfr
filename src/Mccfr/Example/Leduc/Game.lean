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

/-- One betting round, each player in for `stake`, player 0 holding rank `mine` and player 1 rank `hers`. Player 0
checks or raises. After a check, player 1 checks, which closes the round `checked`, or raises, and player 0 folds or
calls, which closes it `checkRaised`. After a raise, player 1 folds or calls, which closes it `raised`. A fold loses
the stake. -/
def
  round
    (mine        : Fin 3)
    (hers        : Fin 3)
    (board       : Option (Option Bool × Fin 3))
    (stake       : ℝ)
    (checked     : Game Spot)
    (raised      : Game Spot)
    (checkRaised : Game Spot)
  :
    Game Spot
  :=
    branch ⟨0, false, mine, board⟩
      (branch ⟨1, false, hers, board⟩
        checked
        (branch ⟨0, true, mine, board⟩
          (.leaf (Game.paid 0 (-stake)))
          checkRaised))
      (branch ⟨1, true, hers, board⟩
        (.leaf (Game.paid 0 stake))
        raised)

/-- The second round, after the first closed as `line` with each player in for `stake`: chance deals the board from
the four cards left, and a raise of four lifts the stake to `raised`. Nothing is played after a card chance does not
deal. -/
noncomputable def
  river
    (mine   : Card)
    (hers   : Card)
    (line   : Option Bool)
    (stake  : ℝ)
    (raised : ℝ)
  :
    Game Spot
  :=
    .roll (deal mine hers) (Sum.elim
      (fun board =>
        if board ≠ mine ∧ board ≠ hers
        then
          round mine.1 hers.1 (some (line, board.1)) stake
            (showdown stake  mine.1 hers.1 board.1)
            (showdown raised mine.1 hers.1 board.1)
            (showdown raised mine.1 hers.1 board.1)
        else .leaf (Game.paid 0 0))
      (fun _ => .leaf (Game.paid 0 0)))

/-- One deal of the hole cards, played out: each player antes one chip, the first round raises by two, and the second
by four. -/
noncomputable def
  hand
    (mine : Card)
    (hers : Card)
  :
    Game Spot
  :=
    round mine.1 hers.1 none 1
      (river mine hers none         1 5)
      (river mine hers (some false) 3 7)
      (river mine hers (some true)  3 7)

/-- Leduc hold'em [Southey et al. 2005], with one raise a round: chance deals each player a hole card, then the hand
is played. Nothing is played after a card chance does not deal, nor after an action dealt as a card. -/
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

/-- Every leaf pays player 0 at most seven chips either way, and player 1 the opposite. -/
theorem
  leaves_game
    {pays : (Fin 2 → ℝ) → Prop}
    (each : ∀ amount : ℝ, |amount| ≤ 7 → pays (Game.paid 0 amount))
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

/-- Nobody wins or loses more than seven chips: an ante, a raise of two and a raise of four. -/
theorem
  bounded
  :
    game.Bounded 7
  :=
    leaves_game fun amount small player => (Game.abs_paid 0 amount player).trans_le small

end Example.Leduc
