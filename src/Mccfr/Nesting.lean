import Mccfr.Extensive
import Mccfr.Sprout.Game
import Mccfr.Sprout.Trim

/-- A game whose menus may have gained off-tree actions, with perfect recall in it and in the blueprint's game. -/
structure
  Nesting
    {I     : Type*}
    [Info I E P]
    {J     : Type*}
    {O     : Type*}
    [DecidableEq J]
    [Fintype O]
    (told  : J → I)
    (offer : J → Finset O)
  where
    tree     : Sprout told offer
    past     : InfosetPast (Nest told offer)
    perfect  : tree.game.PerfectRecall past
    before   : InfosetPast I
    recalled : tree.trim.PerfectRecall before

namespace Nesting

variable
  [Info I E P]
  {J       : Type*}
  {O       : Type*}
  [DecidableEq J]
  [Fintype O]
  {told    : J → I}
  {offer   : J → Finset O}
  (nesting : Nesting told offer)

/-- The game the blueprint was trained on. -/
def
  original
  :
    Extensive I
  where
    game    := nesting.tree.trim
    past    := nesting.before
    perfect := nesting.recalled

/-- The game to solve, with every off-tree action on offer on its menu. -/
noncomputable def
  augmented
  :
    Extensive (Nest told offer)
  where
    game    := nesting.tree.game
    past    := nesting.past
    perfect := nesting.perfect

end Nesting
