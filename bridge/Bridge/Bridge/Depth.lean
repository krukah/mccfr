import Mccfr
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- The longest path from a node to a leaf: the horizon by which every run has stopped. -/
def
  depth
    (game : Game I)
  :
    ℕ
  :=
    match game with
    | Game.leaf _       => 0
    | Game.roll _ child => (Finset.univ.sup fun e => depth (child e)) + 1
    | Game.move _ child => (Finset.univ.sup fun a => depth (child a)) + 1

end Bridge
