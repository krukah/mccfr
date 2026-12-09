import Style
namespace Example.Leduc

/-- How a hole card of rank `hole` plays against a board of rank `board`: a pair beats every card that does not pair,
and otherwise the higher rank wins. -/
def
  strength
    (hole  : Fin 3)
    (board : Fin 3)
  :
    Nat
  :=
    if hole = board
    then hole.val + 3
    else hole.val

end Example.Leduc
