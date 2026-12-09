import Style
namespace Normal

/-- A matrix game's two infosets, one per player: the row player's and the column player's. -/
def
  Turn
    (_ : Type _)
    (_ : Type _)
  :
    Type
  :=
    Fin 2

end Normal

namespace Normal.Turn

variable
  {Row : Type _}
  {Col : Type _}

instance
  :
    DecidableEq (Turn Row Col)
  :=
    inferInstanceAs (DecidableEq (Fin 2))

/-- The row player's infoset. -/
def
  row
  :
    Turn Row Col
  :=
    (0 : Fin 2)

/-- The column player's infoset. -/
def
  col
  :
    Turn Row Col
  :=
    (1 : Fin 2)

theorem
  col_ne_row
  :
    (col : Turn Row Col) ≠ row
  :=
    Fin.zero_ne_one.symm

end Normal.Turn
