import Style

namespace Example.Leduc

/-- A card of the six: a rank and one of two suits. -/
abbrev
  Card
  :
    Type
  :=
    Fin 3 × Fin 2

end Example.Leduc
