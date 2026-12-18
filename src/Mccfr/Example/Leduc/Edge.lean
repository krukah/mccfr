import Mccfr.Example.Leduc.Card

namespace Example.Leduc

/-- Every edge of the tree: a card dealt, or an action, to fold `0`, to call `1` (or check), or to raise `2` (or
bet) [Southey et al. 2005]. -/
abbrev
  Edge
  :
    Type
  :=
    Card ⊕ Fin 3

end Example.Leduc
