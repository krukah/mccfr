import Style

namespace Example.Kuhn

/-- Every edge of the tree: a deal of one card to each player, or an action, to pass (check or fold, `false`) or to
bet (bet or call, `true`). -/
abbrev
  Edge
  :
    Type
  :=
    Fin 3 × Fin 3 ⊕ Bool

end Example.Kuhn
