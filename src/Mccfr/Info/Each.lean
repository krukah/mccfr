import Mccfr.Info.Menu

/-- One `F` over the menu at every infoset. A strategy is `Each I Simplex` and a table is `Each I Weights`: the same
shape, with a distribution or a vector at each infoset. -/
abbrev
  Each
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (F : Type _ → Type _)
  :
    Type _
  :=
    ∀ info : I, F (Menu info)
